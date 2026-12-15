import OMAStatements.S_mo_498672

namespace OMA.S_mo_498672.Proof

open OMA.S_mo_498672

-- ============================================================================
-- Section 1: KMod, LinMap, and Tensor Product Coherence Lemmas
-- ============================================================================

lemma kmod_add_zero {k : CRing} (M : KMod k) (x : M.Carrier) : M.add x M.zero = x :=
  (M.add_comm x M.zero).trans (M.zero_add x)

lemma kmod_add_right_neg {k : CRing} (M : KMod k) (x : M.Carrier) : M.add x (M.neg x) = M.zero :=
  (M.add_comm x (M.neg x)).trans (M.add_left_neg x)

lemma qy {k : CRing} (M : KMod k) {x y : M.Carrier}
    (h : M.add x y = M.zero) : x = M.neg y := by
  have h1 := congrArg (fun z => M.add z (M.neg y)) h
  rw [M.add_assoc, kmod_add_right_neg, kmod_add_zero, M.zero_add] at h1
  exact h1

lemma kmod_neg_add {k : CRing} (M : KMod k) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply qy
  rw [M.add_assoc, M.add_comm x y, ← M.add_assoc (M.neg y), M.add_left_neg, M.zero_add,
      M.add_left_neg]

lemma zm {k : CRing} (M : KMod k) (r : k.Carrier) : M.smul r M.zero = M.zero := by
  have h1 := M.smul_add r M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
  rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
  exact h2.symm

lemma kmod_smul_neg {k : CRing} (M : KMod k) (r : k.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply qy
  rw [← M.smul_add, M.add_left_neg, zm]

lemma qV {k : CRing} {M N : KMod k} {f g : LinMap M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  have hf := funext h
  subst hf
  rfl

lemma qn {k : CRing} {M N : KMod k} (f : LinMap M N) :
    f.toFun M.zero = N.zero := by
  have h1 := f.map_add M.zero M.zero
  rw [M.zero_add] at h1
  have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h1
  rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
  exact h2.symm

lemma linMap_map_neg {k : CRing} {M N : KMod k} (f : LinMap M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply qy
  rw [← f.map_add, M.add_left_neg, qn]

lemma qA {k : CRing} {A B C D : KMod k}
    (h : LinMap C D) (g : LinMap B C) (f : LinMap A B) :
    LinMap.comp (LinMap.comp h g) f = LinMap.comp h (LinMap.comp g f) :=
  qV fun _ => rfl

lemma qC {k : CRing} {A B : KMod k} (f : LinMap A B) :
    LinMap.comp (LinMap.id B) f = f :=
  qV fun _ => rfl

lemma qE {k : CRing} {A B : KMod k} (f : LinMap A B) :
    LinMap.comp f (LinMap.id A) = f :=
  qV fun _ => rfl

lemma linIso_ext {k : CRing} {M N : KMod k} {e₁ e₂ : LinIso M N}
    (h : e₁.toLin = e₂.toLin) : e₁ = e₂ := by
  cases e₁ with | mk f₁ g₁ l₁ r₁ =>
  cases e₂ with | mk f₂ g₂ l₂ r₂ =>
  dsimp at h
  subst h
  have hg : g₁ = g₂ := by
    calc g₁ = LinMap.comp (LinMap.id M) g₁ := (qC g₁).symm
      _ = LinMap.comp (LinMap.comp g₂ f₁) g₁ := by rw [l₂]
      _ = LinMap.comp g₂ (LinMap.comp f₁ g₁) := qA g₂ f₁ g₁
      _ = LinMap.comp g₂ (LinMap.id N) := by rw [r₁]
      _ = g₂ := qE g₂
  subst hg
  rfl

lemma tensor_tmul_zero_left {k : CRing} {M N : KMod k} (n : N.Carrier) :
    tmul M.zero n = (tensorMod M N).zero :=
  Quot.sound (TensorRel.tmul_zero_left n)

lemma tensor_tmul_zero_right {k : CRing} {M N : KMod k} (m : M.Carrier) :
    tmul m N.zero = (tensorMod M N).zero :=
  Quot.sound (TensorRel.tmul_zero_right m)

lemma zl {k : CRing} {M N : KMod k} (m₁ m₂ : M.Carrier) (n : N.Carrier) :
    tmul (M.add m₁ m₂) n = (tensorMod M N).add (tmul m₁ n) (tmul m₂ n) :=
  Quot.sound (TensorRel.tmul_add_left m₁ m₂ n)

lemma zf {k : CRing} {M N : KMod k} (m : M.Carrier) (n₁ n₂ : N.Carrier) :
    tmul m (N.add n₁ n₂) = (tensorMod M N).add (tmul m n₁) (tmul m n₂) :=
  Quot.sound (TensorRel.tmul_add_right m n₁ n₂)

lemma tensor_tmul_neg_left {k : CRing} {M N : KMod k} (m : M.Carrier) (n : N.Carrier) :
    tmul (M.neg m) n = (tensorMod M N).neg (tmul m n) := by
  apply qy
  rw [← zl, M.add_left_neg, tensor_tmul_zero_left]

lemma tensor_tmul_neg_right {k : CRing} {M N : KMod k} (m : M.Carrier) (n : N.Carrier) :
    tmul m (N.neg n) = (tensorMod M N).neg (tmul m n) := by
  apply qy
  rw [← zf, N.add_left_neg, tensor_tmul_zero_right]

lemma qI {k : CRing} {M N : KMod k} (r : k.Carrier) (m : M.Carrier) (n : N.Carrier) :
    tmul (M.smul r m) n = (tensorMod M N).smul r (tmul m n) := rfl

lemma qG {k : CRing} {M N : KMod k} (r : k.Carrier) (m : M.Carrier) (n : N.Carrier) :
    tmul m (N.smul r n) = (tensorMod M N).smul r (tmul m n) :=
  (Quot.sound (TensorRel.tmul_smul r m n)).symm

lemma qJ {k : CRing} {M N P : KMod k} {f g : LinMap (tensorMod M N) P}
    (h : ∀ m n, f.toFun (tmul m n) = g.toFun (tmul m n)) : f = g := by
  apply qV
  intro x
  induction x using Quot.ind with | _ q =>
  induction q with
  | zero => exact (qn f).trans (qn g).symm
  | tmul m n => exact h m n
  | add u v ihu ihv =>
    let xu : (tensorMod M N).Carrier := Quot.mk _ u
    let xv : (tensorMod M N).Carrier := Quot.mk _ v
    exact (f.map_add xu xv).trans ((congrArg₂ P.add ihu ihv).trans (g.map_add xu xv).symm)
  | neg u ihu =>
    let xu : (tensorMod M N).Carrier := Quot.mk _ u
    exact (linMap_map_neg f xu).trans ((congrArg P.neg ihu).trans (linMap_map_neg g xu).symm)

def qN {k : CRing} {M N P : KMod k} (f : LinMap (tensorMod M N) P) (n : N.Carrier) :
    LinMap M P where
  toFun m := f.toFun (tmul m n)
  map_add m₁ m₂ := by rw [zl, f.map_add]
  map_smul r m := by rw [qI, f.map_smul]

def qH {k : CRing} {M N P : KMod k} (f : LinMap (tensorMod M N) P) (m : M.Carrier) :
    LinMap N P where
  toFun n := f.toFun (tmul m n)
  map_add n₁ n₂ := by rw [zf, f.map_add]
  map_smul r n := by rw [qG, f.map_smul]

lemma qO {k : CRing} {M N P Q : KMod k}
    {f g : LinMap (tensorMod (tensorMod M N) P) Q}
    (h : ∀ m n p, f.toFun (tmul (tmul m n) p) = g.toFun (tmul (tmul m n) p)) : f = g := by
  apply qJ
  intro x p
  exact congrArg (fun φ : LinMap (tensorMod M N) Q => φ.toFun x)
    (qJ (f := qN f p) (g := qN g p) fun m n => h m n p)

lemma qT {k : CRing} {M N P Q : KMod k}
    {f g : LinMap (tensorMod M (tensorMod N P)) Q}
    (h : ∀ m n p, f.toFun (tmul m (tmul n p)) = g.toFun (tmul m (tmul n p))) : f = g := by
  apply qJ
  intro m y
  exact congrArg (fun φ : LinMap (tensorMod N P) Q => φ.toFun y)
    (qJ (f := qH f m) (g := qH g m) fun n p => h m n p)

lemma zS {k : CRing} {A B C D Q : KMod k}
    {f g : LinMap (tensorMod (tensorMod (tensorMod A B) C) D) Q}
    (h : ∀ a b c d, f.toFun (tmul (tmul (tmul a b) c) d) = g.toFun (tmul (tmul (tmul a b) c) d)) :
    f = g := by
  apply qJ
  intro x d
  exact congrArg (fun φ : LinMap (tensorMod (tensorMod A B) C) Q => φ.toFun x)
    (qO (f := qN f d) (g := qN g d) fun a b c => h a b c d)

lemma qZ {k : CRing} {A B C D Q : KMod k}
    {f g : LinMap (tensorMod (tensorMod A B) (tensorMod C D)) Q}
    (h : ∀ a b c d, f.toFun (tmul (tmul a b) (tmul c d)) = g.toFun (tmul (tmul a b) (tmul c d))) :
    f = g := by
  apply qO
  intro a b y
  exact congrArg (fun φ : LinMap (tensorMod C D) Q => φ.toFun y)
    (qJ (f := qH f (tmul a b)) (g := qH g (tmul a b)) fun c d => h a b c d)

lemma tensor_ext4_rr {k : CRing} {A B C D Q : KMod k}
    {f g : LinMap (tensorMod A (tensorMod B (tensorMod C D))) Q}
    (h : ∀ a b c d, f.toFun (tmul a (tmul b (tmul c d))) = g.toFun (tmul a (tmul b (tmul c d)))) :
    f = g := by
  apply qJ
  intro a y
  exact congrArg (fun φ : LinMap (tensorMod B (tensorMod C D)) Q => φ.toFun y)
    (qT (f := qH f a) (g := qH g a) fun b c d => h a b c d)

lemma qQ {k : CRing} (M N : KMod k) :
    tensorMap (LinMap.id M) (LinMap.id N) = LinMap.id (tensorMod M N) :=
  qJ fun _ _ => rfl

lemma qB {k : CRing} {M₁ M₂ M₃ N₁ N₂ N₃ : KMod k}
    (f₂ : LinMap M₂ M₃) (f₁ : LinMap M₁ M₂) (g₂ : LinMap N₂ N₃) (g₁ : LinMap N₁ N₂) :
    LinMap.comp (tensorMap f₂ g₂) (tensorMap f₁ g₁) =
      tensorMap (LinMap.comp f₂ f₁) (LinMap.comp g₂ g₁) :=
  qJ fun _ _ => rfl

lemma zn {k : CRing} (M N : KMod k) :
    LinMap.comp (tensorSwap N M) (tensorSwap M N) = LinMap.id (tensorMod M N) :=
  qJ fun _ _ => rfl

lemma qv {k : CRing} {M₁ M₂ N₁ N₂ : KMod k}
    (f : LinMap M₁ M₂) (g : LinMap N₁ N₂) :
    LinMap.comp (tensorSwap M₂ N₂) (tensorMap f g) =
      LinMap.comp (tensorMap g f) (tensorSwap M₁ N₁) :=
  qJ fun _ _ => rfl

lemma tensorLid_inv {k : CRing} (M : KMod k) :
    LinMap.comp (tensorLid M) (tensorLidInv M) = LinMap.id M :=
  qV fun m => M.one_smul m

lemma tensorLidInv_lid {k : CRing} (M : KMod k) :
    LinMap.comp (tensorLidInv M) (tensorLid M) = LinMap.id (tensorMod (KMod.self k) M) :=
  qJ fun r m => by
    let oneK : (KMod.self k).Carrier := k.one
    let r0 : k.Carrier := r
    change tmul oneK (M.smul r0 m) = tmul r m
    rw [qG, ← qI]
    exact congrArg (fun s => tmul s m) (k.mul_comm r0 k.one |>.trans (k.one_mul r0))

lemma tensorLid_nat {k : CRing} {M N : KMod k} (f : LinMap M N) :
    LinMap.comp f (tensorLid M) = LinMap.comp (tensorLid N) (tensorMap (LinMap.id (KMod.self k)) f) :=
  qJ fun r m => f.map_smul r m

lemma tensorLidInv_nat {k : CRing} {M N : KMod k} (f : LinMap M N) :
    LinMap.comp (tensorMap (LinMap.id (KMod.self k)) f) (tensorLidInv M) =
      LinMap.comp (tensorLidInv N) f :=
  qV fun _ => rfl

lemma tensorRid_inv {k : CRing} (M : KMod k) :
    LinMap.comp (tensorRid M) (tensorRidInv M) = LinMap.id M :=
  qV fun m => M.one_smul m

lemma tensorRidInv_rid {k : CRing} (M : KMod k) :
    LinMap.comp (tensorRidInv M) (tensorRid M) = LinMap.id (tensorMod M (KMod.self k)) :=
  qJ fun m r => by
    let oneK : (KMod.self k).Carrier := k.one
    let r0 : k.Carrier := r
    change tmul (M.smul r0 m) oneK = tmul m r
    rw [qI, ← qG]
    exact congrArg (fun s => tmul m s) (k.mul_comm r0 k.one |>.trans (k.one_mul r0))

lemma tensorRid_nat {k : CRing} {M N : KMod k} (f : LinMap M N) :
    LinMap.comp f (tensorRid M) = LinMap.comp (tensorRid N) (tensorMap f (LinMap.id (KMod.self k))) :=
  qJ fun m r => f.map_smul r m

lemma tensorRidInv_nat {k : CRing} {M N : KMod k} (f : LinMap M N) :
    LinMap.comp (tensorMap f (LinMap.id (KMod.self k))) (tensorRidInv M) =
      LinMap.comp (tensorRidInv N) f :=
  qV fun _ => rfl

lemma qo {k : CRing} (M N P : KMod k) :
    LinMap.comp (tensorAssoc M N P) (tensorAssocInv M N P) =
      LinMap.id (tensorMod M (tensorMod N P)) :=
  qT fun _ _ _ => rfl

lemma qw {k : CRing} (M N P : KMod k) :
    LinMap.comp (tensorAssocInv M N P) (tensorAssoc M N P) =
      LinMap.id (tensorMod (tensorMod M N) P) :=
  qO fun _ _ _ => rfl

lemma zD {k : CRing} {M₁ M₂ N₁ N₂ P₁ P₂ : KMod k}
    (f : LinMap M₁ M₂) (g : LinMap N₁ N₂) (h : LinMap P₁ P₂) :
    LinMap.comp (tensorAssoc M₂ N₂ P₂) (tensorMap (tensorMap f g) h) =
      LinMap.comp (tensorMap f (tensorMap g h)) (tensorAssoc M₁ N₁ P₁) :=
  qO fun _ _ _ => rfl

lemma zT {k : CRing} {M₁ M₂ N₁ N₂ P₁ P₂ : KMod k}
    (f : LinMap M₁ M₂) (g : LinMap N₁ N₂) (h : LinMap P₁ P₂) :
    LinMap.comp (tensorAssocInv M₂ N₂ P₂) (tensorMap f (tensorMap g h)) =
      LinMap.comp (tensorMap (tensorMap f g) h) (tensorAssocInv M₁ N₁ P₁) :=
  qT fun _ _ _ => rfl

lemma qe {k : CRing} {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : KMod k}
    (fa : LinMap A₁ A₂) (fb : LinMap B₁ B₂) (fc : LinMap C₁ C₂) (fd : LinMap D₁ D₂) :
    LinMap.comp (tensorInterchange A₂ B₂ C₂ D₂) (tensorMap (tensorMap fa fb) (tensorMap fc fd)) =
      LinMap.comp (tensorMap (tensorMap fa fc) (tensorMap fb fd)) (tensorInterchange A₁ B₁ C₁ D₁) :=
  qZ fun _ _ _ _ => rfl

-- ============================================================================
-- Section 2: Antipode Anti-Algebra & Bijective Antipode Flipped Identities
-- ============================================================================

lemma antipode_unit {k : CRing} (A : HopfAlgebra k) :
    LinMap.comp A.antipode A.unit = A.unit := by
  have h1 : LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod))
      (LinMap.comp A.comul A.unit)) =
      LinMap.comp A.unit (LinMap.comp A.counit A.unit) := by
    have h0 := congrArg (fun φ => LinMap.comp φ A.unit) A.antipode_left
    simp only [qA] at h0
    exact h0
  rw [A.comul_unit, A.counit_unit, qE] at h1
  have h2 : LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod))
      (LinMap.comp (tensorMap A.unit A.unit) (tensorLidInv (KMod.self k)))) =
      LinMap.comp A.antipode A.unit := by
    rw [← qA (tensorMap A.antipode (LinMap.id A.Mod)),
        qB, qC]
    have hsplit : tensorMap (LinMap.comp A.antipode A.unit) A.unit =
        LinMap.comp (tensorMap (LinMap.id A.Mod) A.unit)
          (tensorMap (LinMap.comp A.antipode A.unit) (LinMap.id (KMod.self k))) := by
      rw [qB, qC, qE]
    rw [hsplit]
    simp only [qA]
    have hrid : LinMap.comp (tensorMap (LinMap.comp A.antipode A.unit) (LinMap.id (KMod.self k)))
        (tensorLidInv (KMod.self k)) =
        LinMap.comp (tensorRidInv A.Mod) (LinMap.comp A.antipode A.unit) :=
      qV fun r => by
        let oneK : (KMod.self k).Carrier := k.one
        let r0 : k.Carrier := r
        let a0 : A.Mod.Carrier := A.antipode.toFun (A.unit.toFun oneK)
        have hr : A.antipode.toFun (A.unit.toFun r) = A.Mod.smul r0 a0 := by
          have h1r : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.antipode.toFun (A.unit.toFun r)
              = A.antipode.toFun (A.unit.toFun ((KMod.self k).smul r0 oneK)) :=
                congrArg (fun s => A.antipode.toFun (A.unit.toFun s)) h1r
            _ = A.Mod.smul r0 a0 := by rw [A.unit.map_smul, A.antipode.map_smul]
        change tmul a0 r = tmul (A.antipode.toFun (A.unit.toFun r)) oneK
        rw [hr, qI, ← qG]
        exact congrArg (fun s => tmul a0 s) (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
    rw [hrid]
    have hmu := congrArg (fun φ => LinMap.comp φ (LinMap.comp A.antipode A.unit)) A.mul_one
    simp only [qA, qC] at hmu
    exact hmu
  exact h2.symm.trans h1

-- Convolution product on Hom(A ⊗ A, A)
def zK {k : CRing} (A : Bialgebra k)
    (f g : LinMap (tensorMod A.Mod A.Mod) A.Mod) :
    LinMap (tensorMod A.Mod A.Mod) A.Mod :=
  LinMap.comp A.mul
    (LinMap.comp (tensorMap f g)
      (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod)
        (tensorMap A.comul A.comul)))

def ze {k : CRing} (A : Bialgebra k) :
    LinMap (tensorMod A.Mod A.Mod) A.Mod :=
  LinMap.comp A.unit (LinMap.comp (tensorLid (KMod.self k)) (tensorMap A.counit A.counit))

lemma convMul2_unit_left {k : CRing} (A : Bialgebra k)
    (f : LinMap (tensorMod A.Mod A.Mod) A.Mod) :
    zK A (ze A) f = f := by
  unfold zK ze
  have h1 : tensorMap (LinMap.comp A.unit (LinMap.comp (tensorLid (KMod.self k)) (tensorMap A.counit A.counit))) f =
      LinMap.comp (tensorMap A.unit (LinMap.id A.Mod))
        (LinMap.comp (tensorMap (tensorLid (KMod.self k)) f)
          (tensorMap (tensorMap A.counit A.counit) (LinMap.id (tensorMod A.Mod A.Mod)))) := by
    rw [qB, qB, qC, qE]
  rw [h1]
  have h2 : LinMap.comp (tensorMap (tensorMap A.counit A.counit) (LinMap.id (tensorMod A.Mod A.Mod)))
      (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul)) =
      LinMap.comp (tensorInterchange (KMod.self k) A.Mod (KMod.self k) A.Mod)
        (tensorMap (LinMap.comp (tensorMap A.counit (LinMap.id A.Mod)) A.comul)
                   (LinMap.comp (tensorMap A.counit (LinMap.id A.Mod)) A.comul)) := by
    rw [← qQ A.Mod A.Mod, ← qA, ← qe,
        qA, qB]
  simp only [qA]
  rw [h2]
  have hwire : LinMap.comp (tensorMap (tensorLid (KMod.self k)) f)
      (tensorInterchange (KMod.self k) A.Mod (KMod.self k) A.Mod) =
      LinMap.comp (LinMap.comp (tensorLidInv A.Mod) f)
        (tensorMap (tensorLid A.Mod) (tensorLid A.Mod)) :=
    qZ fun r a s b => by
      let oneK : (KMod.self k).Carrier := k.one
      let r0 : k.Carrier := r
      let s0 : k.Carrier := s
      change tmul ((KMod.self k).smul r0 s) (f.toFun (tmul a b)) =
        tmul oneK (f.toFun (tmul (A.Mod.smul r0 a) (A.Mod.smul s0 b)))
      have h1 : f.toFun (tmul (A.Mod.smul r0 a) (A.Mod.smul s0 b)) =
          A.Mod.smul (k.mul r0 s0) (f.toFun (tmul a b)) := by
        rw [qI, f.map_smul, qG, f.map_smul, A.Mod.mul_smul]
      rw [h1, qG, ← qI]
      exact congrArg (fun t => tmul t (f.toFun (tmul a b)))
        (k.mul_comm (k.mul r0 s0) k.one |>.trans (k.one_mul (k.mul r0 s0))).symm
  rw [← qA (tensorMap (tensorLid (KMod.self k)) f), hwire,
      qA, qB, A.counit_left, qQ, qE]
  have hml := congrArg (fun φ => LinMap.comp φ f) A.one_mul
  simp only [qA, qC] at hml ⊢
  exact hml

lemma convMul2_unit_right {k : CRing} (A : Bialgebra k)
    (f : LinMap (tensorMod A.Mod A.Mod) A.Mod) :
    zK A f (ze A) = f := by
  unfold zK ze
  have h1 : tensorMap f (LinMap.comp A.unit (LinMap.comp (tensorLid (KMod.self k)) (tensorMap A.counit A.counit))) =
      LinMap.comp (tensorMap (LinMap.id A.Mod) A.unit)
        (LinMap.comp (tensorMap f (tensorLid (KMod.self k)))
          (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorMap A.counit A.counit))) := by
    rw [qB, qB, qC, qE]
  rw [h1]
  have h2 : LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorMap A.counit A.counit))
      (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul)) =
      LinMap.comp (tensorInterchange A.Mod (KMod.self k) A.Mod (KMod.self k))
        (tensorMap (LinMap.comp (tensorMap (LinMap.id A.Mod) A.counit) A.comul)
                   (LinMap.comp (tensorMap (LinMap.id A.Mod) A.counit) A.comul)) := by
    rw [← qQ A.Mod A.Mod, ← qA, ← qe,
        qA, qB]
  simp only [qA]
  rw [h2]
  have hwire : LinMap.comp (tensorMap f (tensorLid (KMod.self k)))
      (tensorInterchange A.Mod (KMod.self k) A.Mod (KMod.self k)) =
      LinMap.comp (LinMap.comp (tensorRidInv A.Mod) f)
        (tensorMap (tensorRid A.Mod) (tensorRid A.Mod)) :=
    qZ fun a r b s => by
      let oneK : (KMod.self k).Carrier := k.one
      let r0 : k.Carrier := r
      let s0 : k.Carrier := s
      change tmul (f.toFun (tmul a b)) ((KMod.self k).smul r0 s) =
        tmul (f.toFun (tmul (A.Mod.smul r0 a) (A.Mod.smul s0 b))) oneK
      have h1 : f.toFun (tmul (A.Mod.smul r0 a) (A.Mod.smul s0 b)) =
          A.Mod.smul (k.mul r0 s0) (f.toFun (tmul a b)) := by
        rw [qI, f.map_smul, qG, f.map_smul, A.Mod.mul_smul]
      rw [h1, qI, ← qG]
      exact congrArg (fun t => tmul (f.toFun (tmul a b)) t)
        (k.mul_comm (k.mul r0 s0) k.one |>.trans (k.one_mul (k.mul r0 s0))).symm
  rw [← qA (tensorMap f (tensorLid (KMod.self k))), hwire,
      qA, qB, A.counit_right, qQ, qE]
  have hmr := congrArg (fun φ => LinMap.comp φ f) A.mul_one
  simp only [qA, qC] at hmr ⊢
  exact hmr

def comul2 {k : CRing} (A : Bialgebra k) :
    LinMap (tensorMod A.Mod A.Mod) (tensorMod (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod)) :=
  LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul)

lemma comul2_coassoc {k : CRing} (A : Bialgebra k) :
    LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (comul2 A)) (comul2 A) =
      LinMap.comp (tensorAssoc (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
        (LinMap.comp (tensorMap (comul2 A) (LinMap.id (tensorMod A.Mod A.Mod))) (comul2 A)) := by
  unfold comul2
  have hL : LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod))
      (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul)))
      (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul)) =
      LinMap.comp
        (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
          (tensorInterchange A.Mod (tensorMod A.Mod A.Mod) A.Mod (tensorMod A.Mod A.Mod)))
        (tensorMap (LinMap.comp (tensorMap (LinMap.id A.Mod) A.comul) A.comul)
                   (LinMap.comp (tensorMap (LinMap.id A.Mod) A.comul) A.comul)) := by
    have hsplit : tensorMap (LinMap.id (tensorMod A.Mod A.Mod))
        (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul)) =
        LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
          (tensorMap (tensorMap (LinMap.id A.Mod) (LinMap.id A.Mod)) (tensorMap A.comul A.comul)) := by
      rw [qQ, qB, qC]
    rw [hsplit, qA,
        ← qA (tensorMap (tensorMap (LinMap.id A.Mod) (LinMap.id A.Mod)) (tensorMap A.comul A.comul)),
        ← qe, qA, qB, ← qA]
  have hR : LinMap.comp (tensorAssoc (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
      (LinMap.comp (tensorMap (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul))
        (LinMap.id (tensorMod A.Mod A.Mod)))
        (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul))) =
      LinMap.comp
        (LinMap.comp (tensorAssoc (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
          (LinMap.comp (tensorMap (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
            (tensorInterchange (tensorMod A.Mod A.Mod) A.Mod (tensorMod A.Mod A.Mod) A.Mod)))
        (tensorMap (LinMap.comp (tensorMap A.comul (LinMap.id A.Mod)) A.comul)
                   (LinMap.comp (tensorMap A.comul (LinMap.id A.Mod)) A.comul)) := by
    have hsplit : tensorMap (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul))
        (LinMap.id (tensorMod A.Mod A.Mod)) =
        LinMap.comp (tensorMap (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
          (tensorMap (tensorMap A.comul A.comul) (tensorMap (LinMap.id A.Mod) (LinMap.id A.Mod))) := by
      rw [qQ, qB, qC]
    rw [hsplit, qA,
        ← qA (tensorMap (tensorMap A.comul A.comul) (tensorMap (LinMap.id A.Mod) (LinMap.id A.Mod))),
        ← qe, qA, qB]
    simp only [qA]
  rw [hL, hR, A.comul_coassoc]
  have hsplitA : tensorMap (LinMap.comp (tensorAssoc A.Mod A.Mod A.Mod) (LinMap.comp (tensorMap A.comul (LinMap.id A.Mod)) A.comul))
      (LinMap.comp (tensorAssoc A.Mod A.Mod A.Mod) (LinMap.comp (tensorMap A.comul (LinMap.id A.Mod)) A.comul)) =
      LinMap.comp (tensorMap (tensorAssoc A.Mod A.Mod A.Mod) (tensorAssoc A.Mod A.Mod A.Mod))
        (tensorMap (LinMap.comp (tensorMap A.comul (LinMap.id A.Mod)) A.comul)
                   (LinMap.comp (tensorMap A.comul (LinMap.id A.Mod)) A.comul)) :=
    (qB _ _ _ _).symm
  rw [hsplitA, ← qA]
  refine congrArg (fun φ => LinMap.comp φ _) ?_
  apply qJ
  intro x y
  let lhs := LinMap.comp
      (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
        (tensorInterchange A.Mod (tensorMod A.Mod A.Mod) A.Mod (tensorMod A.Mod A.Mod)))
      (tensorMap (tensorAssoc A.Mod A.Mod A.Mod) (tensorAssoc A.Mod A.Mod A.Mod))
  let rhs := LinMap.comp (tensorAssoc (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
      (LinMap.comp (tensorMap (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
        (tensorInterchange (tensorMod A.Mod A.Mod) A.Mod (tensorMod A.Mod A.Mod) A.Mod))
  change lhs.toFun (tmul x y) = rhs.toFun (tmul x y)
  exact congrArg (fun φ => φ.toFun y)
    (qO (f := qH lhs x) (g := qH rhs x) fun b₁ b₂ b₃ =>
      congrArg (fun φ => φ.toFun x)
        (qO (f := qN lhs (tmul (tmul b₁ b₂) b₃))
                       (g := qN rhs (tmul (tmul b₁ b₂) b₃)) fun a₁ a₂ a₃ => rfl))

lemma convMul2_assoc {k : CRing} (A : Bialgebra k)
    (f g h : LinMap (tensorMod A.Mod A.Mod) A.Mod) :
    zK A (zK A f g) h = zK A f (zK A g h) := by
  unfold zK
  change LinMap.comp A.mul
      (LinMap.comp (tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap f g) (comul2 A))) h) (comul2 A)) =
    LinMap.comp A.mul
      (LinMap.comp (tensorMap f (LinMap.comp A.mul (LinMap.comp (tensorMap g h) (comul2 A)))) (comul2 A))
  have hL : tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap f g) (comul2 A))) h =
      LinMap.comp (tensorMap A.mul (LinMap.id A.Mod))
        (LinMap.comp (tensorMap (tensorMap f g) h)
          (tensorMap (comul2 A) (LinMap.id (tensorMod A.Mod A.Mod)))) := by
    rw [qB, qB, qC, qE]
  have hR : tensorMap f (LinMap.comp A.mul (LinMap.comp (tensorMap g h) (comul2 A))) =
      LinMap.comp (tensorMap (LinMap.id A.Mod) A.mul)
        (LinMap.comp (tensorMap f (tensorMap g h))
          (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (comul2 A))) := by
    rw [qB, qB, qC, qE]
  rw [hL, hR]
  simp only [qA]
  rw [← qA A.mul (tensorMap A.mul (LinMap.id A.Mod)), A.mul_assoc]
  simp only [qA]
  rw [comul2_coassoc A, ← qA (tensorMap f (tensorMap g h)),
      ← zD f g h]
  simp only [qA]

lemma antipode_mul {k : CRing} (A : HopfAlgebra k) :
    LinMap.comp A.antipode A.mul =
      LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode A.antipode) (tensorSwap A.Mod A.Mod)) := by
  let f : LinMap (tensorMod A.Mod A.Mod) A.Mod := A.mul
  let g : LinMap (tensorMod A.Mod A.Mod) A.Mod := LinMap.comp A.antipode A.mul
  let h : LinMap (tensorMod A.Mod A.Mod) A.Mod :=
    LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode A.antipode) (tensorSwap A.Mod A.Mod))
  have hgf : zK A.toBialgebra g f = ze A.toBialgebra := by
    unfold zK ze
    dsimp only [f, g]
    have h1 : tensorMap (LinMap.comp A.antipode A.mul) A.mul =
        LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) (tensorMap A.mul A.mul) := by
      rw [qB, qC]
    rw [h1]
    simp only [qA]
    rw [← A.comul_mul]
    have h0 := congrArg (fun φ => LinMap.comp φ A.mul) A.antipode_left
    simp only [qA] at h0
    rw [h0, A.counit_mul]
  have hfh : zK A.toBialgebra f h = ze A.toBialgebra := by
    unfold zK ze
    dsimp only [f, h]
    have hsplit : tensorMap A.mul (LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode A.antipode) (tensorSwap A.Mod A.Mod))) =
        LinMap.comp (tensorMap (LinMap.id A.Mod) A.mul)
          (LinMap.comp (tensorMap A.mul (tensorMap A.antipode A.antipode))
            (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorSwap A.Mod A.Mod))) := by
      rw [qB, qB, qC, qE]
    rw [hsplit]
    have hmul4 : LinMap.comp A.mul (tensorMap (LinMap.id A.Mod) A.mul) =
        LinMap.comp A.mul (LinMap.comp (tensorMap A.mul (LinMap.id A.Mod)) (tensorAssocInv A.Mod A.Mod A.Mod)) := by
      rw [← qA A.mul (tensorMap A.mul (LinMap.id A.Mod)), A.mul_assoc]
      simp only [qA]
      rw [qo, qE]
    simp only [qA]
    rw [← qA A.mul (tensorMap (LinMap.id A.Mod) A.mul), hmul4]
    simp only [qA]
    have hwire1 : LinMap.comp (tensorMap A.mul (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv A.Mod A.Mod A.Mod)
          (LinMap.comp (tensorMap A.mul (tensorMap A.antipode A.antipode))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorSwap A.Mod A.Mod))
              (tensorInterchange A.Mod A.Mod A.Mod A.Mod)))) =
        LinMap.comp
          (tensorMap (LinMap.comp A.mul (tensorMap A.mul (LinMap.id A.Mod))) A.antipode)
          (LinMap.comp
            (tensorMap (tensorAssocInv A.Mod A.Mod A.Mod) (LinMap.id A.Mod))
            (LinMap.comp
              (tensorMap (tensorMap (LinMap.id A.Mod) (tensorMap (LinMap.id A.Mod) A.antipode)) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv A.Mod (tensorMod A.Mod A.Mod) A.Mod)
                (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod (tensorMod A.Mod A.Mod)))
                  (tensorAssoc A.Mod A.Mod (tensorMod A.Mod A.Mod)))))) :=
      qZ fun _ _ _ _ => rfl
    have hstep1 : LinMap.comp (tensorMap A.mul (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv A.Mod A.Mod A.Mod)
          (LinMap.comp (tensorMap A.mul (tensorMap A.antipode A.antipode))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) (tensorSwap A.Mod A.Mod))
              (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul))))) =
        LinMap.comp
          (tensorMap (LinMap.comp A.mul (tensorMap A.mul (LinMap.id A.Mod))) A.antipode)
          (LinMap.comp
            (tensorMap (tensorAssocInv A.Mod A.Mod A.Mod) (LinMap.id A.Mod))
            (LinMap.comp
              (tensorMap (tensorMap (LinMap.id A.Mod) (tensorMap (LinMap.id A.Mod) A.antipode)) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv A.Mod (tensorMod A.Mod A.Mod) A.Mod)
                (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod (tensorMod A.Mod A.Mod)))
                  (LinMap.comp (tensorAssoc A.Mod A.Mod (tensorMod A.Mod A.Mod))
                    (tensorMap A.comul A.comul)))))) := by
      have := congrArg (fun φ => LinMap.comp φ (tensorMap A.comul A.comul)) hwire1
      simp only [qA] at this
      exact this
    rw [hstep1, A.mul_assoc]
    have hpull : LinMap.comp
        (tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) A.mul) (tensorAssoc A.Mod A.Mod A.Mod))) A.antipode)
        (LinMap.comp (tensorMap (tensorAssocInv A.Mod A.Mod A.Mod) (LinMap.id A.Mod))
          (tensorMap (tensorMap (LinMap.id A.Mod) (tensorMap (LinMap.id A.Mod) A.antipode)) (LinMap.id A.Mod))) =
        tensorMap (LinMap.comp A.mul (tensorMap (LinMap.id A.Mod) (LinMap.comp A.mul (tensorMap (LinMap.id A.Mod) A.antipode)))) A.antipode := by
      rw [← qA (tensorMap _ A.antipode), qB, qE,
          qA, qA, qo, qE,
          qB, qE, qA, qB, qC]
    have hpush_b : LinMap.comp (tensorAssocInv A.Mod (tensorMod A.Mod A.Mod) A.Mod)
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod (tensorMod A.Mod A.Mod)))
          (LinMap.comp (tensorAssoc A.Mod A.Mod (tensorMod A.Mod A.Mod)) (tensorMap A.comul A.comul))) =
        LinMap.comp
          (tensorMap (tensorMap (LinMap.id A.Mod) A.comul) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv A.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod A.Mod))
              (LinMap.comp (tensorAssoc A.Mod A.Mod A.Mod) (tensorMap A.comul (LinMap.id A.Mod))))) := by
      have hsplit2 : tensorMap A.comul A.comul =
          LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) A.comul)
            (tensorMap A.comul (LinMap.id A.Mod)) := by
        rw [qB, qC, qE]
      rw [hsplit2]
      have hcomm : LinMap.comp (tensorAssocInv A.Mod (tensorMod A.Mod A.Mod) A.Mod)
          (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod (tensorMod A.Mod A.Mod)))
            (LinMap.comp (tensorAssoc A.Mod A.Mod (tensorMod A.Mod A.Mod))
              (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) A.comul))) =
          LinMap.comp (tensorMap (tensorMap (LinMap.id A.Mod) A.comul) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv A.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod A.Mod))
                (tensorAssoc A.Mod A.Mod A.Mod))) :=
        qO fun _ _ _ => rfl
      have := congrArg (fun φ => LinMap.comp φ (tensorMap A.comul (LinMap.id A.Mod))) hcomm
      simp only [qA] at this
      exact this
    rw [hpush_b]
    have hstep2 := congrArg (fun φ => LinMap.comp φ (LinMap.comp (tensorMap (tensorMap (LinMap.id A.Mod) A.comul) (LinMap.id A.Mod))
      (LinMap.comp (tensorAssocInv A.Mod A.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod A.Mod))
          (LinMap.comp (tensorAssoc A.Mod A.Mod A.Mod) (tensorMap A.comul (LinMap.id A.Mod))))))) hpull
    simp only [qA] at hstep2
    rw [hstep2, ← qA (tensorMap _ A.antipode), qB, qE,
        qA, qB, qC, qA, A.antipode_right]
    have hmul_ue : LinMap.comp A.mul (tensorMap (LinMap.id A.Mod) (LinMap.comp A.unit A.counit)) =
        LinMap.comp (tensorRid A.Mod) (tensorMap (LinMap.id A.Mod) A.counit) := by
      have hsp : tensorMap (LinMap.id A.Mod) (LinMap.comp A.unit A.counit) =
          LinMap.comp (tensorMap (LinMap.id A.Mod) A.unit)
            (tensorMap (LinMap.id A.Mod) A.counit) := by
        rw [qB, qC]
      rw [hsp, ← qA]
      have hm1 : LinMap.comp A.mul (tensorMap (LinMap.id A.Mod) A.unit) = tensorRid A.Mod := by
        have h0 := congrArg (fun φ => LinMap.comp φ (tensorRid A.Mod)) A.mul_one
        rw [qC, qA, qA, tensorRidInv_rid,
            qE] at h0
        exact h0
      rw [hm1]
    rw [hmul_ue]
    have hwire2 : LinMap.comp
        (tensorMap (LinMap.comp (tensorRid A.Mod) (tensorMap (LinMap.id A.Mod) A.counit)) A.antipode)
        (LinMap.comp (tensorAssocInv A.Mod A.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id A.Mod) (tensorSwap A.Mod A.Mod))
            (tensorAssoc A.Mod A.Mod A.Mod))) =
        LinMap.comp (tensorRid (tensorMod A.Mod A.Mod))
          (tensorMap (tensorMap (LinMap.id A.Mod) A.antipode) A.counit) :=
      qO fun a₁ a₂ b => by
        change tmul (A.Mod.smul (A.counit.toFun b) a₁) (A.antipode.toFun a₂) =
          (tensorMod A.Mod A.Mod).smul (A.counit.toFun b) (tmul a₁ (A.antipode.toFun a₂))
        exact qI _ _ _
    have hstep3 := congrArg (fun φ => LinMap.comp φ (tensorMap A.comul (LinMap.id A.Mod))) hwire2
    simp only [qA] at hstep3
    rw [hstep3, ← qA A.mul, tensorRid_nat A.mul]
    simp only [qA]
    rw [qB, qE, qB, qC, A.antipode_right]
    exact qJ fun a b => by
      let ea : k.Carrier := A.counit.toFun a
      let eb : k.Carrier := A.counit.toFun b
      change A.Mod.smul eb (A.unit.toFun (A.counit.toFun a)) = A.unit.toFun (k.mul ea eb)
      exact (A.unit.map_smul eb (A.counit.toFun a)).symm.trans
        (congrArg A.unit.toFun (k.mul_comm eb ea))
  calc g = zK A.toBialgebra g (ze A.toBialgebra) := (convMul2_unit_right A.toBialgebra g).symm
    _ = zK A.toBialgebra g (zK A.toBialgebra f h) := by rw [hfh]
    _ = zK A.toBialgebra (zK A.toBialgebra g f) h := (convMul2_assoc A.toBialgebra g f h).symm
    _ = zK A.toBialgebra (ze A.toBialgebra) h := by rw [hgf]
    _ = h := convMul2_unit_left A.toBialgebra h

lemma antipode_inv_left {k : CRing} (A : HopfAlgebra k) (B : BijectiveAntipode A) :
    LinMap.comp A.mul (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
      (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)) =
    LinMap.comp A.unit A.counit := by
  have hS : LinMap.comp A.antipode
      (LinMap.comp A.mul (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
        (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))) =
      LinMap.comp A.antipode (LinMap.comp A.unit A.counit) := by
    rw [← qA A.antipode A.mul, antipode_mul A]
    simp only [qA]
    rw [← qA (tensorSwap A.Mod A.Mod) (tensorMap B.antipodeInv (LinMap.id A.Mod)),
        qv, qA,
        ← qA (tensorSwap A.Mod A.Mod) (tensorSwap A.Mod A.Mod),
        zn, qC,
        ← qA (tensorMap A.antipode A.antipode),
        qB, qE, B.right_inv,
        A.antipode_left, ← qA A.antipode A.unit, antipode_unit A]
  have hL := congrArg (LinMap.comp B.antipodeInv) hS
  rw [← qA B.antipodeInv A.antipode, ← qA B.antipodeInv A.antipode,
      B.left_inv, qC, qC] at hL
  exact hL

lemma antipode_inv_right {k : CRing} (A : HopfAlgebra k) (B : BijectiveAntipode A) :
    LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
      (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)) =
    LinMap.comp A.unit A.counit := by
  have hS : LinMap.comp A.antipode
      (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
        (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))) =
      LinMap.comp A.antipode (LinMap.comp A.unit A.counit) := by
    rw [← qA A.antipode A.mul, antipode_mul A]
    simp only [qA]
    rw [← qA (tensorSwap A.Mod A.Mod) (tensorMap (LinMap.id A.Mod) B.antipodeInv),
        qv, qA,
        ← qA (tensorSwap A.Mod A.Mod) (tensorSwap A.Mod A.Mod),
        zn, qC,
        ← qA (tensorMap A.antipode A.antipode),
        qB, qE, B.right_inv,
        A.antipode_right, ← qA A.antipode A.unit, antipode_unit A]
  have hL := congrArg (LinMap.comp B.antipodeInv) hS
  rw [← qA B.antipodeInv A.antipode, ← qA B.antipodeInv A.antipode,
      B.left_inv, qC, qC] at hL
  exact hL

-- ============================================================================
-- Section 3: Diagonal Tensor Modules/Comodules & Part (1): Z_r(M_A) ≅ ^A YD_A
-- ============================================================================

lemma tensor_ext4_rl {k : CRing} {A B C D Q : KMod k}
    {f g : LinMap (tensorMod (tensorMod A (tensorMod B C)) D) Q}
    (h : ∀ a b c d, f.toFun (tmul (tmul a (tmul b c)) d) = g.toFun (tmul (tmul a (tmul b c)) d)) :
    f = g := by
  apply qJ
  intro x d
  exact congrArg (fun φ : LinMap (tensorMod A (tensorMod B C)) Q => φ.toFun x)
    (qT (f := qN f d) (g := qN g d) fun a b c => h a b c d)

lemma tensor_ext5_lrr {k : CRing} {A B C D E Q : KMod k}
    {f g : LinMap (tensorMod (tensorMod (tensorMod A B) C) (tensorMod D E)) Q}
    (h : ∀ a b c d e,
      f.toFun (tmul (tmul (tmul a b) c) (tmul d e)) =
        g.toFun (tmul (tmul (tmul a b) c) (tmul d e))) : f = g := by
  apply qJ
  intro x y
  exact congrArg (fun φ : LinMap (tensorMod D E) Q => φ.toFun y)
    (qJ (f := qH f x) (g := qH g x) fun d e =>
      congrArg (fun φ : LinMap (tensorMod (tensorMod A B) C) Q => φ.toFun x)
        (qO (f := qN f (tmul d e)) (g := qN g (tmul d e)) fun a b c => h a b c d e))

lemma rightDrinfeldMod_ext {k : CRing} {A : Bialgebra k}
    {Z₁ Z₂ : RightDrinfeldMod A}
    (hobj : Z₁.obj = Z₂.obj)
    (hhb : ∀ W, hobj ▸ (Z₁.halfBraid W).toLin = (Z₂.halfBraid W).toLin) :
    Z₁ = Z₂ := by
  cases Z₁ with | mk o₁ hb₁ _ _ _ _ =>
  cases Z₂ with | mk o₂ hb₂ _ _ _ _ =>
  dsimp at hobj
  subst hobj
  have h : hb₁ = hb₂ := funext fun W => linIso_ext (hhb W)
  subst h
  rfl

lemma ydLeftRight_ext {k : CRing} {A : Bialgebra k}
    {V₁ V₂ : YDLeftRight A}
    (hmod : V₁.mod = V₂.mod)
    (hco : hmod ▸ V₁.coact = V₂.coact) :
    V₁ = V₂ := by
  cases V₁ with | mk m₁ c₁ _ _ _ =>
  cases V₂ with | mk m₂ c₂ _ _ _ =>
  dsimp at hmod
  subst hmod
  dsimp at hco
  subst hco
  rfl

lemma zv {k : CRing} {A : Bialgebra k} (W₁ W₂ : RightMod A) :
    LinMap.comp (diagRightAct W₁ W₂) (tensorMap (diagRightAct W₁ W₂) (LinMap.id A.Mod)) =
      LinMap.comp (diagRightAct W₁ W₂)
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
          (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)) := by
  unfold diagRightAct
  have hL : LinMap.comp (tensorMap W₁.act W₂.act)
      (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul)
          (tensorMap (LinMap.comp (tensorMap W₁.act W₂.act)
            (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))) (LinMap.id A.Mod)))) =
      LinMap.comp (tensorMap (LinMap.comp W₁.act (tensorMap W₁.act (LinMap.id A.Mod)))
                             (LinMap.comp W₂.act (tensorMap W₂.act (LinMap.id A.Mod))))
        (LinMap.comp
          (LinMap.comp (tensorMap (tensorAssocInv W₁.Mod A.Mod A.Mod) (tensorAssocInv W₂.Mod A.Mod A.Mod))
            (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))
            (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod))) := by
    have h1 : tensorMap (LinMap.comp (tensorMap W₁.act W₂.act)
        (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
          (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))) (LinMap.id A.Mod) =
        LinMap.comp (tensorMap (tensorMap W₁.act W₂.act) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (LinMap.id A.Mod))
            (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) (LinMap.id A.Mod))) := by
      rw [qB, qB, qC, qC]
    rw [h1]
    have h2 : LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul)
        (tensorMap (tensorMap W₁.act W₂.act) (LinMap.id A.Mod)) =
        LinMap.comp (tensorMap (tensorMap W₁.act W₂.act) (LinMap.id (tensorMod A.Mod A.Mod)))
          (tensorMap (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) A.comul) := by
      rw [qB, qB, qC, qE, qC, qE]
    have h3 : LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
        (tensorMap (tensorMap W₁.act W₂.act) (LinMap.id (tensorMod A.Mod A.Mod))) =
        LinMap.comp (tensorMap (tensorMap W₁.act (LinMap.id A.Mod)) (tensorMap W₂.act (LinMap.id A.Mod)))
          (tensorInterchange (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod) A.Mod A.Mod) := by
      rw [← qQ A.Mod A.Mod, qe]
    have h4 : LinMap.comp (tensorInterchange (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod) A.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) A.comul)
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (LinMap.id A.Mod))
            (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) (LinMap.id A.Mod)))) =
        LinMap.comp
          (LinMap.comp (tensorMap (tensorAssocInv W₁.Mod A.Mod A.Mod) (tensorAssocInv W₂.Mod A.Mod A.Mod))
            (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))
            (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)) := by
      have hcomm : LinMap.comp (tensorMap (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) A.comul)
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (LinMap.id A.Mod))
            (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) (LinMap.id A.Mod))) =
          LinMap.comp (tensorMap (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
            (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) A.comul) := by
        rw [qB, qC, qB, qB,
            qC, qE, qC]
      rw [hcomm]
      have hsplit : tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) A.comul =
          LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))
              (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)) :=
        qO fun _ _ _ => rfl
      rw [hsplit]
      have hwire : LinMap.comp (tensorInterchange (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod) A.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
            (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))) =
          LinMap.comp (tensorMap (tensorAssocInv W₁.Mod A.Mod A.Mod) (tensorAssocInv W₂.Mod A.Mod A.Mod))
            (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))) := by
        let lhs := LinMap.comp (tensorInterchange (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod) A.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
            (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod)))
        let rhs := LinMap.comp (tensorMap (tensorAssocInv W₁.Mod A.Mod A.Mod) (tensorAssocInv W₂.Mod A.Mod A.Mod))
          (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
            (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod)))
        change lhs = rhs
        apply qJ
        intro w xy
        exact congrArg (fun φ => φ.toFun xy)
          (qZ (f := qH lhs w) (g := qH rhs w) fun a₁ a₂ b₁ b₂ =>
            congrArg (fun φ => φ.toFun w)
              (qJ (f := qN lhs (tmul (tmul a₁ a₂) (tmul b₁ b₂)))
                          (g := qN rhs (tmul (tmul a₁ a₂) (tmul b₁ b₂))) fun _ _ => rfl))
      have := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))
          (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod))) hwire
      simp only [qA] at this ⊢
      exact this
    simp only [qA]
    rw [← qA (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) (tensorMap (tensorMap W₁.act W₂.act) (LinMap.id A.Mod)),
        h2]
    simp only [qA]
    rw [← qA (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod) (tensorMap (tensorMap W₁.act W₂.act) (LinMap.id (tensorMod A.Mod A.Mod))),
        h3]
    simp only [qA]
    rw [h4, ← qA (tensorMap W₁.act W₂.act), qB]
    simp only [qA]
  simp only [qA] at hL ⊢
  rw [hL, W₁.act_assoc, W₂.act_assoc]
  have hR : LinMap.comp (tensorMap (LinMap.comp W₁.act (LinMap.comp (tensorMap (LinMap.id W₁.Mod) A.mul) (tensorAssoc W₁.Mod A.Mod A.Mod)))
                                   (LinMap.comp W₂.act (LinMap.comp (tensorMap (LinMap.id W₂.Mod) A.mul) (tensorAssoc W₂.Mod A.Mod A.Mod))))
      (LinMap.comp (tensorMap (tensorAssocInv W₁.Mod A.Mod A.Mod) (tensorAssocInv W₂.Mod A.Mod A.Mod))
        (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))
              (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod))))) =
      LinMap.comp (tensorMap W₁.act W₂.act)
        (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod))
            (LinMap.comp (tensorMap A.mul A.mul)
              (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul))))
            (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod))) := by
    rw [← qA (tensorMap _ _), qB]
    simp only [qA, qo, qE]
    have hsp1 : tensorMap (LinMap.comp W₁.act (tensorMap (LinMap.id W₁.Mod) A.mul))
                          (LinMap.comp W₂.act (tensorMap (LinMap.id W₂.Mod) A.mul)) =
        LinMap.comp (tensorMap W₁.act W₂.act)
          (tensorMap (tensorMap (LinMap.id W₁.Mod) A.mul) (tensorMap (LinMap.id W₂.Mod) A.mul)) := by
      rw [qB]
    rw [hsp1]
    simp only [qA]
    rw [← qA (tensorMap (tensorMap (LinMap.id W₁.Mod) A.mul) (tensorMap (LinMap.id W₂.Mod) A.mul)),
        ← qe, qQ]
    simp only [qA]
    rw [← qA (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.mul A.mul)),
        qB, qC,
        ← qA (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) _),
        qB, qC]
    simp only [qA]
  rw [hR, ← A.comul_mul]
  have hsp2 : tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (LinMap.comp A.comul A.mul) =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul)
        (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul) := by
    rw [qB, qC]
  rw [hsp2]
  simp only [qA]

lemma diagRightAct_unit {k : CRing} {A : Bialgebra k} (W₁ W₂ : RightMod A) :
    LinMap.comp (diagRightAct W₁ W₂)
      (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.unit)
        (tensorRidInv (tensorMod W₁.Mod W₂.Mod))) =
      LinMap.id (tensorMod W₁.Mod W₂.Mod) := by
  unfold diagRightAct
  simp only [qA]
  rw [← qA (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul),
      qB, qC, A.comul_unit]
  have hwire : LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
      (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod))
        (LinMap.comp (tensorMap A.unit A.unit) (tensorLidInv (KMod.self k))))
        (tensorRidInv (tensorMod W₁.Mod W₂.Mod))) =
      tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) A.unit) (tensorRidInv W₁.Mod))
                (LinMap.comp (tensorMap (LinMap.id W₂.Mod) A.unit) (tensorRidInv W₂.Mod)) :=
    qJ fun _ _ => rfl
  rw [hwire, qB, W₁.act_unit, W₂.act_unit, qQ]

def tensorRightMod {k : CRing} {A : Bialgebra k} (W₁ W₂ : RightMod A) : RightMod A where
  Mod := tensorMod W₁.Mod W₂.Mod
  act := diagRightAct W₁ W₂
  act_assoc := zv W₁ W₂
  act_unit := diagRightAct_unit W₁ W₂

def rightModActionHom {k : CRing} {A : Bialgebra k} (W : RightMod A) (w : W.Mod.Carrier) :
    RightModHom (RightMod.regular A) W where
  toLin := qH W.act w
  map_act := qJ fun a b =>
    congrArg (fun φ : LinMap (tensorMod (tensorMod W.Mod A.Mod) A.Mod) W.Mod =>
      φ.toFun (tmul (tmul w a) b)) W.act_assoc.symm

def rightModCounitHom {k : CRing} (A : Bialgebra k) :
    RightModHom (RightMod.regular A) (RightMod.unit A) where
  toLin := A.counit
  map_act := qJ fun a b => by
    have hcm : A.counit.toFun (A.mul.toFun (tmul a b)) =
        k.mul (A.counit.toFun a) (A.counit.toFun b) :=
      congrArg (fun f => f.toFun (tmul a b)) A.counit_mul
    let ea : k.Carrier := A.counit.toFun a
    let eb : k.Carrier := A.counit.toFun b
    exact hcm.trans (k.mul_comm ea eb)

def rightModComulHom {k : CRing} (A : Bialgebra k) :
    RightModHom (RightMod.regular A) (tensorRightMod (RightMod.regular A) (RightMod.regular A)) where
  toLin := A.comul
  map_act := by
    dsimp only [RightMod.regular, tensorRightMod, diagRightAct]
    rw [A.comul_mul]
    have h1 : LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) A.comul)
        (tensorMap A.comul (LinMap.id A.Mod)) = tensorMap A.comul A.comul := by
      rw [qB, qC, qE]
    simp only [qA]
    rw [h1]

lemma zC {k : CRing} {A : Bialgebra k}
    (Z : RightDrinfeldMod A) (W : RightMod A) :
    (Z.halfBraid W).toLin =
      LinMap.comp (tensorMap W.act (LinMap.id Z.obj.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod Z.obj.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod Z.obj.Mod) W.Mod)
            (tensorMap (extractLeftCoact Z) (LinMap.id W.Mod)))) := by
  apply qJ
  intro v w
  have hnat := congrArg (fun φ => φ.toFun (tmul v (A.unit.toFun k.one)))
    (Z.halfBraid_nat (rightModActionHom W w))
  have hw : W.act.toFun (tmul w (A.unit.toFun k.one)) = w :=
    congrArg (fun φ => φ.toFun w) W.act_unit
  change (Z.halfBraid W).toLin.toFun (tmul v (W.act.toFun (tmul w (A.unit.toFun k.one)))) =
    (tensorMap (qH W.act w) (LinMap.id Z.obj.Mod)).toFun
      ((Z.halfBraid (RightMod.regular A)).toLin.toFun (tmul v (A.unit.toFun k.one))) at hnat
  rw [hw] at hnat
  have hRHS : (LinMap.comp (tensorMap W.act (LinMap.id Z.obj.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod Z.obj.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod Z.obj.Mod) W.Mod)
            (tensorMap (extractLeftCoact Z) (LinMap.id W.Mod))))).toFun (tmul v w) =
      (tensorMap (qH W.act w) (LinMap.id Z.obj.Mod)).toFun
        ((extractLeftCoact Z).toFun v) := by
    have hlin : LinMap.comp (tensorMap W.act (LinMap.id Z.obj.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod Z.obj.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod Z.obj.Mod) W.Mod)
            (qN (LinMap.id (tensorMod (tensorMod A.Mod Z.obj.Mod) W.Mod)) w))) =
        tensorMap (qH W.act w) (LinMap.id Z.obj.Mod) :=
      qJ fun _ _ => rfl
    exact congrArg (fun φ => φ.toFun ((extractLeftCoact Z).toFun v)) hlin
  exact hnat.trans hRHS.symm

def toYDLeftRight {k : CRing} {A : Bialgebra k} (Z : RightDrinfeldMod A) : YDLeftRight A where
  mod := Z.obj
  coact := extractLeftCoact Z
  coact_coassoc := by
    let cA : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod A.Mod Z.obj.Mod) :=
      (Z.halfBraid (RightMod.regular A)).toLin
    let cAA : LinMap (tensorMod Z.obj.Mod (tensorMod A.Mod A.Mod))
        (tensorMod (tensorMod A.Mod A.Mod) Z.obj.Mod) :=
      (Z.halfBraid (tensorRightMod (RightMod.regular A) (RightMod.regular A))).toLin
    have hnat : LinMap.comp cAA (tensorMap (LinMap.id Z.obj.Mod) A.comul) =
        LinMap.comp (tensorMap A.comul (LinMap.id Z.obj.Mod)) cA :=
      Z.halfBraid_nat (rightModComulHom A)
    have hhex : LinMap.comp (tensorAssoc A.Mod A.Mod Z.obj.Mod) cAA =
        LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
          (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (tensorAssocInv Z.obj.Mod A.Mod A.Mod))) :=
      Z.halfBraid_hex (RightMod.regular A) (RightMod.regular A)
        (zv (RightMod.regular A) (RightMod.regular A))
        (diagRightAct_unit (RightMod.regular A) (RightMod.regular A))
    have hhex' : cAA = LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
          (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (tensorAssocInv Z.obj.Mod A.Mod A.Mod)))) := by
      have h0 := congrArg (LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)) hhex
      rw [← qA (tensorAssocInv A.Mod A.Mod Z.obj.Mod) (tensorAssoc A.Mod A.Mod Z.obj.Mod),
          qw, qC] at h0
      exact h0
    change LinMap.comp (tensorMap A.comul (LinMap.id Z.obj.Mod))
        (LinMap.comp cA (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod))) =
      LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (extractLeftCoact Z)) (extractLeftCoact Z))
    rw [← qA, ← hnat, hhex']
    simp only [qA]
    rw [← qA (tensorMap (LinMap.id Z.obj.Mod) A.comul) (tensorMap (LinMap.id Z.obj.Mod) A.unit),
        qB, qC, A.comul_unit]
    have hunit2 : LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) (LinMap.comp (tensorMap A.unit A.unit) (tensorLidInv (KMod.self k))))
          (tensorRidInv Z.obj.Mod)) =
        LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) A.unit)
          (tensorRidInv Z.obj.Mod) :=
      qV fun _ => rfl
    rw [hunit2, ← qA (tensorMap cA (LinMap.id A.Mod)),
        qB, qC]
    have hsplit : tensorMap (LinMap.comp cA (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod))) A.unit =
        LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod Z.obj.Mod)) A.unit)
          (tensorMap (extractLeftCoact Z) (LinMap.id (KMod.self k))) := by
      rw [qB, qC, qE]
      rfl
    rw [hsplit]
    simp only [qA]
    rw [tensorRidInv_nat (extractLeftCoact Z)]
    have hwire : LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod Z.obj.Mod)) A.unit)
          (tensorRidInv (tensorMod A.Mod Z.obj.Mod))) =
        tensorMap (LinMap.id A.Mod) (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) :=
      qJ fun _ _ => rfl
    have hstep2 := congrArg (fun φ => LinMap.comp φ (extractLeftCoact Z)) hwire
    simp only [qA] at hstep2
    rw [hstep2, ← qA (tensorMap (LinMap.id A.Mod) cA),
        qB, qC]
    rfl
  coact_counit := by
    unfold extractLeftCoact
    have hnat : LinMap.comp (Z.halfBraid (RightMod.unit A)).toLin
        (tensorMap (LinMap.id Z.obj.Mod) A.counit) =
        LinMap.comp (tensorMap A.counit (LinMap.id Z.obj.Mod)) (Z.halfBraid (RightMod.regular A)).toLin :=
      Z.halfBraid_nat (rightModCounitHom A)
    have hstep : LinMap.comp (tensorLid Z.obj.Mod)
        (LinMap.comp (Z.halfBraid (RightMod.unit A)).toLin
          (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.counit)
            (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)))) =
        LinMap.comp (tensorLid Z.obj.Mod)
          (LinMap.comp (tensorMap A.counit (LinMap.id Z.obj.Mod))
            (LinMap.comp (Z.halfBraid (RightMod.regular A)).toLin
              (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)))) :=
      congrArg (fun φ => LinMap.comp (tensorLid Z.obj.Mod)
        (LinMap.comp φ (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)))) hnat
    rw [← hstep, Z.halfBraid_unit]
    exact qV fun v => by
      have hcu : A.counit.toFun (A.unit.toFun k.one) = k.one :=
        congrArg (fun φ => φ.toFun k.one) A.counit_unit
      change Z.obj.Mod.smul (A.counit.toFun (A.unit.toFun k.one)) v = v
      exact (congrArg (fun r => Z.obj.Mod.smul r v) hcu).trans (Z.obj.Mod.one_smul v)
  yd_compat := by
    unfold ydLeftRightLHS ydLeftRightRHS
    have hact := Z.halfBraid_act (RightMod.regular A)
    have hpre := congrArg (fun φ => LinMap.comp φ
      (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod))
                 (LinMap.id A.Mod))) hact
    have hLHS : LinMap.comp (Z.halfBraid (RightMod.regular A)).toLin
        (LinMap.comp (diagRightAct Z.obj (RightMod.regular A))
          (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) (LinMap.id A.Mod))) =
        LinMap.comp (tensorMap A.mul (LinMap.id Z.obj.Mod))
          (LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod Z.obj.Mod) A.Mod)
              (LinMap.comp (tensorMap (LinMap.comp (extractLeftCoact Z) Z.obj.act) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
                  (tensorMap (LinMap.id Z.obj.Mod) A.comul))))) := by
      rw [zC Z (RightMod.regular A)]
      dsimp only [RightMod.regular]
      unfold diagRightAct
      simp only [qA]
      have hmid : LinMap.comp (tensorMap (extractLeftCoact Z) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap Z.obj.act A.mul)
            (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id (tensorMod Z.obj.Mod A.Mod)) A.comul)
                (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) (LinMap.id A.Mod))))) =
          LinMap.comp (tensorMap (LinMap.comp (extractLeftCoact Z) Z.obj.act) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
              (tensorMap (LinMap.id Z.obj.Mod) A.comul)) := by
        have h1 : LinMap.comp (tensorMap (LinMap.id (tensorMod Z.obj.Mod A.Mod)) A.comul)
            (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) (LinMap.id A.Mod)) =
            LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) (LinMap.id (tensorMod A.Mod A.Mod)))
              (tensorMap (LinMap.id Z.obj.Mod) A.comul) := by
          rw [qB, qB, qC, qE, qC, qE]
        rw [h1]
        have h2 : LinMap.comp (tensorMap Z.obj.act A.mul)
            (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
              (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod))
                         (LinMap.id (tensorMod A.Mod A.Mod)))) =
            LinMap.comp (tensorMap Z.obj.act (LinMap.id A.Mod)) (tensorAssocInv Z.obj.Mod A.Mod A.Mod) :=
          qT fun v a₁ a₂ => by
            change tmul (Z.obj.act.toFun (tmul v a₁)) (A.mul.toFun (tmul (A.unit.toFun k.one) a₂)) =
              tmul (Z.obj.act.toFun (tmul v a₁)) a₂
            have h1a : A.mul.toFun (tmul (A.unit.toFun k.one) a₂) = a₂ :=
              congrArg (fun φ => φ.toFun a₂) A.one_mul
            rw [h1a]
        have hstep := congrArg (fun φ => LinMap.comp (tensorMap (extractLeftCoact Z) (LinMap.id A.Mod))
          (LinMap.comp φ (tensorMap (LinMap.id Z.obj.Mod) A.comul))) h2
        simp only [qA] at hstep
        rw [hstep, ← qA (tensorMap (extractLeftCoact Z) (LinMap.id A.Mod)),
            qB, qC]
      exact congrArg (fun φ => LinMap.comp (tensorMap A.mul (LinMap.id Z.obj.Mod))
        (LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod Z.obj.Mod) A.Mod) φ))) hmid
    have hRHS : LinMap.comp (diagRightAct (RightMod.regular A) Z.obj)
        (LinMap.comp (tensorMap (Z.halfBraid (RightMod.regular A)).toLin (LinMap.id A.Mod))
          (tensorMap (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) (LinMap.id A.Mod))) =
        LinMap.comp (tensorMap A.mul Z.obj.act)
          (LinMap.comp (tensorInterchange A.Mod Z.obj.Mod A.Mod A.Mod)
            (tensorMap (extractLeftCoact Z) A.comul)) := by
      unfold diagRightAct
      rw [qB, qC]
      change LinMap.comp (tensorMap A.mul Z.obj.act)
        (LinMap.comp (tensorInterchange A.Mod Z.obj.Mod A.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod Z.obj.Mod)) A.comul)
            (tensorMap (extractLeftCoact Z) (LinMap.id A.Mod)))) = _
      rw [qB, qC, qE]
    exact hLHS.symm.trans (hpre.trans hRHS)

def zB {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftRight A.toBialgebra) (W : RightMod A.toBialgebra) :
    LinMap (tensorMod W.Mod V.mod.Mod) (tensorMod V.mod.Mod W.Mod) :=
  LinMap.comp (tensorSwap W.Mod V.mod.Mod)
    (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.mod.Mod)))
          (tensorMap (LinMap.id W.Mod) V.coact))))

lemma halfBraidOfYDLeftRight_left_inv {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftRight A.toBialgebra) (W : RightMod A.toBialgebra) :
    LinMap.comp (zB V W) (halfBraidOfYDLeftRight V W) =
      LinMap.id (tensorMod V.mod.Mod W.Mod) := by
  unfold zB halfBraidOfYDLeftRight
  simp only [qA]
  have h1 : LinMap.comp (tensorMap (LinMap.id W.Mod) V.coact)
      (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod))) =
      LinMap.comp (tensorMap W.act (LinMap.id (tensorMod A.Mod V.mod.Mod)))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod A.Mod V.mod.Mod))
          (LinMap.comp (tensorSwap (tensorMod A.Mod (tensorMod A.Mod V.mod.Mod)) W.Mod)
            (tensorMap (tensorMap (LinMap.id A.Mod) V.coact) (LinMap.id W.Mod)))) :=
    qO fun _ _ _ => rfl
  have hs1 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.mod.Mod)
    (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.mod.Mod)))
          (LinMap.comp φ (tensorMap V.coact (LinMap.id W.Mod))))))) h1
  simp only [qA] at hs1
  rw [hs1, qB, qC]
  have hco : LinMap.comp (tensorMap (LinMap.id A.Mod) V.coact) V.coact =
      LinMap.comp (tensorAssoc A.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap A.comul (LinMap.id V.mod.Mod)) V.coact) := by
    have h0 := congrArg (LinMap.comp (tensorAssoc A.Mod A.Mod V.mod.Mod)) V.coact_coassoc
    rw [← qA (tensorAssoc A.Mod A.Mod V.mod.Mod) (tensorAssocInv A.Mod A.Mod V.mod.Mod),
        qo, qC] at h0
    exact h0.symm
  rw [hco]
  have hsp : tensorMap (LinMap.comp (tensorAssoc A.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap A.comul (LinMap.id V.mod.Mod)) V.coact)) (LinMap.id W.Mod) =
      LinMap.comp (tensorMap (tensorAssoc A.Mod A.Mod V.mod.Mod) (LinMap.id W.Mod))
        (LinMap.comp (tensorMap (tensorMap A.comul (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
          (tensorMap V.coact (LinMap.id W.Mod))) := by
    rw [qB, qB, qC, qC]
  rw [hsp]
  have hwire : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.mod.Mod)))
          (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod A.Mod V.mod.Mod)))
            (LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod A.Mod V.mod.Mod))
              (LinMap.comp (tensorSwap (tensorMod A.Mod (tensorMod A.Mod V.mod.Mod)) W.Mod)
                (tensorMap (tensorAssoc A.Mod A.Mod V.mod.Mod) (LinMap.id W.Mod))))))) =
      LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))) (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) W.Mod)
              (tensorMap (tensorMap (tensorMap (LinMap.id A.Mod) A.antipode) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))))) :=
    zS fun _ _ _ _ => rfl
  have hs2 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.mod.Mod)
    (LinMap.comp φ (LinMap.comp (tensorMap (tensorMap A.comul (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
      (tensorMap V.coact (LinMap.id W.Mod))))) hwire
  simp only [qA] at hs2 ⊢
  rw [hs2, W.act_assoc]
  rw [← qA (tensorMap (LinMap.comp W.act _) (LinMap.id V.mod.Mod)),
      qB, qC, qA, qA, qo, qE]
  have hpull : LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
        (LinMap.comp (tensorSwap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) W.Mod)
          (LinMap.comp (tensorMap (tensorMap (tensorMap (LinMap.id A.Mod) A.antipode) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
            (tensorMap (tensorMap A.comul (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))))) =
      LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
            (tensorMap (tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul))
                                  (LinMap.id V.mod.Mod)) (LinMap.id W.Mod)))) := by
    rw [qB, qC, qB, qC]
    have hspA : tensorMap (tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul)) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorMap A.mul (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
          (tensorMap (tensorMap (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod)) := by
      rw [qB, qB, qC, qC]
    rw [hspA]
    have hww : LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
          (tensorSwap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) W.Mod)) =
        LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
              (tensorMap (tensorMap A.mul (LinMap.id V.mod.Mod)) (LinMap.id W.Mod)))) :=
      qO fun _ _ _ => rfl
    have := congrArg (fun φ => LinMap.comp φ
      (tensorMap (tensorMap (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))) hww
    simp only [qA] at this ⊢
    exact this
  have hs3 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.mod.Mod)
    (LinMap.comp φ (tensorMap V.coact (LinMap.id W.Mod)))) hpull
  simp only [qA] at hs3
  rw [hs3, A.antipode_right]
  have hfin : LinMap.comp (tensorSwap W.Mod V.mod.Mod)
      (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
            (LinMap.comp (tensorMap (tensorMap (LinMap.comp A.unit A.counit) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
              (tensorMap V.coact (LinMap.id W.Mod)))))) =
      tensorMap (LinMap.comp (tensorLid V.mod.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id V.mod.Mod)) V.coact))
                (LinMap.id W.Mod) := by
    have hspU : tensorMap (tensorMap (LinMap.comp A.unit A.counit) (LinMap.id V.mod.Mod)) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorMap A.unit (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
          (tensorMap (tensorMap A.counit (LinMap.id V.mod.Mod)) (LinMap.id W.Mod)) := by
      rw [qB, qB, qC, qC]
    rw [hspU]
    have hspL : tensorMap (LinMap.comp (tensorLid V.mod.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id V.mod.Mod)) V.coact)) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorLid V.mod.Mod) (LinMap.id W.Mod))
          (LinMap.comp (tensorMap (tensorMap A.counit (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
            (tensorMap V.coact (LinMap.id W.Mod))) := by
      rw [qB, qB, qC, qC]
    rw [hspL]
    have hwireU : LinMap.comp (tensorSwap W.Mod V.mod.Mod)
        (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
              (tensorMap (tensorMap A.unit (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))))) =
        tensorMap (tensorLid V.mod.Mod) (LinMap.id W.Mod) :=
      qO fun r v w => by
        let r0 : k.Carrier := r
        let oneK : (KMod.self k).Carrier := k.one
        have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
          have hr : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
            _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
        change tmul v (W.act.toFun (tmul w (A.unit.toFun r))) = tmul (V.mod.Mod.smul r0 v) w
        rw [h1, qG, W.act.map_smul]
        have hw : W.act.toFun (tmul w (A.unit.toFun oneK)) = w :=
          congrArg (fun φ => φ.toFun w) W.act_unit
        rw [hw, qG, ← qI]
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap A.counit (LinMap.id V.mod.Mod)) (LinMap.id W.Mod))
        (tensorMap V.coact (LinMap.id W.Mod)))) hwireU
    simp only [qA] at this ⊢
    exact this
  rw [hfin, V.coact_counit, qQ]

lemma halfBraidOfYDLeftRight_right_inv {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftRight A.toBialgebra) (W : RightMod A.toBialgebra) :
    LinMap.comp (halfBraidOfYDLeftRight V W) (zB V W) =
      LinMap.id (tensorMod W.Mod V.mod.Mod) := by
  unfold halfBraidOfYDLeftRight zB
  simp only [qA]
  have h1 : LinMap.comp (tensorMap V.coact (LinMap.id W.Mod))
      (LinMap.comp (tensorSwap W.Mod V.mod.Mod)
        (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.mod.Mod)))))) =
      LinMap.comp (tensorSwap W.Mod (tensorMod A.Mod V.mod.Mod))
        (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod A.Mod V.mod.Mod)))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod A.Mod V.mod.Mod))
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id (tensorMod A.Mod V.mod.Mod))))
              (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id A.Mod) V.coact))))) :=
    qT fun _ _ _ => rfl
  have hs1 := congrArg (fun φ => LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
    (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
      (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
        (LinMap.comp φ (tensorMap (LinMap.id W.Mod) V.coact))))) h1
  simp only [qA] at hs1 ⊢
  rw [hs1, qB, qC]
  have hco : LinMap.comp (tensorMap (LinMap.id A.Mod) V.coact) V.coact =
      LinMap.comp (tensorAssoc A.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap A.comul (LinMap.id V.mod.Mod)) V.coact) := by
    have h0 := congrArg (LinMap.comp (tensorAssoc A.Mod A.Mod V.mod.Mod)) V.coact_coassoc
    rw [← qA (tensorAssoc A.Mod A.Mod V.mod.Mod) (tensorAssocInv A.Mod A.Mod V.mod.Mod),
        qo, qC] at h0
    exact h0.symm
  rw [hco]
  have hsp : tensorMap (LinMap.id W.Mod)
      (LinMap.comp (tensorAssoc A.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap A.comul (LinMap.id V.mod.Mod)) V.coact)) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssoc A.Mod A.Mod V.mod.Mod))
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.mod.Mod)))
          (tensorMap (LinMap.id W.Mod) V.coact)) := by
    rw [qB, qB, qC, qC]
  rw [hsp]
  have hwire : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
          (LinMap.comp (tensorSwap W.Mod (tensorMod A.Mod V.mod.Mod))
            (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod A.Mod V.mod.Mod)))
              (LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod A.Mod V.mod.Mod))
                (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id (tensorMod A.Mod V.mod.Mod))))
                  (tensorMap (LinMap.id W.Mod) (tensorAssoc A.Mod A.Mod V.mod.Mod)))))))) =
      LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))) (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
            (tensorMap (LinMap.id W.Mod) (tensorMap (tensorMap A.antipode (LinMap.id A.Mod)) (LinMap.id V.mod.Mod))))) := by
    let lhs := LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
          (LinMap.comp (tensorSwap W.Mod (tensorMod A.Mod V.mod.Mod))
            (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod A.Mod V.mod.Mod)))
              (LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod A.Mod V.mod.Mod))
                (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id (tensorMod A.Mod V.mod.Mod))))
                  (tensorMap (LinMap.id W.Mod) (tensorAssoc A.Mod A.Mod V.mod.Mod))))))))
    let rhs := LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))) (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
          (tensorMap (LinMap.id W.Mod) (tensorMap (tensorMap A.antipode (LinMap.id A.Mod)) (LinMap.id V.mod.Mod)))))
    change lhs = rhs
    apply qJ
    intro w x
    exact congrArg (fun φ => φ.toFun x)
      (qO (f := qH lhs w) (g := qH rhs w) fun _ _ _ => rfl)
  have hs2 := congrArg (fun φ => LinMap.comp φ
    (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.mod.Mod)))
      (tensorMap (LinMap.id W.Mod) V.coact))) hwire
  simp only [qA] at hs2 ⊢
  rw [hs2, W.act_assoc]
  rw [← qA (tensorMap (LinMap.comp W.act _) (LinMap.id V.mod.Mod)),
      qB, qC, qA, qA, qo, qE]
  have hpull : LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (tensorMap A.antipode (LinMap.id A.Mod)) (LinMap.id V.mod.Mod)))
          (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.mod.Mod))))) =
      LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (tensorMap (LinMap.id W.Mod)
            (tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul)) (LinMap.id V.mod.Mod)))) := by
    rw [qB, qC, qB, qC]
    have hspA : tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul)) (LinMap.id V.mod.Mod)) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.mul (LinMap.id V.mod.Mod)))
          (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul) (LinMap.id V.mod.Mod))) := by
      rw [qB, qB, qC, qC]
    rw [hspA]
    have hww : LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) (LinMap.id V.mod.Mod))
        (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod) =
        LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (tensorMap (LinMap.id W.Mod) (tensorMap A.mul (LinMap.id V.mod.Mod)))) :=
      qT fun _ _ _ => rfl
    have := congrArg (fun φ => LinMap.comp φ
      (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul) (LinMap.id V.mod.Mod)))) hww
    simp only [qA] at this ⊢
    exact this
  have hs3 := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id W.Mod) V.coact)) hpull
  simp only [qA] at hs3
  rw [hs3, A.antipode_left]
  have hfin : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.comp A.unit A.counit) (LinMap.id V.mod.Mod)))
          (tensorMap (LinMap.id W.Mod) V.coact))) =
      tensorMap (LinMap.id W.Mod)
        (LinMap.comp (tensorLid V.mod.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id V.mod.Mod)) V.coact)) := by
    have hspU : tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.comp A.unit A.counit) (LinMap.id V.mod.Mod)) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.unit (LinMap.id V.mod.Mod)))
          (tensorMap (LinMap.id W.Mod) (tensorMap A.counit (LinMap.id V.mod.Mod))) := by
      rw [qB, qB, qC, qC]
    rw [hspU]
    have hspL : tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorLid V.mod.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id V.mod.Mod)) V.coact)) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorLid V.mod.Mod))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.counit (LinMap.id V.mod.Mod)))
            (tensorMap (LinMap.id W.Mod) V.coact)) := by
      rw [qB, qB, qC, qC]
    rw [hspL]
    have hwireU : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (tensorMap (LinMap.id W.Mod) (tensorMap A.unit (LinMap.id V.mod.Mod)))) =
        tensorMap (LinMap.id W.Mod) (tensorLid V.mod.Mod) :=
      qT fun w r v => by
        let r0 : k.Carrier := r
        let oneK : (KMod.self k).Carrier := k.one
        have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
          have hr : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
            _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
        change tmul (W.act.toFun (tmul w (A.unit.toFun r))) v = tmul w (V.mod.Mod.smul r0 v)
        rw [h1, qG, W.act.map_smul]
        have hw : W.act.toFun (tmul w (A.unit.toFun oneK)) = w :=
          congrArg (fun φ => φ.toFun w) W.act_unit
        rw [hw, qI, ← qG]
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.counit (LinMap.id V.mod.Mod)))
        (tensorMap (LinMap.id W.Mod) V.coact))) hwireU
    simp only [qA] at this ⊢
    exact this
  rw [hfin, V.coact_counit, qQ]

def ofYDLeftRight {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftRight A.toBialgebra) : RightDrinfeldMod A.toBialgebra where
  obj := V.mod
  halfBraid W :=
    { toLin := halfBraidOfYDLeftRight V W
      invLin := zB V W
      left_inv := halfBraidOfYDLeftRight_left_inv V W
      right_inv := halfBraidOfYDLeftRight_right_inv V W }
  halfBraid_act W := by
    unfold halfBraidOfYDLeftRight diagRightAct
    have hL : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
            (LinMap.comp (tensorMap V.coact (LinMap.id W.Mod))
              (LinMap.comp (tensorMap V.mod.act W.act)
                (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
                  (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul)))))) =
        LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
              (LinMap.comp (tensorMap (ydLeftRightLHS V.mod V.coact) (LinMap.id W.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod W.Mod)
                  (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod A.Mod))
                    (tensorAssoc V.mod.Mod W.Mod A.Mod)))))) := by
      unfold ydLeftRightLHS
      have h1 : LinMap.comp (tensorMap V.coact (LinMap.id W.Mod)) (tensorMap V.mod.act W.act) =
          LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) W.act)
            (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id (tensorMod W.Mod A.Mod))) := by
        rw [qB, qB, qC, qE, qC]
      have h2 : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
              (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) W.act))) =
          LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))) (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id V.mod.Mod))
              (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
                (LinMap.comp (tensorSwap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) W.Mod)
                  (LinMap.comp (tensorMap (tensorAssocInv A.Mod A.Mod V.mod.Mod) (LinMap.id W.Mod))
                    (LinMap.comp (tensorMap (tensorSwap (tensorMod A.Mod V.mod.Mod) A.Mod) (LinMap.id W.Mod))
                      (LinMap.comp (tensorAssocInv (tensorMod A.Mod V.mod.Mod) A.Mod W.Mod)
                        (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) (tensorSwap W.Mod A.Mod)))))))) :=
        qZ fun _ _ _ _ => rfl
      have hstep := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id (tensorMod W.Mod A.Mod)))
          (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
            (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul)))) h2
      simp only [qA] at hstep ⊢
      rw [← qA (tensorMap V.coact (LinMap.id W.Mod)) (tensorMap V.mod.act W.act), h1]
      simp only [qA]
      rw [hstep, W.act_assoc]
      rw [← qA (tensorMap (LinMap.comp W.act _) (LinMap.id V.mod.Mod)),
          qB, qC, qA, qA, qo, qE]
      have hcomm1 : LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) W.Mod)
              (LinMap.comp (tensorMap (tensorAssocInv A.Mod A.Mod V.mod.Mod) (LinMap.id W.Mod))
                (tensorMap (tensorSwap (tensorMod A.Mod V.mod.Mod) A.Mod) (LinMap.id W.Mod))))) =
          LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
              (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
                (tensorMap (LinMap.comp (tensorMap A.mul (LinMap.id V.mod.Mod))
                  (LinMap.comp (tensorAssocInv A.Mod A.Mod V.mod.Mod)
                    (tensorSwap (tensorMod A.Mod V.mod.Mod) A.Mod))) (LinMap.id W.Mod)))) :=
        zS fun _ _ _ _ => rfl
      have hcomm2 : LinMap.comp (tensorAssocInv (tensorMod A.Mod V.mod.Mod) A.Mod W.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) (tensorSwap W.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id (tensorMod W.Mod A.Mod)))
              (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
                (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul)))) =
          LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod A.Mod)
              (tensorMap (LinMap.id V.mod.Mod) A.comul))) (LinMap.id W.Mod))
            (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod W.Mod)
              (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod A.Mod))
                (tensorAssoc V.mod.Mod W.Mod A.Mod))) := by
        have hwire2 : LinMap.comp (tensorAssocInv (tensorMod A.Mod V.mod.Mod) A.Mod W.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) (tensorSwap W.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id (tensorMod W.Mod A.Mod)))
                (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod))) =
            LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id A.Mod))
              (tensorAssocInv V.mod.Mod A.Mod A.Mod)) (LinMap.id W.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod A.Mod A.Mod) W.Mod)
                (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod (tensorMod A.Mod A.Mod)))
                  (tensorAssoc V.mod.Mod W.Mod (tensorMod A.Mod A.Mod)))) :=
          qZ fun _ _ _ _ => rfl
        have hstep2 := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul)) hwire2
        simp only [qA] at hstep2 ⊢
        rw [hstep2]
        have hpush : LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod A.Mod A.Mod) W.Mod)
            (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod (tensorMod A.Mod A.Mod)))
              (LinMap.comp (tensorAssoc V.mod.Mod W.Mod (tensorMod A.Mod A.Mod))
                (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul))) =
            LinMap.comp (tensorMap (tensorMap (LinMap.id V.mod.Mod) A.comul) (LinMap.id W.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod W.Mod)
                (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod A.Mod))
                  (tensorAssoc V.mod.Mod W.Mod A.Mod))) :=
          qO fun _ _ _ => rfl
        rw [hpush, ← qA (tensorMap _ (LinMap.id W.Mod)), qB, qC]
        simp only [qA]
      have hs3 := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorAssocInv (tensorMod A.Mod V.mod.Mod) A.Mod W.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) (tensorSwap W.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.comp V.coact V.mod.act) (LinMap.id (tensorMod W.Mod A.Mod)))
              (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
                (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul)))))) hcomm1
      simp only [qA] at hs3
      rw [hs3, hcomm2, ← qA (tensorMap _ (LinMap.id W.Mod)), qB, qC]
      simp only [qA]
    have hR : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
            (LinMap.comp (tensorMap (ydLeftRightRHS V.mod V.coact) (LinMap.id W.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod W.Mod)
                (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod A.Mod))
                  (tensorAssoc V.mod.Mod W.Mod A.Mod)))))) =
        LinMap.comp (tensorMap W.act V.mod.act)
          (LinMap.comp (tensorInterchange W.Mod V.mod.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.comul)
              (tensorMap (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
                (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
                  (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
                    (tensorMap V.coact (LinMap.id W.Mod))))) (LinMap.id A.Mod)))) := by
      unfold ydLeftRightRHS
      have hL2 : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
              (LinMap.comp (tensorMap (LinMap.comp (tensorMap A.mul V.mod.act)
                (LinMap.comp (tensorInterchange A.Mod V.mod.Mod A.Mod A.Mod) (tensorMap V.coact A.comul))) (LinMap.id W.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod W.Mod)
                  (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod A.Mod))
                    (tensorAssoc V.mod.Mod W.Mod A.Mod)))))) =
          LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) V.mod.act)
            (LinMap.comp
              (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.mod.Mod A.Mod)))
                (LinMap.comp (tensorInterchange (tensorMod W.Mod A.Mod) V.mod.Mod A.Mod A.Mod)
                  (tensorMap (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod) (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod))
                             (LinMap.id (tensorMod A.Mod A.Mod)))))
              (tensorMap (tensorMap V.coact (LinMap.id W.Mod)) A.comul)) := by
        have hsp1 : tensorMap (LinMap.comp (tensorMap A.mul V.mod.act)
            (LinMap.comp (tensorInterchange A.Mod V.mod.Mod A.Mod A.Mod) (tensorMap V.coact A.comul))) (LinMap.id W.Mod) =
            LinMap.comp (tensorMap (LinMap.comp (tensorMap A.mul V.mod.act) (tensorInterchange A.Mod V.mod.Mod A.Mod A.Mod)) (LinMap.id W.Mod))
              (tensorMap (tensorMap V.coact A.comul) (LinMap.id W.Mod)) := by
          rw [qB, qC, qA]
        rw [hsp1]
        have hpush : LinMap.comp (tensorMap (tensorMap V.coact A.comul) (LinMap.id W.Mod))
            (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod W.Mod)
              (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorSwap W.Mod A.Mod))
                (tensorAssoc V.mod.Mod W.Mod A.Mod))) =
            LinMap.comp (tensorAssocInv (tensorMod A.Mod V.mod.Mod) (tensorMod A.Mod A.Mod) W.Mod)
              (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) (tensorSwap W.Mod (tensorMod A.Mod A.Mod)))
                (LinMap.comp (tensorAssoc (tensorMod A.Mod V.mod.Mod) W.Mod (tensorMod A.Mod A.Mod))
                  (tensorMap (tensorMap V.coact (LinMap.id W.Mod)) A.comul))) :=
          qO fun _ _ _ => rfl
        simp only [qA]
        rw [hpush]
        have hww : LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
              (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
                (LinMap.comp (tensorMap (LinMap.comp (tensorMap A.mul V.mod.act) (tensorInterchange A.Mod V.mod.Mod A.Mod A.Mod)) (LinMap.id W.Mod))
                  (LinMap.comp (tensorAssocInv (tensorMod A.Mod V.mod.Mod) (tensorMod A.Mod A.Mod) W.Mod)
                    (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) (tensorSwap W.Mod (tensorMod A.Mod A.Mod)))
                      (tensorAssoc (tensorMod A.Mod V.mod.Mod) W.Mod (tensorMod A.Mod A.Mod))))))) =
            LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) V.mod.act)
              (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.mod.Mod A.Mod)))
                (LinMap.comp (tensorInterchange (tensorMod W.Mod A.Mod) V.mod.Mod A.Mod A.Mod)
                  (tensorMap (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod) (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod))
                             (LinMap.id (tensorMod A.Mod A.Mod))))) :=
          tensor_ext5_lrr fun _ _ _ _ _ => rfl
        have := congrArg (fun φ => LinMap.comp φ (tensorMap (tensorMap V.coact (LinMap.id W.Mod)) A.comul)) hww
        simp only [qA] at this ⊢
        exact this
      have hR2 : LinMap.comp (tensorMap W.act V.mod.act)
          (LinMap.comp (tensorInterchange W.Mod V.mod.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.comul)
              (tensorMap (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
                (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
                  (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
                    (tensorMap V.coact (LinMap.id W.Mod))))) (LinMap.id A.Mod)))) =
          LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))) V.mod.act)
            (LinMap.comp
              (LinMap.comp (tensorInterchange (tensorMod W.Mod A.Mod) V.mod.Mod A.Mod A.Mod)
                (tensorMap (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod) (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod))
                           (LinMap.id (tensorMod A.Mod A.Mod))))
              (tensorMap (tensorMap V.coact (LinMap.id W.Mod)) A.comul)) := by
        rw [qB, qC, qE]
        have hsp : tensorMap (LinMap.comp (tensorMap W.act (LinMap.id V.mod.Mod))
              (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod)
                (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod)
                  (tensorMap V.coact (LinMap.id W.Mod))))) A.comul =
            LinMap.comp (tensorMap (tensorMap W.act (LinMap.id V.mod.Mod)) (LinMap.id (tensorMod A.Mod A.Mod)))
              (LinMap.comp (tensorMap (LinMap.comp (tensorAssocInv W.Mod A.Mod V.mod.Mod) (tensorSwap (tensorMod A.Mod V.mod.Mod) W.Mod))
                                      (LinMap.id (tensorMod A.Mod A.Mod)))
                (tensorMap (tensorMap V.coact (LinMap.id W.Mod)) A.comul)) := by
          rw [qB, qB, qC, qC, qA]
        rw [hsp]
        simp only [qA]
        rw [← qA (tensorInterchange W.Mod V.mod.Mod A.Mod A.Mod) (tensorMap (tensorMap W.act (LinMap.id V.mod.Mod)) _),
            ← qQ A.Mod A.Mod, qe]
        simp only [qA]
        rw [← qA (tensorMap W.act V.mod.act), qB, qQ, qE]
      rw [hL2, hR2, W.act_assoc]
      have hspA : tensorMap (LinMap.comp W.act (LinMap.comp (tensorMap (LinMap.id W.Mod) A.mul) (tensorAssoc W.Mod A.Mod A.Mod))) V.mod.act =
          LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) A.mul)) V.mod.act)
            (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.mod.Mod A.Mod))) := by
        rw [qB, qE, qA]
      rw [hspA]
      simp only [qA]
    simp only [qA] at hL hR ⊢
    rw [hL, V.yd_compat, hR]
  halfBraid_nat {W₁ W₂} f := by
    unfold halfBraidOfYDLeftRight
    have h1 : LinMap.comp (tensorMap V.coact (LinMap.id _)) (tensorMap (LinMap.id V.mod.Mod) f.toLin) =
        LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) f.toLin) (tensorMap V.coact (LinMap.id _)) := by
      rw [qB, qB, qC, qE, qC, qE]
    simp only [qA]
    rw [h1, ← qA (tensorSwap (tensorMod A.Mod V.mod.Mod) _), qv,
        qA, ← qA (tensorAssocInv _ A.Mod V.mod.Mod),
        ← qQ A.Mod V.mod.Mod,
        zT f.toLin (LinMap.id A.Mod) (LinMap.id V.mod.Mod),
        qA, ← qA (tensorMap _ (LinMap.id V.mod.Mod)),
        qB, qC, ← f.map_act]
    have hsplit : tensorMap (LinMap.comp f.toLin W₁.act) (LinMap.id V.mod.Mod) =
        LinMap.comp (tensorMap f.toLin (LinMap.id V.mod.Mod)) (tensorMap W₁.act (LinMap.id V.mod.Mod)) := by
      rw [qB, qC]
    rw [hsplit]
    simp only [qA]
  halfBraid_unit := by
    unfold halfBraidOfYDLeftRight
    dsimp only [RightMod.unit]
    have hwire : LinMap.comp (tensorMap (trivRightAct A.toBialgebra (KMod.self k)) (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv (KMod.self k) A.Mod V.mod.Mod)
          (tensorSwap (tensorMod A.Mod V.mod.Mod) (KMod.self k))) =
        LinMap.comp (tensorSwap V.mod.Mod (KMod.self k))
          (tensorMap (LinMap.comp (tensorLid V.mod.Mod) (tensorMap A.counit (LinMap.id V.mod.Mod)))
                     (LinMap.id (KMod.self k))) :=
      qO fun a v r => by
        let ea : k.Carrier := A.counit.toFun a
        change tmul ((KMod.self k).smul ea r) v = tmul r (V.mod.Mod.smul ea v)
        rw [qG, ← qI]
    have hstep := congrArg (fun φ => LinMap.comp φ (tensorMap V.coact (LinMap.id (KMod.self k)))) hwire
    simp only [qA] at hstep
    rw [hstep, qB, qC, qA, V.coact_counit, qQ, qE]
  halfBraid_hex W₁ W₂ actAssoc actUnit := by
    unfold halfBraidOfYDLeftRight diagRightAct
    -- Use tensor_ext3_r to fix v, w₁, w₂, then compare linear maps applied to V.coact v!
    apply qT
    intro v w₁ w₂
    let fL : LinMap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod)
        (tensorMod W₁.Mod (tensorMod W₂.Mod V.mod.Mod)) :=
      LinMap.comp (tensorAssoc W₁.Mod W₂.Mod V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.comp (tensorMap W₁.act W₂.act) (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)) (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) (tensorMod W₁.Mod W₂.Mod))
              (qN (LinMap.id (tensorMod (tensorMod (tensorMod A.Mod A.Mod) V.mod.Mod) (tensorMod W₁.Mod W₂.Mod))) (tmul w₁ w₂)))))
    let fR : LinMap (tensorMod A.Mod (tensorMod A.Mod V.mod.Mod))
        (tensorMod W₁.Mod (tensorMod W₂.Mod V.mod.Mod)) :=
      LinMap.comp (tensorMap (qH W₁.act w₁)
          (LinMap.comp (tensorMap (qH W₂.act w₂) (LinMap.id V.mod.Mod)) (LinMap.id (tensorMod A.Mod V.mod.Mod))))
        (LinMap.id (tensorMod A.Mod (tensorMod A.Mod V.mod.Mod)))
    have hLHS_eq : (LinMap.comp (tensorAssoc W₁.Mod W₂.Mod V.mod.Mod)
        (LinMap.comp (tensorMap (LinMap.comp (tensorMap W₁.act W₂.act)
          (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
            (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))) (LinMap.id V.mod.Mod))
          (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) A.Mod V.mod.Mod)
            (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) (tensorMod W₁.Mod W₂.Mod))
              (tensorMap V.coact (LinMap.id (tensorMod W₁.Mod W₂.Mod))))))).toFun (tmul v (tmul w₁ w₂)) =
        fL.toFun ((LinMap.comp (tensorMap A.comul (LinMap.id V.mod.Mod)) V.coact).toFun v) := by
      have hlin : LinMap.comp (tensorAssoc W₁.Mod W₂.Mod V.mod.Mod)
          (LinMap.comp (tensorMap (LinMap.comp (tensorMap W₁.act W₂.act)
            (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))) (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) A.Mod V.mod.Mod)
              (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) (tensorMod W₁.Mod W₂.Mod))
                (qN (LinMap.id (tensorMod (tensorMod A.Mod V.mod.Mod) (tensorMod W₁.Mod W₂.Mod))) (tmul w₁ w₂))))) =
          LinMap.comp fL (tensorMap A.comul (LinMap.id V.mod.Mod)) :=
        qJ fun _ _ => rfl
      exact congrArg (fun φ => φ.toFun (V.coact.toFun v)) hlin
    have hRHS_eq : (LinMap.comp (tensorMap (LinMap.id W₁.Mod)
          (LinMap.comp (tensorMap W₂.act (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorAssocInv W₂.Mod A.Mod V.mod.Mod)
              (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W₂.Mod)
                (tensorMap V.coact (LinMap.id W₂.Mod))))))
        (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.comp (tensorMap W₁.act (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorAssocInv W₁.Mod A.Mod V.mod.Mod)
              (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W₁.Mod)
                (tensorMap V.coact (LinMap.id W₁.Mod))))) (LinMap.id W₂.Mod))
            (tensorAssocInv V.mod.Mod W₁.Mod W₂.Mod)))).toFun (tmul v (tmul w₁ w₂)) =
        fR.toFun ((LinMap.comp (tensorMap (LinMap.id A.Mod) V.coact) V.coact).toFun v) := by
      have hlin : LinMap.comp (tensorMap (LinMap.id W₁.Mod)
            (LinMap.comp (tensorMap W₂.act (LinMap.id V.mod.Mod))
              (LinMap.comp (tensorAssocInv W₂.Mod A.Mod V.mod.Mod)
                (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W₂.Mod)
                  (tensorMap V.coact (LinMap.id W₂.Mod))))))
          (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod W₂.Mod)
            (LinMap.comp (tensorMap (LinMap.comp (tensorMap W₁.act (LinMap.id V.mod.Mod))
              (LinMap.comp (tensorAssocInv W₁.Mod A.Mod V.mod.Mod)
                (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W₁.Mod)
                  (qN (LinMap.id (tensorMod (tensorMod A.Mod V.mod.Mod) W₁.Mod)) w₁)))) (LinMap.id W₂.Mod))
              (qN (LinMap.id (tensorMod (tensorMod A.Mod V.mod.Mod) W₂.Mod)) w₂))) =
          LinMap.comp fR (tensorMap (LinMap.id A.Mod) V.coact) :=
        qJ fun a v' => by
          have hinner : LinMap.comp (tensorMap (LinMap.id W₁.Mod)
                (LinMap.comp (tensorMap W₂.act (LinMap.id V.mod.Mod))
                  (LinMap.comp (tensorAssocInv W₂.Mod A.Mod V.mod.Mod)
                    (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) W₂.Mod)
                      (qN (LinMap.id (tensorMod (tensorMod A.Mod V.mod.Mod) W₂.Mod)) w₂)))))
              (qH (LinMap.id (tensorMod W₁.Mod (tensorMod A.Mod V.mod.Mod))) (W₁.act.toFun (tmul w₁ a))) =
              LinMap.comp fR (qH (LinMap.id (tensorMod A.Mod (tensorMod A.Mod V.mod.Mod))) a) :=
            qJ fun _ _ => rfl
          exact congrArg (fun φ => φ.toFun (V.coact.toFun v')) hinner
      exact congrArg (fun φ => φ.toFun (V.coact.toFun v)) hlin
    have hcomp : LinMap.comp fL (tensorAssocInv A.Mod A.Mod V.mod.Mod) = fR :=
      qT fun _ _ _ => rfl
    rw [hLHS_eq, hRHS_eq, V.coact_coassoc]
    exact congrArg (fun φ => φ.toFun ((LinMap.comp (tensorMap (LinMap.id A.Mod) V.coact) V.coact).toFun v)) hcomp

lemma part1_ZModRight_equiv (k : CRing) (A : HopfAlgebra k) :
    ∃ (toYD : RightDrinfeldMod A.toBialgebra → YDLeftRight A.toBialgebra)
      (ofYD : YDLeftRight A.toBialgebra → RightDrinfeldMod A.toBialgebra),
      (∀ Z, ∃ h : (toYD Z).mod = Z.obj,
        h ▸ (toYD Z).coact = extractLeftCoact Z) ∧
      (∀ V, ∃ h : (ofYD V).obj = V.mod,
        ∀ W, h ▸ ((ofYD V).halfBraid W).toLin = halfBraidOfYDLeftRight V W) ∧
      (∀ Z, ofYD (toYD Z) = Z) ∧
      (∀ V, toYD (ofYD V) = V) ∧
      (∀ Z₁ Z₂ (f : RightModHom Z₁.obj Z₂.obj),
        IsZModRightHom Z₁ Z₂ f ↔
          LinMap.comp (extractLeftCoact Z₂) f.toLin =
            LinMap.comp (tensorMap (LinMap.id A.Mod) f.toLin) (extractLeftCoact Z₁)) := by
  refine ⟨toYDLeftRight, ofYDLeftRight, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z; exact ⟨rfl, rfl⟩
  · intro V; exact ⟨rfl, fun _ => rfl⟩
  · intro Z
    exact rightDrinfeldMod_ext rfl fun W => (zC Z W).symm
  · intro V
    refine ydLeftRight_ext rfl ?_
    change LinMap.comp (halfBraidOfYDLeftRight V (RightMod.regular A.toBialgebra))
        (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.unit) (tensorRidInv V.mod.Mod)) = V.coact
    unfold halfBraidOfYDLeftRight
    dsimp only [RightMod.regular]
    have h1 : LinMap.comp (tensorMap V.coact (LinMap.id A.Mod))
        (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.unit) (tensorRidInv V.mod.Mod)) =
        LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) A.unit)
          (LinMap.comp (tensorRidInv (tensorMod A.Mod V.mod.Mod)) V.coact) := by
      rw [← qA, qB, qE, qC]
      have hsp : tensorMap V.coact A.unit =
          LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) A.unit)
            (tensorMap V.coact (LinMap.id (KMod.self k))) := by
        rw [qB, qC, qE]
      rw [hsp, qA, tensorRidInv_nat V.coact]
    have h2 : LinMap.comp (tensorMap A.mul (LinMap.id V.mod.Mod))
        (LinMap.comp (tensorAssocInv A.Mod A.Mod V.mod.Mod)
          (LinMap.comp (tensorSwap (tensorMod A.Mod V.mod.Mod) A.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod V.mod.Mod)) A.unit)
              (tensorRidInv (tensorMod A.Mod V.mod.Mod))))) =
        LinMap.id (tensorMod A.Mod V.mod.Mod) :=
      qJ fun a v => by
        change tmul (A.mul.toFun (tmul (A.unit.toFun k.one) a)) v = tmul a v
        have h1a : A.mul.toFun (tmul (A.unit.toFun k.one) a) = a :=
          congrArg (fun φ => φ.toFun a) A.one_mul
        rw [h1a]
    simp only [qA]
    rw [h1]
    have hs := congrArg (fun φ => LinMap.comp φ V.coact) h2
    simp only [qA, qC] at hs
    exact hs
  · intro Z₁ Z₂ f
    constructor
    · intro h
      exact qV fun v =>
        (congrArg (fun φ => φ.toFun (tmul v (A.unit.toFun k.one))) (h (RightMod.regular A.toBialgebra))).symm
    · intro hco W
      rw [zC Z₁ W, zC Z₂ W]
      simp only [qA]
      have h1 : LinMap.comp (tensorMap (extractLeftCoact Z₂) (LinMap.id W.Mod))
          (tensorMap f.toLin (LinMap.id W.Mod)) =
          LinMap.comp (tensorMap (tensorMap (LinMap.id A.Mod) f.toLin) (LinMap.id W.Mod))
            (tensorMap (extractLeftCoact Z₁) (LinMap.id W.Mod)) := by
        rw [qB, hco, ← qB (tensorMap (LinMap.id A.Mod) f.toLin)]
      rw [h1]
      have hww : LinMap.comp (tensorMap (LinMap.id W.Mod) f.toLin)
          (LinMap.comp (tensorMap W.act (LinMap.id Z₁.obj.Mod))
            (LinMap.comp (tensorAssocInv W.Mod A.Mod Z₁.obj.Mod)
              (tensorSwap (tensorMod A.Mod Z₁.obj.Mod) W.Mod))) =
          LinMap.comp (tensorMap W.act (LinMap.id Z₂.obj.Mod))
            (LinMap.comp (tensorAssocInv W.Mod A.Mod Z₂.obj.Mod)
              (LinMap.comp (tensorSwap (tensorMod A.Mod Z₂.obj.Mod) W.Mod)
                (tensorMap (tensorMap (LinMap.id A.Mod) f.toLin) (LinMap.id W.Mod)))) :=
        qO fun _ _ _ => rfl
      have := congrArg (fun φ => LinMap.comp φ (tensorMap (extractLeftCoact Z₁) (LinMap.id W.Mod))) hww
      simp only [qA] at this ⊢
      exact this

-- ============================================================================
-- Section 4: Diagonal Tensor Comodules & Part (2): Z_l(M^A) ≅ _A YD^A
-- ============================================================================

lemma leftDrinfeldComod_ext {k : CRing} {A : Bialgebra k}
    {Z₁ Z₂ : LeftDrinfeldComod A}
    (hobj : Z₁.obj = Z₂.obj)
    (hhb : ∀ W, hobj ▸ (Z₁.halfBraid W).toLin = (Z₂.halfBraid W).toLin) :
    Z₁ = Z₂ := by
  cases Z₁ with | mk o₁ hb₁ _ _ _ _ =>
  cases Z₂ with | mk o₂ hb₂ _ _ _ _ =>
  dsimp at hobj
  subst hobj
  have h : hb₁ = hb₂ := funext fun W => linIso_ext (hhb W)
  subst h
  rfl

lemma ydLeftModRightComod_ext {k : CRing} {A : Bialgebra k}
    {V₁ V₂ : YDLeftModRightComod A}
    (hco : V₁.comod = V₂.comod)
    (hact : hco ▸ V₁.act = V₂.act) :
    V₁ = V₂ := by
  cases V₁ with | mk c₁ a₁ _ _ _ =>
  cases V₂ with | mk c₂ a₂ _ _ _ =>
  dsimp at hco
  subst hco
  dsimp at hact
  subst hact
  rfl

lemma zJ {k : CRing} {A : Bialgebra k} (W₁ W₂ : RightComod A) :
    LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul) (diagRightCoact W₁ W₂) =
      LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)
        (LinMap.comp (tensorMap (diagRightCoact W₁ W₂) (LinMap.id A.Mod)) (diagRightCoact W₁ W₂)) := by
  unfold diagRightCoact
  rw [← qA (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul),
      qB, qC, A.comul_mul]
  have hsp : tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod))
      (LinMap.comp (tensorMap A.mul A.mul)
        (LinMap.comp (tensorInterchange A.Mod A.Mod A.Mod A.Mod) (tensorMap A.comul A.comul))) =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.mul A.mul))
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
          (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))) := by
    rw [qB, qB, qC, qC]
  rw [hsp]
  simp only [qA]
  have hL : LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.comul A.comul))
      (LinMap.comp (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (tensorMap W₁.coact W₂.coact)) =
      LinMap.comp (tensorInterchange W₁.Mod (tensorMod A.Mod A.Mod) W₂.Mod (tensorMod A.Mod A.Mod))
        (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) A.comul) W₁.coact)
                   (LinMap.comp (tensorMap (LinMap.id W₂.Mod) A.comul) W₂.coact)) := by
    rw [← qQ W₁.Mod W₂.Mod, ← qA, ← qe,
        qA, qB]
  rw [hL, W₁.coact_coassoc, W₂.coact_coassoc]
  have hspA : tensorMap (LinMap.comp (tensorAssoc W₁.Mod A.Mod A.Mod) (LinMap.comp (tensorMap W₁.coact (LinMap.id A.Mod)) W₁.coact))
                        (LinMap.comp (tensorAssoc W₂.Mod A.Mod A.Mod) (LinMap.comp (tensorMap W₂.coact (LinMap.id A.Mod)) W₂.coact)) =
      LinMap.comp (tensorMap (tensorAssoc W₁.Mod A.Mod A.Mod) (tensorAssoc W₂.Mod A.Mod A.Mod))
        (tensorMap (LinMap.comp (tensorMap W₁.coact (LinMap.id A.Mod)) W₁.coact)
                   (LinMap.comp (tensorMap W₂.coact (LinMap.id A.Mod)) W₂.coact)) :=
    (qB _ _ _ _).symm
  rw [hspA]
  have hR : LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)
      (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
        (LinMap.comp (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (tensorMap W₁.coact W₂.coact))) (LinMap.id A.Mod))
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
          (LinMap.comp (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (tensorMap W₁.coact W₂.coact)))) =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.mul A.mul))
        (LinMap.comp
          (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
            (LinMap.comp (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
              (tensorInterchange (tensorMod W₁.Mod A.Mod) A.Mod (tensorMod W₂.Mod A.Mod) A.Mod)))
          (tensorMap (LinMap.comp (tensorMap W₁.coact (LinMap.id A.Mod)) W₁.coact)
                     (LinMap.comp (tensorMap W₂.coact (LinMap.id A.Mod)) W₂.coact))) := by
    have hsp1 : tensorMap (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
        (LinMap.comp (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (tensorMap W₁.coact W₂.coact))) (LinMap.id A.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id A.Mod))
            (tensorMap (tensorMap W₁.coact W₂.coact) (LinMap.id A.Mod))) := by
      rw [qB, qB, qC, qC]
    rw [hsp1]
    simp only [qA]
    rw [← qA (tensorMap (tensorMap W₁.coact W₂.coact) (LinMap.id A.Mod)),
        qB, qE, qC]
    have hsp2 : tensorMap (tensorMap W₁.coact W₂.coact) A.mul =
        LinMap.comp (tensorMap (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) A.mul)
          (tensorMap (tensorMap W₁.coact W₂.coact) (tensorMap (LinMap.id A.Mod) (LinMap.id A.Mod))) := by
      rw [qQ, qB, qC, qE]
    rw [hsp2]
    simp only [qA]
    rw [← qA (tensorMap (tensorMap W₁.coact W₂.coact) (tensorMap (LinMap.id A.Mod) (LinMap.id A.Mod))),
        ← qe, qA, qB]
    have hwireR : LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id A.Mod))
            (tensorMap (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) A.mul))) =
        LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.mul A.mul))
          (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
            (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))) := by
      apply qT
      intro p b₁ b₂
      have hp : qN
          (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul) (LinMap.id A.Mod))
              (LinMap.comp (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id A.Mod))
                (tensorMap (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) A.mul)))) (tmul b₁ b₂) =
          qN
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.mul A.mul))
            (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
              (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod))))) (tmul b₁ b₂) :=
        qZ fun _ _ _ _ => rfl
      exact congrArg (fun φ => φ.toFun p) hp
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorInterchange (tensorMod W₁.Mod A.Mod) A.Mod (tensorMod W₂.Mod A.Mod) A.Mod)
        (tensorMap (LinMap.comp (tensorMap W₁.coact (LinMap.id A.Mod)) W₁.coact)
                   (LinMap.comp (tensorMap W₂.coact (LinMap.id A.Mod)) W₂.coact)))) hwireR
    simp only [qA] at this ⊢
    exact this
  rw [hR]
  have hwire : LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
      (LinMap.comp (tensorInterchange W₁.Mod (tensorMod A.Mod A.Mod) W₂.Mod (tensorMod A.Mod A.Mod))
        (tensorMap (tensorAssoc W₁.Mod A.Mod A.Mod) (tensorAssoc W₂.Mod A.Mod A.Mod))) =
      LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
        (LinMap.comp (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
          (tensorInterchange (tensorMod W₁.Mod A.Mod) A.Mod (tensorMod W₂.Mod A.Mod) A.Mod)) := by
    let lhs := LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorInterchange A.Mod A.Mod A.Mod A.Mod))
      (LinMap.comp (tensorInterchange W₁.Mod (tensorMod A.Mod A.Mod) W₂.Mod (tensorMod A.Mod A.Mod))
        (tensorMap (tensorAssoc W₁.Mod A.Mod A.Mod) (tensorAssoc W₂.Mod A.Mod A.Mod)))
    let rhs := LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod) (tensorMod A.Mod A.Mod))
      (LinMap.comp (tensorMap (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
        (tensorInterchange (tensorMod W₁.Mod A.Mod) A.Mod (tensorMod W₂.Mod A.Mod) A.Mod))
    change lhs = rhs
    apply qJ
    intro x y
    exact congrArg (fun φ => φ.toFun y)
      (qO (f := qH lhs x) (g := qH rhs x) fun b₁ b₂ b₃ =>
        congrArg (fun φ => φ.toFun x)
          (qO (f := qN lhs (tmul (tmul b₁ b₂) b₃))
                         (g := qN rhs (tmul (tmul b₁ b₂) b₃)) fun _ _ _ => rfl))
  have hs := congrArg (fun φ => LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap A.mul A.mul))
    (LinMap.comp φ (tensorMap (LinMap.comp (tensorMap W₁.coact (LinMap.id A.Mod)) W₁.coact)
                              (LinMap.comp (tensorMap W₂.coact (LinMap.id A.Mod)) W₂.coact)))) hwire
  simp only [qA] at hs ⊢
  exact hs

lemma zN {k : CRing} {A : Bialgebra k} (W₁ W₂ : RightComod A) :
    LinMap.comp (tensorRid (tensorMod W₁.Mod W₂.Mod))
      (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.counit) (diagRightCoact W₁ W₂)) =
      LinMap.id (tensorMod W₁.Mod W₂.Mod) := by
  unfold diagRightCoact
  rw [← qA (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.counit),
      qB, qC, A.counit_mul]
  have hsp : tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod))
      (LinMap.comp (tensorLid (KMod.self k)) (tensorMap A.counit A.counit)) =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorLid (KMod.self k)))
        (tensorMap (tensorMap (LinMap.id W₁.Mod) (LinMap.id W₂.Mod)) (tensorMap A.counit A.counit)) := by
    rw [qQ, qB, qC]
  rw [hsp]
  simp only [qA]
  rw [← qA (tensorMap (tensorMap (LinMap.id W₁.Mod) (LinMap.id W₂.Mod)) (tensorMap A.counit A.counit)),
      ← qe, qA, qB]
  have hwire : LinMap.comp (tensorRid (tensorMod W₁.Mod W₂.Mod))
      (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorLid (KMod.self k)))
        (tensorInterchange W₁.Mod (KMod.self k) W₂.Mod (KMod.self k))) =
      tensorMap (tensorRid W₁.Mod) (tensorRid W₂.Mod) :=
    qZ fun w₁ r₁ w₂ r₂ => by
      let r1 : k.Carrier := r₁
      let r2 : k.Carrier := r₂
      change (tensorMod W₁.Mod W₂.Mod).smul (k.mul r1 r2) (tmul w₁ w₂) =
        tmul (W₁.Mod.smul r1 w₁) (W₂.Mod.smul r2 w₂)
      rw [qI, qG, (tensorMod W₁.Mod W₂.Mod).mul_smul]
  have hs := congrArg (fun φ => LinMap.comp φ
    (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) A.counit) W₁.coact)
               (LinMap.comp (tensorMap (LinMap.id W₂.Mod) A.counit) W₂.coact))) hwire
  simp only [qA] at hs ⊢
  rw [hs, qB, W₁.coact_counit, W₂.coact_counit, qQ]

def zF {k : CRing} {A : Bialgebra k} (W₁ W₂ : RightComod A) : RightComod A where
  Mod := tensorMod W₁.Mod W₂.Mod
  coact := diagRightCoact W₁ W₂
  coact_coassoc := zJ W₁ W₂
  coact_counit := zN W₁ W₂

def qY {k : CRing} (A : Bialgebra k) (M : KMod k) : RightComod A where
  Mod := M
  coact := trivRightCoact A M
  coact_coassoc := by
    unfold trivRightCoact
    exact qV fun m => by
      have hcu : A.comul.toFun (A.unit.toFun k.one) = tmul (A.unit.toFun k.one) (A.unit.toFun k.one) :=
        congrArg (fun φ => φ.toFun k.one) A.comul_unit
      exact congrArg (tmul m) hcu
  coact_counit := by
    unfold trivRightCoact
    exact qV fun m => by
      have hcu : A.counit.toFun (A.unit.toFun k.one) = k.one :=
        congrArg (fun φ => φ.toFun k.one) A.counit_unit
      change M.smul (A.counit.toFun (A.unit.toFun k.one)) m = m
      exact (congrArg (fun r => M.smul r m) hcu).trans (M.one_smul m)

def zg {k : CRing} (A : Bialgebra k) (M : KMod k) (m : M.Carrier) :
    RightComodHom (RightComod.unit A) (qY A M) where
  toLin :=
    { toFun := fun r => M.smul r m
      map_add := fun r₁ r₂ => M.add_smul r₁ r₂ m
      map_smul := fun r s => M.mul_smul r s m }
  map_coact := qV fun r => by
    let r0 : k.Carrier := r
    change tmul (M.smul r0 m) (A.unit.toFun k.one) = tmul (M.smul r0 m) (A.unit.toFun k.one)
    rfl

def rightComodUnitHom {k : CRing} (A : Bialgebra k) :
    RightComodHom (RightComod.unit A) (RightComod.regular A) where
  toLin := A.unit
  map_coact := by
    dsimp only [RightComod.unit, RightComod.regular, trivRightCoact]
    rw [A.comul_unit]
    exact qV fun r => by
      let oneK : (KMod.self k).Carrier := k.one
      let r0 : k.Carrier := r
      have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
        have hr : r = (KMod.self k).smul r0 oneK :=
          (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
        calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
          _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
      change tmul (A.unit.toFun oneK) (A.unit.toFun r) = tmul (A.unit.toFun r) (A.unit.toFun oneK)
      rw [h1, qG, ← qI]

def rightComodMulHom {k : CRing} (A : Bialgebra k) :
    RightComodHom (zF (RightComod.regular A) (RightComod.regular A))
                  (RightComod.regular A) where
  toLin := A.mul
  map_coact := by
    dsimp only [RightComod.regular, zF, diagRightCoact]
    rw [A.comul_mul]
    rw [← qA (tensorMap A.mul (LinMap.id A.Mod)),
        qB, qE, qC]

def rightComodCoactHom {k : CRing} {A : Bialgebra k} (W : RightComod A) :
    RightComodHom W (zF (qY A W.Mod) (RightComod.regular A)) where
  toLin := W.coact
  map_coact := by
    dsimp only [zF, qY, RightComod.regular, diagRightCoact, trivRightCoact]
    have h1 : LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) A.mul)
        (LinMap.comp (tensorInterchange W.Mod A.Mod A.Mod A.Mod)
          (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) A.unit) (tensorRidInv W.Mod)) A.comul)) =
        LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod) (tensorMap (LinMap.id W.Mod) A.comul) := by
      have hsp : tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) A.unit) (tensorRidInv W.Mod)) A.comul =
          LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) A.unit) (tensorRidInv W.Mod)) (LinMap.id (tensorMod A.Mod A.Mod)))
            (tensorMap (LinMap.id W.Mod) A.comul) := by
        rw [qB, qC, qE]
      rw [hsp]
      have hwire : LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) A.mul)
          (LinMap.comp (tensorInterchange W.Mod A.Mod A.Mod A.Mod)
            (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) A.unit) (tensorRidInv W.Mod))
                       (LinMap.id (tensorMod A.Mod A.Mod)))) =
          tensorAssocInv W.Mod A.Mod A.Mod :=
        qT fun w a₁ a₂ => by
          change tmul (tmul w a₁) (A.mul.toFun (tmul (A.unit.toFun k.one) a₂)) = tmul (tmul w a₁) a₂
          have h1a : A.mul.toFun (tmul (A.unit.toFun k.one) a₂) = a₂ :=
            congrArg (fun φ => φ.toFun a₂) A.one_mul
          rw [h1a]
      have := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id W.Mod) A.comul)) hwire
      simp only [qA] at this ⊢
      exact this
    have hs := congrArg (fun φ => LinMap.comp φ W.coact) h1
    simp only [qA] at hs ⊢
    rw [hs, W.coact_coassoc, ← qA (tensorAssocInv W.Mod A.Mod A.Mod) (tensorAssoc W.Mod A.Mod A.Mod),
        qw, qC]

lemma leftDrinfeldComod_triv {k : CRing} {A : Bialgebra k}
    (Z : LeftDrinfeldComod A) (M : KMod k) :
    (Z.halfBraid (qY A M)).toLin = tensorSwap M Z.obj.Mod := by
  apply qJ
  intro m v
  have hnat := congrArg (fun φ => φ.toFun (tmul k.one v))
    (Z.halfBraid_nat (zg A M m))
  have hm : M.smul k.one m = m := M.one_smul m
  change (Z.halfBraid (qY A M)).toLin.toFun (tmul (M.smul k.one m) v) =
    (tensorMap (LinMap.id Z.obj.Mod) (zg A M m).toLin).toFun
      ((Z.halfBraid (RightComod.unit A)).toLin.toFun (tmul k.one v)) at hnat
  rw [hm, Z.halfBraid_unit] at hnat
  change (Z.halfBraid (qY A M)).toLin.toFun (tmul m v) = tmul v (M.smul k.one m) at hnat
  rw [hm] at hnat
  exact hnat

lemma qz {k : CRing} {A : Bialgebra k}
    (Z : LeftDrinfeldComod A) (W : RightComod A) :
    (Z.halfBraid W).toLin =
      LinMap.comp (tensorSwap W.Mod Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (extractLeftAct Z))
          (LinMap.comp (tensorAssoc W.Mod A.Mod Z.obj.Mod)
            (tensorMap W.coact (LinMap.id Z.obj.Mod)))) := by
  let cW : LinMap (tensorMod W.Mod Z.obj.Mod) (tensorMod Z.obj.Mod W.Mod) := (Z.halfBraid W).toLin
  let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
    (Z.halfBraid (RightComod.regular A)).toLin
  let cT : LinMap (tensorMod W.Mod Z.obj.Mod) (tensorMod Z.obj.Mod W.Mod) :=
    (Z.halfBraid (qY A W.Mod)).toLin
  let cTA : LinMap (tensorMod (tensorMod W.Mod A.Mod) Z.obj.Mod)
      (tensorMod Z.obj.Mod (tensorMod W.Mod A.Mod)) :=
    (Z.halfBraid (zF (qY A W.Mod) (RightComod.regular A))).toLin
  have hnat : LinMap.comp cTA (tensorMap W.coact (LinMap.id Z.obj.Mod)) =
      LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) W.coact) cW :=
    Z.halfBraid_nat (rightComodCoactHom W)
  have hhex : LinMap.comp (tensorAssocInv Z.obj.Mod W.Mod A.Mod) cTA =
      LinMap.comp (tensorMap cT (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) cA) (tensorAssoc W.Mod A.Mod Z.obj.Mod))) :=
    Z.halfBraid_hex (qY A W.Mod) (RightComod.regular A)
      (zJ (qY A W.Mod) (RightComod.regular A))
      (zN (qY A W.Mod) (RightComod.regular A))
  have hcT : cT = tensorSwap W.Mod Z.obj.Mod := leftDrinfeldComod_triv Z W.Mod
  rw [hcT] at hhex
  have hproj : LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) (LinMap.comp (tensorRid W.Mod) (tensorMap (LinMap.id W.Mod) A.counit)))
      (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) W.coact) cW) = cW := by
    rw [← qA, qB, qC, qA, W.coact_counit,
        qQ, qC]
  have hstep := congrArg (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) (LinMap.comp (tensorRid W.Mod) (tensorMap (LinMap.id W.Mod) A.counit)))) hnat
  rw [hproj] at hstep
  change cW = _
  rw [← hstep]
  have hcTA : cTA = LinMap.comp (tensorAssoc Z.obj.Mod W.Mod A.Mod)
      (LinMap.comp (tensorMap (tensorSwap W.Mod Z.obj.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) cA) (tensorAssoc W.Mod A.Mod Z.obj.Mod)))) := by
    have h0 := congrArg (LinMap.comp (tensorAssoc Z.obj.Mod W.Mod A.Mod)) hhex
    rw [← qA (tensorAssoc Z.obj.Mod W.Mod A.Mod) (tensorAssocInv Z.obj.Mod W.Mod A.Mod),
        qo, qC] at h0
    exact h0
  rw [hcTA]
  have hwire : LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) (LinMap.comp (tensorRid W.Mod) (tensorMap (LinMap.id W.Mod) A.counit)))
      (LinMap.comp (tensorAssoc Z.obj.Mod W.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorSwap W.Mod Z.obj.Mod) (LinMap.id A.Mod))
          (tensorAssocInv W.Mod Z.obj.Mod A.Mod))) =
      LinMap.comp (tensorSwap W.Mod Z.obj.Mod)
        (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit))) :=
    qT fun w v a => by
      let ea : k.Carrier := A.counit.toFun a
      change tmul v (W.Mod.smul ea w) = tmul (Z.obj.Mod.smul ea v) w
      rw [qG, ← qI]
  have hs := congrArg (fun φ => LinMap.comp φ
    (LinMap.comp (tensorMap (LinMap.id W.Mod) cA)
      (LinMap.comp (tensorAssoc W.Mod A.Mod Z.obj.Mod) (tensorMap W.coact (LinMap.id Z.obj.Mod))))) hwire
  simp only [qA] at hs ⊢
  rw [hs, ← qA (tensorMap (LinMap.id W.Mod) _), qB, qC]
  rfl

def toYDLeftModRightComod {k : CRing} {A : Bialgebra k}
    (Z : LeftDrinfeldComod A) : YDLeftModRightComod A where
  comod := Z.obj
  act := extractLeftAct Z
  act_assoc := by
    let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      (Z.halfBraid (RightComod.regular A)).toLin
    let cAA : LinMap (tensorMod (tensorMod A.Mod A.Mod) Z.obj.Mod)
        (tensorMod Z.obj.Mod (tensorMod A.Mod A.Mod)) :=
      (Z.halfBraid (zF (RightComod.regular A) (RightComod.regular A))).toLin
    have hnat : LinMap.comp cA (tensorMap A.mul (LinMap.id Z.obj.Mod)) =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul) cAA :=
      Z.halfBraid_nat (rightComodMulHom A)
    have hhex : LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod) cAA =
        LinMap.comp (tensorMap cA (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) cA) (tensorAssoc A.Mod A.Mod Z.obj.Mod))) :=
      Z.halfBraid_hex (RightComod.regular A) (RightComod.regular A)
        (zJ (RightComod.regular A) (RightComod.regular A))
        (zN (RightComod.regular A) (RightComod.regular A))
    have hcAA : cAA = LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
        (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) cA) (tensorAssoc A.Mod A.Mod Z.obj.Mod)))) := by
      have h0 := congrArg (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)) hhex
      rw [← qA (tensorAssoc Z.obj.Mod A.Mod A.Mod) (tensorAssocInv Z.obj.Mod A.Mod A.Mod),
          qo, qC] at h0
      exact h0
    change LinMap.comp (tensorRid Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.counit)
          (LinMap.comp cA (tensorMap A.mul (LinMap.id Z.obj.Mod)))) =
      LinMap.comp (extractLeftAct Z)
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (extractLeftAct Z))
          (tensorAssoc A.Mod A.Mod Z.obj.Mod))
    rw [hnat, hcAA]
    rw [← qA (tensorMap (LinMap.id Z.obj.Mod) A.counit),
        qB, qC, A.counit_mul]
    have hwire1 : LinMap.comp (tensorRid Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) (LinMap.comp (tensorLid (KMod.self k)) (tensorMap A.counit A.counit)))
          (tensorAssoc Z.obj.Mod A.Mod A.Mod)) =
        LinMap.comp (tensorRid Z.obj.Mod)
          (LinMap.comp (tensorMap (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit)) A.counit)
            (LinMap.id (tensorMod (tensorMod Z.obj.Mod A.Mod) A.Mod))) :=
      qO fun v a₁ a₂ => by
        let e1 : k.Carrier := A.counit.toFun a₁
        let e2 : k.Carrier := A.counit.toFun a₂
        change Z.obj.Mod.smul (k.mul e1 e2) v = Z.obj.Mod.smul e2 (Z.obj.Mod.smul e1 v)
        rw [k.mul_comm e1 e2, Z.obj.Mod.mul_smul]
    rw [qE] at hwire1
    have hs1 := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id A.Mod) cA) (tensorAssoc A.Mod A.Mod Z.obj.Mod))))) hwire1
    simp only [qA] at hs1 ⊢
    rw [hs1, ← qA (tensorMap (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit)) A.counit),
        qB, qE]
    have hwire2 :
        LinMap.comp (tensorRid Z.obj.Mod) (LinMap.comp (tensorMap (extractLeftAct Z) A.counit) (tensorAssocInv A.Mod Z.obj.Mod A.Mod)) =
        LinMap.comp (extractLeftAct Z) (tensorMap (LinMap.id A.Mod) (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit))) :=
      qT fun a v b => by
        let eb : k.Carrier := A.counit.toFun b
        change Z.obj.Mod.smul eb ((extractLeftAct Z).toFun (tmul a v)) =
          (extractLeftAct Z).toFun (tmul a (Z.obj.Mod.smul eb v))
        rw [qG, (extractLeftAct Z).map_smul]
    have hs2 := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (LinMap.id A.Mod) cA) (tensorAssoc A.Mod A.Mod Z.obj.Mod))) hwire2
    simp only [qA] at hs2 ⊢
    change LinMap.comp (tensorRid Z.obj.Mod)
        (LinMap.comp (tensorMap (extractLeftAct Z) A.counit)
          (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) cA) (tensorAssoc A.Mod A.Mod Z.obj.Mod)))) = _
    rw [hs2, ← qA (tensorMap (LinMap.id A.Mod) _), qB, qC]
    rfl
  act_unit := by
    let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      (Z.halfBraid (RightComod.regular A)).toLin
    have hnat : LinMap.comp cA (tensorMap A.unit (LinMap.id Z.obj.Mod)) =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (Z.halfBraid (RightComod.unit A)).toLin :=
      Z.halfBraid_nat (rightComodUnitHom A)
    change LinMap.comp (tensorRid Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.counit)
          (LinMap.comp cA (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)))) =
      LinMap.id Z.obj.Mod
    rw [← qA cA, hnat, Z.halfBraid_unit]
    exact qV fun v => by
      have hcu : A.counit.toFun (A.unit.toFun k.one) = k.one :=
        congrArg (fun φ => φ.toFun k.one) A.counit_unit
      change Z.obj.Mod.smul (A.counit.toFun (A.unit.toFun k.one)) v = v
      exact (congrArg (fun r => Z.obj.Mod.smul r v) hcu).trans (Z.obj.Mod.one_smul v)
  yd_compat := by
    unfold ydLeftModRightComodLHS ydLeftModRightComodRHS
    let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      (Z.halfBraid (RightComod.regular A)).toLin
    have hco : LinMap.comp (diagRightCoact Z.obj (RightComod.regular A)) cA =
        LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (diagRightCoact (RightComod.regular A) Z.obj) :=
      Z.halfBraid_coact (RightComod.regular A)
    have hcA_eq : cA = LinMap.comp (tensorSwap A.Mod Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (extractLeftAct Z))
          (LinMap.comp (tensorAssoc A.Mod A.Mod Z.obj.Mod)
            (tensorMap A.comul (LinMap.id Z.obj.Mod)))) :=
      qz Z (RightComod.regular A)
    let proj : LinMap (tensorMod (tensorMod Z.obj.Mod A.Mod) A.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      tensorMap (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit)) (LinMap.id A.Mod)
    have hpost := congrArg (LinMap.comp proj) hco
    -- LHS: proj ∘ diagRightCoact Z A ∘ cA = ydLeftModRightComodLHS
    have hLHS : LinMap.comp proj (LinMap.comp (diagRightCoact Z.obj (RightComod.regular A)) cA) =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
          (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
            (LinMap.comp (tensorSwap A.Mod (tensorMod Z.obj.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp Z.obj.coact (extractLeftAct Z)))
                (LinMap.comp (tensorAssoc A.Mod A.Mod Z.obj.Mod)
                  (tensorMap A.comul (LinMap.id Z.obj.Mod)))))) := by
      dsimp only [proj, RightComod.regular]
      unfold diagRightCoact
      rw [hcA_eq]
      simp only [qA]
      rw [← qA (tensorMap (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit)) (LinMap.id A.Mod)),
          qB, qE, qC]
      have h1 : LinMap.comp (tensorMap (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit)) A.mul)
          (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap Z.obj.coact A.comul) (tensorSwap A.Mod Z.obj.Mod))) =
          LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
            (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
              (LinMap.comp (tensorSwap A.Mod (tensorMod Z.obj.Mod A.Mod))
                (tensorMap (LinMap.comp (tensorLid A.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id A.Mod)) A.comul)) Z.obj.coact))) := by
        have hsp1 : tensorMap (LinMap.comp (tensorLid A.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id A.Mod)) A.comul)) Z.obj.coact =
            LinMap.comp (tensorMap (LinMap.comp (tensorLid A.Mod) (tensorMap A.counit (LinMap.id A.Mod))) (LinMap.id (tensorMod Z.obj.Mod A.Mod)))
              (tensorMap A.comul Z.obj.coact) := by
          rw [qB, qC, qA]
        rw [hsp1, ← qv A.comul Z.obj.coact]
        have hwire : LinMap.comp (tensorMap (LinMap.comp (tensorRid Z.obj.Mod) (tensorMap (LinMap.id Z.obj.Mod) A.counit)) A.mul)
            (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
              (tensorSwap (tensorMod A.Mod A.Mod) (tensorMod Z.obj.Mod A.Mod))) =
            LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
              (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
                (LinMap.comp (tensorSwap A.Mod (tensorMod Z.obj.Mod A.Mod))
                  (tensorMap (LinMap.comp (tensorLid A.Mod) (tensorMap A.counit (LinMap.id A.Mod))) (LinMap.id (tensorMod Z.obj.Mod A.Mod))))) :=
          qZ fun a₁ a₂ v b => by
            let e1 : k.Carrier := A.counit.toFun a₁
            change tmul (Z.obj.Mod.smul e1 v) (A.mul.toFun (tmul b a₂)) =
              tmul v (A.mul.toFun (tmul b (A.Mod.smul e1 a₂)))
            rw [qG, A.mul.map_smul, qG, ← qI]
        have hs := congrArg (fun φ => LinMap.comp φ (tensorMap A.comul Z.obj.coact)) hwire
        simp only [qA] at hs ⊢
        exact hs
      have hs1 := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorMap (LinMap.id A.Mod) (extractLeftAct Z))
          (LinMap.comp (tensorAssoc A.Mod A.Mod Z.obj.Mod) (tensorMap A.comul (LinMap.id Z.obj.Mod))))) h1
      simp only [qA] at hs1 ⊢
      rw [hs1, A.counit_left, ← qA (tensorMap (LinMap.id A.Mod) Z.obj.coact),
          qB, qC]
    -- RHS: proj ∘ (cA ⊗ id) ∘ diagRightCoact A Z = ydLeftModRightComodRHS
    have hRHS : LinMap.comp proj (LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (diagRightCoact (RightComod.regular A) Z.obj)) =
        LinMap.comp (tensorMap (extractLeftAct Z) A.mul)
          (LinMap.comp (tensorInterchange A.Mod A.Mod Z.obj.Mod A.Mod)
            (tensorMap A.comul Z.obj.coact)) := by
      dsimp only [proj, RightComod.regular]
      unfold diagRightCoact
      rw [← qA (tensorMap _ (LinMap.id A.Mod)) (tensorMap cA (LinMap.id A.Mod)),
          qB, qC]
      change LinMap.comp (tensorMap (extractLeftAct Z) (LinMap.id A.Mod))
        (LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod Z.obj.Mod)) A.mul)
          (LinMap.comp (tensorInterchange A.Mod A.Mod Z.obj.Mod A.Mod)
            (tensorMap A.comul Z.obj.coact))) = _
      rw [← qA (tensorMap (extractLeftAct Z) (LinMap.id A.Mod)),
          qB, qE, qC]
    exact hLHS.symm.trans (hpost.trans hRHS)

def qi {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftModRightComod A.toBialgebra) (W : RightComod A.toBialgebra) :
    LinMap (tensorMod V.comod.Mod W.Mod) (tensorMod W.Mod V.comod.Mod) :=
  LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
    (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.comod.Mod)))
      (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
        (LinMap.comp (tensorMap W.coact (LinMap.id V.comod.Mod))
          (tensorSwap V.comod.Mod W.Mod))))

lemma halfBraidOfYDLeftModRightComod_left_inv {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftModRightComod A.toBialgebra) (W : RightComod A.toBialgebra) :
    LinMap.comp (qi V W) (halfBraidOfYDLeftModRightComod V W) =
      LinMap.id (tensorMod W.Mod V.comod.Mod) := by
  unfold qi halfBraidOfYDLeftModRightComod
  simp only [qA]
  rw [← qA (tensorSwap V.comod.Mod W.Mod) (tensorSwap W.Mod V.comod.Mod),
      zn, qC,
      ← qA (tensorMap W.coact (LinMap.id V.comod.Mod)),
      qB, qE, qC]
  have h1 : tensorMap W.coact V.act =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.act)
        (tensorMap W.coact (LinMap.id (tensorMod A.Mod V.comod.Mod))) := by
    rw [qB, qC, qE]
  rw [h1]
  simp only [qA]
  rw [← qA (tensorMap W.coact (LinMap.id (tensorMod A.Mod V.comod.Mod))) (tensorAssoc W.Mod A.Mod V.comod.Mod),
      ← qQ A.Mod V.comod.Mod,
      ← zD W.coact (LinMap.id A.Mod) (LinMap.id V.comod.Mod),
      qA, qB, qC]
  have hco : LinMap.comp (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact := W.coact_coassoc.symm
  have hwire1 : LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.comod.Mod)))
        (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.act)
            (tensorAssoc (tensorMod W.Mod A.Mod) A.Mod V.comod.Mod)))) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp V.act (LinMap.comp (tensorMap (LinMap.id A.Mod) V.act) (tensorAssoc A.Mod A.Mod V.comod.Mod))))
        (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
          (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id A.Mod))) (LinMap.id V.comod.Mod))
            (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod)))) :=
    zS fun _ _ _ _ => rfl
  have hs1 := congrArg (fun φ => LinMap.comp φ
    (tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod))) hwire1
  simp only [qA] at hs1 ⊢
  rw [hs1, ← V.act_assoc,
      ← qA (tensorMap (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id A.Mod))) (LinMap.id V.comod.Mod)),
      qB, qC, qB, qC, qA, hco]
  have hpull : LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp V.act (tensorMap A.mul (LinMap.id V.comod.Mod))))
      (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
        (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id A.Mod)))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact)) (LinMap.id V.comod.Mod))) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
        (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
          (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul))) (LinMap.id V.comod.Mod))
            (tensorMap W.coact (LinMap.id V.comod.Mod)))) := by
    rw [← qA (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id A.Mod))),
        qB, qC]
    have hsp1 : tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul)) W.coact) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul)) (LinMap.id V.comod.Mod))
          (tensorMap W.coact (LinMap.id V.comod.Mod)) := by
      rw [qB, qC]
    have hsp2 : tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul))) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.mul) (LinMap.id V.comod.Mod))
          (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul)) (LinMap.id V.comod.Mod)) := by
      rw [qB, qB, qC, qC]
    rw [hsp1, hsp2]
    have hww : LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp V.act (tensorMap A.mul (LinMap.id V.comod.Mod))))
        (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
          (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
            (tensorMap (tensorMap (LinMap.id W.Mod) A.mul) (LinMap.id V.comod.Mod))) :=
      qO fun _ _ _ => rfl
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap A.antipode (LinMap.id A.Mod)) A.comul)) (LinMap.id V.comod.Mod))
        (tensorMap W.coact (LinMap.id V.comod.Mod)))) hww
    simp only [qA] at this ⊢
    exact this
  rw [hpull, A.antipode_left]
  have hfin : LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
      (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
        (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.unit A.counit)) (LinMap.id V.comod.Mod))
          (tensorMap W.coact (LinMap.id V.comod.Mod)))) =
      tensorMap (LinMap.comp (tensorRid W.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.counit) W.coact))
                (LinMap.id V.comod.Mod) := by
    have hspU : tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.unit A.counit)) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.unit) (LinMap.id V.comod.Mod))
          (tensorMap (tensorMap (LinMap.id W.Mod) A.counit) (LinMap.id V.comod.Mod)) := by
      rw [qB, qB, qC, qC]
    have hspR : tensorMap (LinMap.comp (tensorRid W.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.counit) W.coact)) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorRid W.Mod) (LinMap.id V.comod.Mod))
          (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.counit) (LinMap.id V.comod.Mod))
            (tensorMap W.coact (LinMap.id V.comod.Mod))) := by
      rw [qB, qB, qC, qC]
    rw [hspU, hspR]
    have hwireU : LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
        (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
          (tensorMap (tensorMap (LinMap.id W.Mod) A.unit) (LinMap.id V.comod.Mod))) =
        tensorMap (tensorRid W.Mod) (LinMap.id V.comod.Mod) :=
      qO fun w r v => by
        let r0 : k.Carrier := r
        let oneK : (KMod.self k).Carrier := k.one
        have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
          have hr : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
            _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
        change tmul w (V.act.toFun (tmul (A.unit.toFun r) v)) = tmul (W.Mod.smul r0 w) v
        rw [h1, qI, V.act.map_smul]
        have hv : V.act.toFun (tmul (A.unit.toFun oneK) v) = v :=
          congrArg (fun φ => φ.toFun v) V.act_unit
        rw [hv, qG, ← qI]
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.counit) (LinMap.id V.comod.Mod))
        (tensorMap W.coact (LinMap.id V.comod.Mod)))) hwireU
    simp only [qA] at this ⊢
    exact this
  rw [hfin, W.coact_counit, qQ]

lemma halfBraidOfYDLeftModRightComod_right_inv {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftModRightComod A.toBialgebra) (W : RightComod A.toBialgebra) :
    LinMap.comp (halfBraidOfYDLeftModRightComod V W) (qi V W) =
      LinMap.id (tensorMod V.comod.Mod W.Mod) := by
  unfold halfBraidOfYDLeftModRightComod qi
  simp only [qA]
  rw [← qA (tensorMap W.coact (LinMap.id V.comod.Mod)) (tensorMap (LinMap.id W.Mod) V.act),
      qB, qE, qC]
  have h1 : tensorMap W.coact V.act =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.act)
        (tensorMap W.coact (LinMap.id (tensorMod A.Mod V.comod.Mod))) := by
    rw [qB, qC, qE]
  rw [h1]
  simp only [qA]
  have h2 : LinMap.comp (tensorMap W.coact (LinMap.id (tensorMod A.Mod V.comod.Mod)))
      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.antipode (LinMap.id V.comod.Mod)))
        (tensorAssoc W.Mod A.Mod V.comod.Mod)) =
      LinMap.comp (tensorAssoc (tensorMod W.Mod A.Mod) A.Mod V.comod.Mod)
        (LinMap.comp (tensorMap (tensorMap W.coact A.antipode) (LinMap.id V.comod.Mod))
          (LinMap.id (tensorMod (tensorMod W.Mod A.Mod) V.comod.Mod))) :=
    qO fun _ _ _ => rfl
  rw [qE] at h2
  have hs0 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.comod.Mod)
    (LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
      (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.act)
          (LinMap.comp φ (LinMap.comp (tensorMap W.coact (LinMap.id V.comod.Mod)) (tensorSwap V.comod.Mod W.Mod))))))) h2
  simp only [qA] at hs0 ⊢
  rw [hs0, ← qA (tensorMap (tensorMap W.coact A.antipode) (LinMap.id V.comod.Mod)),
      qB, qC]
  have hsp : tensorMap W.coact A.antipode =
      LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) A.antipode)
        (tensorMap W.coact (LinMap.id A.Mod)) := by
    rw [qB, qC, qE]
  rw [hsp, qA]
  have hwire1 : LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
      (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
        (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.act)
          (LinMap.comp (tensorAssoc (tensorMod W.Mod A.Mod) A.Mod V.comod.Mod)
            (tensorMap (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) A.antipode) (LinMap.id V.comod.Mod))))) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp V.act (LinMap.comp (tensorMap (LinMap.id A.Mod) V.act) (tensorAssoc A.Mod A.Mod V.comod.Mod))))
        (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
          (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id A.Mod) A.antipode)) (LinMap.id V.comod.Mod))
            (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod)))) :=
    zS fun _ _ _ _ => rfl
  have hsp2 : tensorMap (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) A.antipode)
      (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact)) (LinMap.id V.comod.Mod) =
      LinMap.comp (tensorMap (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) A.antipode) (LinMap.id V.comod.Mod))
        (tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod)) := by
    rw [qB, qC]
  rw [hsp2]
  have hs1 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.comod.Mod)
    (LinMap.comp φ (LinMap.comp (tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod))
      (tensorSwap V.comod.Mod W.Mod)))) hwire1
  simp only [qA] at hs1 ⊢
  rw [hs1, ← V.act_assoc]
  have hco : LinMap.comp (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact := W.coact_coassoc.symm
  rw [← qA (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod)),
      qB, qC, hco,
      ← qA (tensorMap (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id A.Mod) A.antipode)) (LinMap.id V.comod.Mod)),
      qB, qC, ← qA (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id A.Mod) A.antipode)),
      qB, qC]
  have hpull : LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp V.act (tensorMap A.mul (LinMap.id V.comod.Mod))))
      (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
        (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul)) W.coact) (LinMap.id V.comod.Mod))) =
      LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
        (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
          (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul))) (LinMap.id V.comod.Mod))
            (tensorMap W.coact (LinMap.id V.comod.Mod)))) := by
    have hspA1 : tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul)) W.coact) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul)) (LinMap.id V.comod.Mod))
          (tensorMap W.coact (LinMap.id V.comod.Mod)) := by
      rw [qB, qC]
    have hspA2 : tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul))) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.mul) (LinMap.id V.comod.Mod))
          (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul)) (LinMap.id V.comod.Mod)) := by
      rw [qB, qB, qC, qC]
    rw [hspA1, hspA2]
    have hww : LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp V.act (tensorMap A.mul (LinMap.id V.comod.Mod))))
        (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
          (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
            (tensorMap (tensorMap (LinMap.id W.Mod) A.mul) (LinMap.id V.comod.Mod))) :=
      qO fun _ _ _ => rfl
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) A.antipode) A.comul)) (LinMap.id V.comod.Mod))
        (tensorMap W.coact (LinMap.id V.comod.Mod)))) hww
    simp only [qA] at this ⊢
    exact this
  have hs2 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.comod.Mod)
    (LinMap.comp φ (tensorSwap V.comod.Mod W.Mod))) hpull
  simp only [qA] at hs2 ⊢
  rw [hs2, A.antipode_right]
  have hfin : LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
      (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
        (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.unit A.counit)) (LinMap.id V.comod.Mod))
          (tensorMap W.coact (LinMap.id V.comod.Mod)))) =
      tensorMap (LinMap.comp (tensorRid W.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.counit) W.coact))
                (LinMap.id V.comod.Mod) := by
    have hspU : tensorMap (tensorMap (LinMap.id W.Mod) (LinMap.comp A.unit A.counit)) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.unit) (LinMap.id V.comod.Mod))
          (tensorMap (tensorMap (LinMap.id W.Mod) A.counit) (LinMap.id V.comod.Mod)) := by
      rw [qB, qB, qC, qC]
    have hspR : tensorMap (LinMap.comp (tensorRid W.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.counit) W.coact)) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorRid W.Mod) (LinMap.id V.comod.Mod))
          (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.counit) (LinMap.id V.comod.Mod))
            (tensorMap W.coact (LinMap.id V.comod.Mod))) := by
      rw [qB, qB, qC, qC]
    rw [hspU, hspR]
    have hwireU : LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
        (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
          (tensorMap (tensorMap (LinMap.id W.Mod) A.unit) (LinMap.id V.comod.Mod))) =
        tensorMap (tensorRid W.Mod) (LinMap.id V.comod.Mod) :=
      qO fun w r v => by
        let r0 : k.Carrier := r
        let oneK : (KMod.self k).Carrier := k.one
        have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
          have hr : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
            _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
        change tmul w (V.act.toFun (tmul (A.unit.toFun r) v)) = tmul (W.Mod.smul r0 w) v
        rw [h1, qI, V.act.map_smul]
        have hv : V.act.toFun (tmul (A.unit.toFun oneK) v) = v :=
          congrArg (fun φ => φ.toFun v) V.act_unit
        rw [hv, qG, ← qI]
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.counit) (LinMap.id V.comod.Mod))
        (tensorMap W.coact (LinMap.id V.comod.Mod)))) hwireU
    simp only [qA] at this ⊢
    exact this
  have hs3 := congrArg (fun φ => LinMap.comp (tensorSwap W.Mod V.comod.Mod)
    (LinMap.comp φ (tensorSwap V.comod.Mod W.Mod))) hfin
  simp only [qA] at hs3 ⊢
  rw [hs3, W.coact_counit, qQ, qC, zn]

def ofYDLeftModRightComod {k : CRing} {A : HopfAlgebra k}
    (V : YDLeftModRightComod A.toBialgebra) : LeftDrinfeldComod A.toBialgebra where
  obj := V.comod
  halfBraid W :=
    { toLin := halfBraidOfYDLeftModRightComod V W
      invLin := qi V W
      left_inv := halfBraidOfYDLeftModRightComod_left_inv V W
      right_inv := halfBraidOfYDLeftModRightComod_right_inv V W }
  halfBraid_coact W := by
    unfold halfBraidOfYDLeftModRightComod diagRightCoact
    simp only [qA]
    -- Pull W.coact_coassoc to express both sides via ydLeftModRightComodLHS / RHS!
    have hL : LinMap.comp (tensorMap (LinMap.id (tensorMod V.comod.Mod W.Mod)) A.mul)
        (LinMap.comp (tensorInterchange V.comod.Mod A.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap V.comod.coact W.coact)
            (LinMap.comp (tensorSwap W.Mod V.comod.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
                (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
                  (tensorMap W.coact (LinMap.id V.comod.Mod))))))) =
        LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (ydLeftModRightComodLHS V.comod V.act))
              (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
                (tensorMap W.coact (LinMap.id V.comod.Mod))))) := by
      unfold ydLeftModRightComodLHS
      have h1 : LinMap.comp (tensorMap V.comod.coact W.coact)
          (LinMap.comp (tensorSwap W.Mod V.comod.Mod) (tensorMap (LinMap.id W.Mod) V.act)) =
          LinMap.comp (tensorSwap (tensorMod W.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
            (tensorMap W.coact (LinMap.comp V.comod.coact V.act)) := by
        rw [← qA, ← qv W.coact V.comod.coact, qA, qB, qE]
      have hs1 := congrArg (fun φ => LinMap.comp (tensorMap (LinMap.id (tensorMod V.comod.Mod W.Mod)) A.mul)
        (LinMap.comp (tensorInterchange V.comod.Mod A.Mod W.Mod A.Mod)
          (LinMap.comp φ (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod) (tensorMap W.coact (LinMap.id V.comod.Mod)))))) h1
      simp only [qA] at hs1 ⊢
      rw [hs1]
      have hsp : tensorMap W.coact (LinMap.comp V.comod.coact V.act) =
          LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) (LinMap.comp V.comod.coact V.act))
            (tensorMap W.coact (LinMap.id (tensorMod A.Mod V.comod.Mod))) := by
        rw [qB, qC, qE]
      rw [hsp]
      simp only [qA]
      rw [← qA (tensorMap W.coact (LinMap.id (tensorMod A.Mod V.comod.Mod))) (tensorAssoc W.Mod A.Mod V.comod.Mod),
          ← qQ A.Mod V.comod.Mod,
          ← zD W.coact (LinMap.id A.Mod) (LinMap.id V.comod.Mod),
          qA, qB, qC]
      have hwire : LinMap.comp (tensorMap (LinMap.id (tensorMod V.comod.Mod W.Mod)) A.mul)
          (LinMap.comp (tensorInterchange V.comod.Mod A.Mod W.Mod A.Mod)
            (LinMap.comp (tensorSwap (tensorMod W.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) (LinMap.comp V.comod.coact V.act))
                (tensorAssoc (tensorMod W.Mod A.Mod) A.Mod V.comod.Mod)))) =
          LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod)
                (LinMap.comp (tensorMap (LinMap.id V.comod.Mod) A.mul)
                  (LinMap.comp (tensorAssoc V.comod.Mod A.Mod A.Mod)
                    (LinMap.comp (tensorSwap A.Mod (tensorMod V.comod.Mod A.Mod))
                      (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.comod.coact V.act))
                        (tensorAssoc A.Mod A.Mod V.comod.Mod))))))
                (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
                  (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod))))) := by
        apply zS
        intro w a₁ a₂ v
        -- Both sides apply (V.comod.coact ∘ V.act) to (a₂ ⊗ v) and wire w, a₁ around it!
        let gL : LinMap (tensorMod V.comod.Mod A.Mod) (tensorMod (tensorMod V.comod.Mod W.Mod) A.Mod) :=
          LinMap.comp (tensorMap (LinMap.id (tensorMod V.comod.Mod W.Mod)) A.mul)
            (LinMap.comp (tensorInterchange V.comod.Mod A.Mod W.Mod A.Mod)
              (qN (LinMap.id (tensorMod (tensorMod V.comod.Mod A.Mod) (tensorMod W.Mod A.Mod))) (tmul w a₁)))
        let gR : LinMap (tensorMod V.comod.Mod A.Mod) (tensorMod (tensorMod V.comod.Mod W.Mod) A.Mod) :=
          LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id V.comod.Mod) A.mul)
                (LinMap.comp (tensorAssoc V.comod.Mod A.Mod A.Mod) (tensorSwap A.Mod (tensorMod V.comod.Mod A.Mod)))))
                (qH (tensorMap (LinMap.id W.Mod) (qH (LinMap.id (tensorMod A.Mod (tensorMod V.comod.Mod A.Mod))) a₁)) w)))
        have hg : gL = gR := qJ fun _ _ => rfl
        exact congrArg (fun φ => φ.toFun (V.comod.coact.toFun (V.act.toFun (tmul a₂ v)))) hg
      have hs2 := congrArg (fun φ => LinMap.comp φ
        (tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod))) hwire
      simp only [qA] at hs2 ⊢
      rw [hs2, qB, qC, ← W.coact_coassoc]
      have hspA : tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact) (LinMap.id V.comod.Mod) =
          LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.comul) (LinMap.id V.comod.Mod))
            (tensorMap W.coact (LinMap.id V.comod.Mod)) := by
        rw [qB, qC]
      rw [hspA]
      have hpush : LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
          (tensorMap (tensorMap (LinMap.id W.Mod) A.comul) (LinMap.id V.comod.Mod)) =
          LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.comod.Mod)))
            (tensorAssoc W.Mod A.Mod V.comod.Mod) :=
        qO fun _ _ _ => rfl
      have hs3 := congrArg (fun φ => LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod)
            (LinMap.comp (tensorMap (LinMap.id V.comod.Mod) A.mul)
              (LinMap.comp (tensorAssoc V.comod.Mod A.Mod A.Mod)
                (LinMap.comp (tensorSwap A.Mod (tensorMod V.comod.Mod A.Mod))
                  (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.comod.coact V.act))
                    (tensorAssoc A.Mod A.Mod V.comod.Mod))))))
            (LinMap.comp φ (tensorMap W.coact (LinMap.id V.comod.Mod)))))) hpush
      simp only [qA] at hs3 ⊢
      rw [hs3, ← qA (tensorMap (LinMap.id W.Mod) _), qB, qC]
      simp only [qA]
    have hR : LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (ydLeftModRightComodRHS V.comod V.act))
            (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod)
              (tensorMap W.coact (LinMap.id V.comod.Mod))))) =
        LinMap.comp (tensorMap (LinMap.comp (tensorSwap W.Mod V.comod.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
            (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod) (tensorMap W.coact (LinMap.id V.comod.Mod))))) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.comod.Mod)) A.mul)
            (LinMap.comp (tensorInterchange W.Mod A.Mod V.comod.Mod A.Mod)
              (tensorMap W.coact V.comod.coact))) := by
      unfold ydLeftModRightComodRHS
      have hsp : tensorMap (LinMap.id W.Mod)
          (LinMap.comp (tensorMap V.act A.mul)
            (LinMap.comp (tensorInterchange A.Mod A.Mod V.comod.Mod A.Mod)
              (tensorMap A.comul V.comod.coact))) =
          LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.act A.mul) (tensorInterchange A.Mod A.Mod V.comod.Mod A.Mod)))
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) V.comod.coact))
              (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.comod.Mod)))) := by
        rw [qB, qB, qB, qC, qC, qC, qE, qA]
      rw [hsp]
      simp only [qA]
      have hpullC : LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.comod.Mod)))
          (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod) (tensorMap W.coact (LinMap.id V.comod.Mod))) =
          LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
            (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod))
              (tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod))) := by
        rw [qB, qC, ← W.coact_coassoc]
        have h1 : tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact) (LinMap.id V.comod.Mod) =
            LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) A.comul) (LinMap.id V.comod.Mod))
              (tensorMap W.coact (LinMap.id V.comod.Mod)) := by
          rw [qB, qC]
        rw [h1]
        have hww : LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap A.comul (LinMap.id V.comod.Mod)))
            (tensorAssoc W.Mod A.Mod V.comod.Mod) =
            LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
              (tensorMap (tensorMap (LinMap.id W.Mod) A.comul) (LinMap.id V.comod.Mod)) :=
          qO fun _ _ _ => rfl
        have := congrArg (fun φ => LinMap.comp φ (tensorMap W.coact (LinMap.id V.comod.Mod))) hww
        simp only [qA] at this ⊢
        exact this
      rw [hpullC]
      have hcommV : LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) V.comod.coact))
          (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
            (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod))
              (tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod)))) =
          LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
            (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
              (LinMap.comp (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
                (tensorMap W.coact V.comod.coact))) := by
        have hspV : tensorMap W.coact V.comod.coact =
            LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.comod.coact)
              (tensorMap W.coact (LinMap.id V.comod.Mod)) := by
          rw [qB, qC, qE]
        have hspW : tensorMap (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact) (LinMap.id V.comod.Mod) =
            LinMap.comp (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id V.comod.Mod))
              (tensorMap W.coact (LinMap.id V.comod.Mod)) := by
          rw [qB, qC]
        rw [hspV, hspW]
        have hww : LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) V.comod.coact))
            (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
              (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod))
                (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id V.comod.Mod)))) =
            LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
              (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
                (LinMap.comp (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
                  (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.comod.coact))) := by
          have hcm : LinMap.comp (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
              (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) V.comod.coact) =
              LinMap.comp (tensorMap (LinMap.id (tensorMod (tensorMod W.Mod A.Mod) A.Mod)) V.comod.coact)
                (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id V.comod.Mod)) := by
            rw [qB, qB, qE, qC, qC, qE]
          rw [hcm]
          have hcm2 : LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id (tensorMod A.Mod A.Mod)) V.comod.coact))
              (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) V.comod.Mod)
                (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id V.comod.Mod))) =
              LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
                  (tensorMap (LinMap.id (tensorMod (tensorMod W.Mod A.Mod) A.Mod)) V.comod.coact)) :=
            zS fun _ _ _ _ => rfl
          have := congrArg (fun φ => LinMap.comp φ (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id V.comod.Mod))) hcm2
          simp only [qA] at this ⊢
          exact this
        have := congrArg (fun φ => LinMap.comp φ (tensorMap W.coact (LinMap.id V.comod.Mod))) hww
        simp only [qA] at this ⊢
        exact this
      rw [hcommV]
      -- Now both sides end with `tensorMap W.coact V.comod.coact`, compare the prefixes on pure tensors!
      have hprefix : LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.act A.mul) (tensorInterchange A.Mod A.Mod V.comod.Mod A.Mod)))
              (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
                  (tensorMap (tensorMap W.coact (LinMap.id A.Mod)) (LinMap.id (tensorMod V.comod.Mod A.Mod))))))) =
          LinMap.comp (tensorMap (LinMap.comp (tensorSwap W.Mod V.comod.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) V.act)
              (LinMap.comp (tensorAssoc W.Mod A.Mod V.comod.Mod) (tensorMap W.coact (LinMap.id V.comod.Mod))))) (LinMap.id A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.comod.Mod)) A.mul)
              (tensorInterchange W.Mod A.Mod V.comod.Mod A.Mod)) := by
        apply qZ
        intro w a₁ v a₂
        -- Both sides apply W.coact to w, then apply identical linear map on (W ⊗ A)
        let fL : LinMap (tensorMod W.Mod A.Mod) (tensorMod (tensorMod V.comod.Mod W.Mod) A.Mod) :=
          LinMap.comp (tensorMap (tensorSwap W.Mod V.comod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod V.comod.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.act A.mul) (tensorInterchange A.Mod A.Mod V.comod.Mod A.Mod)))
                (LinMap.comp (tensorAssoc W.Mod (tensorMod A.Mod A.Mod) (tensorMod V.comod.Mod A.Mod))
                  (LinMap.comp (tensorMap (tensorAssoc W.Mod A.Mod A.Mod) (LinMap.id (tensorMod V.comod.Mod A.Mod)))
                    (qN (qN (LinMap.id (tensorMod (tensorMod (tensorMod W.Mod A.Mod) A.Mod) (tensorMod V.comod.Mod A.Mod))) (tmul v a₂)) a₁)))))
        let fR : LinMap (tensorMod W.Mod A.Mod) (tensorMod (tensorMod V.comod.Mod W.Mod) A.Mod) :=
          LinMap.comp (tensorMap (LinMap.comp (tensorSwap W.Mod V.comod.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) V.act) (tensorAssoc W.Mod A.Mod V.comod.Mod))) (LinMap.id A.Mod))
            (qN (qN (LinMap.id (tensorMod (tensorMod (tensorMod W.Mod A.Mod) V.comod.Mod) A.Mod)) (A.mul.toFun (tmul a₁ a₂))) v)
        have hf : fL = fR := qJ fun _ _ => rfl
        exact congrArg (fun φ => φ.toFun (W.coact.toFun w)) hf
      have hs := congrArg (fun φ => LinMap.comp φ (tensorMap W.coact V.comod.coact)) hprefix
      simp only [qA] at hs ⊢
      exact hs
    rw [hL, V.yd_compat, hR]
  halfBraid_nat {W₁ W₂} f := by
    unfold halfBraidOfYDLeftModRightComod
    simp only [qA]
    rw [qB, qC, f.map_coact]
    have hsp : tensorMap (LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) W₁.coact) (LinMap.id V.comod.Mod) =
        LinMap.comp (tensorMap (tensorMap f.toLin (LinMap.id A.Mod)) (LinMap.id V.comod.Mod))
          (tensorMap W₁.coact (LinMap.id V.comod.Mod)) := by
      rw [qB, qC]
    rw [hsp]
    rw [← qA (tensorAssoc W₂.Mod A.Mod V.comod.Mod),
        zD f.toLin (LinMap.id A.Mod) (LinMap.id V.comod.Mod),
        qA, ← qA (tensorMap (LinMap.id W₂.Mod) V.act),
        qB, qC]
    have hsp2 : tensorMap f.toLin (LinMap.comp V.act (tensorMap (LinMap.id A.Mod) (LinMap.id V.comod.Mod))) =
        LinMap.comp (tensorMap f.toLin (LinMap.id V.comod.Mod)) (tensorMap (LinMap.id W₁.Mod) V.act) := by
      rw [qQ, qE, qB, qE, qC]
    rw [hsp2]
    simp only [qA]
    rw [← qA (tensorSwap W₂.Mod V.comod.Mod), qv]
    simp only [qA]
  halfBraid_unit := by
    unfold halfBraidOfYDLeftModRightComod
    dsimp only [RightComod.unit, trivRightCoact]
    apply qJ
    intro r v
    let r0 : k.Carrier := r
    change tmul (V.act.toFun (tmul (A.unit.toFun k.one) v)) r = tmul v r
    have hv : V.act.toFun (tmul (A.unit.toFun k.one) v) = v :=
      congrArg (fun φ => φ.toFun v) V.act_unit
    rw [hv]
  halfBraid_hex W₁ W₂ coactCoassoc coactCounit := by
    unfold halfBraidOfYDLeftModRightComod diagRightCoact
    apply qO
    intro w₁ w₂ v
    -- Both sides apply W₁.coact to w₁ and W₂.coact to w₂, then apply linear maps agreeing by V.act_assoc!
    let fL : LinMap (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))
        (tensorMod (tensorMod V.comod.Mod W₁.Mod) W₂.Mod) :=
      LinMap.comp (tensorAssocInv V.comod.Mod W₁.Mod W₂.Mod)
        (LinMap.comp (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.comod.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.act)
            (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod V.comod.Mod)
              (LinMap.comp (qN (LinMap.id (tensorMod (tensorMod (tensorMod W₁.Mod W₂.Mod) A.Mod) V.comod.Mod)) v)
                (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
                  (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod))))))
    let fR : LinMap (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))
        (tensorMod (tensorMod V.comod.Mod W₁.Mod) W₂.Mod) :=
      LinMap.comp (tensorMap (LinMap.comp (tensorSwap W₁.Mod V.comod.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.act) (tensorAssoc W₁.Mod A.Mod V.comod.Mod))) (LinMap.id W₂.Mod))
        (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod A.Mod) V.comod.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod A.Mod))
            (LinMap.comp (tensorSwap W₂.Mod V.comod.Mod)
              (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.act)
                (LinMap.comp (tensorAssoc W₂.Mod A.Mod V.comod.Mod)
                  (qN (LinMap.id (tensorMod (tensorMod W₂.Mod A.Mod) V.comod.Mod)) v)))))
            (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod)))))
    have hf : fL = fR := qZ fun w₁' a₁ w₂' a₂ => by
      have ha : V.act.toFun (tmul (A.mul.toFun (tmul a₁ a₂)) v) =
          V.act.toFun (tmul a₁ (V.act.toFun (tmul a₂ v))) :=
        congrArg (fun φ => φ.toFun (tmul (tmul a₁ a₂) v)) V.act_assoc
      change tmul (tmul (V.act.toFun (tmul (A.mul.toFun (tmul a₁ a₂)) v)) w₁') w₂' =
        tmul (tmul (V.act.toFun (tmul a₁ (V.act.toFun (tmul a₂ v)))) w₁') w₂'
      rw [ha]
    have hLHS : (LinMap.comp (tensorAssocInv V.comod.Mod W₁.Mod W₂.Mod)
        (LinMap.comp (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.comod.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.act)
            (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) A.Mod V.comod.Mod)
              (tensorMap (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
                (LinMap.comp (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod) (tensorMap W₁.coact W₂.coact)))
                (LinMap.id V.comod.Mod)))))).toFun (tmul (tmul w₁ w₂) v) =
        fL.toFun (tmul (W₁.coact.toFun w₁) (W₂.coact.toFun w₂)) := rfl
    have hRHS : (LinMap.comp (tensorMap (LinMap.comp (tensorSwap W₁.Mod V.comod.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.act)
            (LinMap.comp (tensorAssoc W₁.Mod A.Mod V.comod.Mod) (tensorMap W₁.coact (LinMap.id V.comod.Mod))))) (LinMap.id W₂.Mod))
        (LinMap.comp (tensorAssocInv W₁.Mod V.comod.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₁.Mod)
            (LinMap.comp (tensorSwap W₂.Mod V.comod.Mod)
              (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.act)
                (LinMap.comp (tensorAssoc W₂.Mod A.Mod V.comod.Mod) (tensorMap W₂.coact (LinMap.id V.comod.Mod))))))
            (tensorAssoc W₁.Mod W₂.Mod V.comod.Mod)))).toFun (tmul (tmul w₁ w₂) v) =
        fR.toFun (tmul (W₁.coact.toFun w₁) (W₂.coact.toFun w₂)) := by
      have hlin : LinMap.comp (tensorMap (LinMap.comp (tensorSwap W₁.Mod V.comod.Mod)
            (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.act)
              (LinMap.comp (tensorAssoc W₁.Mod A.Mod V.comod.Mod) (tensorMap W₁.coact (LinMap.id V.comod.Mod))))) (LinMap.id W₂.Mod))
          (LinMap.comp (tensorAssocInv W₁.Mod V.comod.Mod W₂.Mod)
            (qH (LinMap.id (tensorMod W₁.Mod (tensorMod V.comod.Mod W₂.Mod))) w₁)) =
          LinMap.comp (tensorMap (LinMap.comp (tensorSwap W₁.Mod V.comod.Mod)
            (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.act) (tensorAssoc W₁.Mod A.Mod V.comod.Mod))) (LinMap.id W₂.Mod))
            (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod A.Mod) V.comod.Mod W₂.Mod)
              (qH (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod V.comod.Mod W₂.Mod))) (W₁.coact.toFun w₁))) :=
        qJ fun _ _ => rfl
      exact congrArg (fun φ => φ.toFun ((LinMap.comp (tensorSwap W₂.Mod V.comod.Mod)
        (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.act)
          (LinMap.comp (tensorAssoc W₂.Mod A.Mod V.comod.Mod) (tensorMap W₂.coact (LinMap.id V.comod.Mod))))).toFun (tmul w₂ v))) hlin
    exact hLHS.trans ((congrArg (fun φ => φ.toFun (tmul (W₁.coact.toFun w₁) (W₂.coact.toFun w₂))) hf).trans hRHS.symm)

lemma part2_ZComodLeft_equiv (k : CRing) (A : HopfAlgebra k) :
    ∃ (toYD : LeftDrinfeldComod A.toBialgebra → YDLeftModRightComod A.toBialgebra)
      (ofYD : YDLeftModRightComod A.toBialgebra → LeftDrinfeldComod A.toBialgebra),
      (∀ Z, ∃ h : (toYD Z).comod = Z.obj,
        h ▸ (toYD Z).act = extractLeftAct Z) ∧
      (∀ V, ∃ h : (ofYD V).obj = V.comod,
        ∀ W, h ▸ ((ofYD V).halfBraid W).toLin = halfBraidOfYDLeftModRightComod V W) ∧
      (∀ Z, ofYD (toYD Z) = Z) ∧
      (∀ V, toYD (ofYD V) = V) ∧
      (∀ Z₁ Z₂ (f : RightComodHom Z₁.obj Z₂.obj),
        IsZComodLeftHom Z₁ Z₂ f ↔
          LinMap.comp f.toLin (extractLeftAct Z₁) =
            LinMap.comp (extractLeftAct Z₂) (tensorMap (LinMap.id A.Mod) f.toLin)) := by
  refine ⟨toYDLeftModRightComod, ofYDLeftModRightComod, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z; exact ⟨rfl, rfl⟩
  · intro V; exact ⟨rfl, fun _ => rfl⟩
  · intro Z
    exact leftDrinfeldComod_ext rfl fun W => (qz Z W).symm
  · intro V
    refine ydLeftModRightComod_ext rfl ?_
    change LinMap.comp (tensorRid V.comod.Mod)
        (LinMap.comp (tensorMap (LinMap.id V.comod.Mod) A.counit)
          (halfBraidOfYDLeftModRightComod V (RightComod.regular A.toBialgebra))) = V.act
    unfold halfBraidOfYDLeftModRightComod
    dsimp only [RightComod.regular]
    have hwire : LinMap.comp (tensorRid V.comod.Mod)
        (LinMap.comp (tensorMap (LinMap.id V.comod.Mod) A.counit)
          (LinMap.comp (tensorSwap A.Mod V.comod.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) V.act) (tensorAssoc A.Mod A.Mod V.comod.Mod)))) =
        LinMap.comp V.act (tensorMap (LinMap.comp (tensorLid A.Mod) (tensorMap A.counit (LinMap.id A.Mod))) (LinMap.id V.comod.Mod)) :=
      qO fun a₁ a₂ v => by
        let e1 : k.Carrier := A.counit.toFun a₁
        change V.comod.Mod.smul e1 (V.act.toFun (tmul a₂ v)) = V.act.toFun (tmul (A.Mod.smul e1 a₂) v)
        rw [qI, V.act.map_smul]
    have hs := congrArg (fun φ => LinMap.comp φ (tensorMap A.comul (LinMap.id V.comod.Mod))) hwire
    simp only [qA] at hs ⊢
    rw [hs, qB, qC, qA, A.counit_left, qQ, qE]
  · intro Z₁ Z₂ f
    constructor
    · intro h
      have hreg : LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) (Z₁.halfBraid (RightComod.regular A.toBialgebra)).toLin =
          LinMap.comp (Z₂.halfBraid (RightComod.regular A.toBialgebra)).toLin (tensorMap (LinMap.id A.Mod) f.toLin) :=
        h (RightComod.regular A.toBialgebra)
      have hpost := congrArg (LinMap.comp (LinMap.comp (tensorRid Z₂.obj.Mod) (tensorMap (LinMap.id Z₂.obj.Mod) A.counit))) hreg
      have hL : LinMap.comp (LinMap.comp (tensorRid Z₂.obj.Mod) (tensorMap (LinMap.id Z₂.obj.Mod) A.counit))
          (tensorMap f.toLin (LinMap.id A.Mod)) =
          LinMap.comp f.toLin (LinMap.comp (tensorRid Z₁.obj.Mod) (tensorMap (LinMap.id Z₁.obj.Mod) A.counit)) :=
        qJ fun v a => (f.toLin.map_smul (A.counit.toFun a) v).symm
      dsimp only [RightComod.regular] at hpost
      rw [← qA, hL] at hpost
      exact hpost
    · intro hact W
      rw [qz Z₁ W, qz Z₂ W]
      simp only [qA]
      have h1 : LinMap.comp (tensorMap W.coact (LinMap.id Z₂.obj.Mod)) (tensorMap (LinMap.id W.Mod) f.toLin) =
          LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) f.toLin) (tensorMap W.coact (LinMap.id Z₁.obj.Mod)) := by
        rw [qB, qB, qC, qE, qC, qE]
      rw [h1, ← qA (tensorAssoc W.Mod A.Mod Z₂.obj.Mod),
          ← qQ W.Mod A.Mod, zD (LinMap.id W.Mod) (LinMap.id A.Mod) f.toLin,
          qA, ← qA (tensorMap (LinMap.id W.Mod) (extractLeftAct Z₂)),
          qB, qC, ← hact]
      have hsp : tensorMap (LinMap.id W.Mod) (LinMap.comp f.toLin (extractLeftAct Z₁)) =
          LinMap.comp (tensorMap (LinMap.id W.Mod) f.toLin) (tensorMap (LinMap.id W.Mod) (extractLeftAct Z₁)) := by
        rw [qB, qC]
      rw [hsp]
      simp only [qA]
      rw [← qA (tensorSwap W.Mod Z₂.obj.Mod), qv]
      simp only [qA]

-- ============================================================================
-- Section 5A: Shared Right-Right Half-Braiding & Part (3a) Z_l(M_A) ≅ YD^A_A
-- ============================================================================

lemma tensor_ext4_rll {k : CRing} {A B C D Q : KMod k}
    {f g : LinMap (tensorMod A (tensorMod (tensorMod B C) D)) Q}
    (h : ∀ a b c d, f.toFun (tmul a (tmul (tmul b c) d)) = g.toFun (tmul a (tmul (tmul b c) d))) :
    f = g :=
  qJ fun a x =>
    congrArg (fun φ => φ.toFun x)
      (qO (f := qH f a) (g := qH g a) fun b c d => h a b c d)

def rrHalfBraid {k : CRing} {A : Bialgebra k} (W : RightMod A) (U : RightComod A) :
    LinMap (tensorMod W.Mod U.Mod) (tensorMod U.Mod W.Mod) :=
  LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
    (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
      (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
          (tensorMap (LinMap.id W.Mod) U.coact))))

def za {k : CRing} {A : HopfAlgebra k} (B : BijectiveAntipode A)
    (W : RightMod A.toBialgebra) (U : RightComod A.toBialgebra) :
    LinMap (tensorMod U.Mod W.Mod) (tensorMod W.Mod U.Mod) :=
  LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
    (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap B.antipodeInv (LinMap.id U.Mod)))
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
          (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
            (tensorMap U.coact (LinMap.id W.Mod))))))

lemma rrHalfBraid_left_inv {k : CRing} {A : HopfAlgebra k} (B : BijectiveAntipode A)
    (W : RightMod A.toBialgebra) (U : RightComod A.toBialgebra) :
    LinMap.comp (za B W U) (rrHalfBraid W U) =
      LinMap.id (tensorMod W.Mod U.Mod) := by
  unfold za rrHalfBraid
  simp only [qA]
  rw [← qA (tensorMap U.coact (LinMap.id W.Mod)) (tensorMap (LinMap.id U.Mod) W.act),
      qB, qE, qC]
  have h1 : tensorMap U.coact W.act =
      LinMap.comp (tensorMap (LinMap.id (tensorMod U.Mod A.Mod)) W.act)
        (tensorMap U.coact (LinMap.id (tensorMod W.Mod A.Mod))) := by
    rw [qB, qC, qE]
  rw [h1]
  simp only [qA]
  have h2 : LinMap.comp (tensorMap U.coact (LinMap.id (tensorMod W.Mod A.Mod)))
      (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
          (tensorAssocInv W.Mod U.Mod A.Mod))) =
      LinMap.comp (tensorAssoc (tensorMod U.Mod A.Mod) W.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorSwap W.Mod (tensorMod U.Mod A.Mod)) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv W.Mod (tensorMod U.Mod A.Mod) A.Mod)
            (tensorMap (LinMap.id W.Mod) (tensorMap U.coact (LinMap.id A.Mod))))) :=
    qT fun _ _ _ => rfl
  have hs0 := congrArg (fun φ => LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
    (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap B.antipodeInv (LinMap.id U.Mod)))
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
          (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod U.Mod A.Mod)) W.act)
              (LinMap.comp φ (tensorMap (LinMap.id W.Mod) U.coact)))))))) h2
  simp only [qA] at hs0 ⊢
  rw [hs0, qB, qC]
  have hwire : LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap B.antipodeInv (LinMap.id U.Mod)))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
            (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
              (LinMap.comp (tensorMap (LinMap.id (tensorMod U.Mod A.Mod)) W.act)
                (LinMap.comp (tensorAssoc (tensorMod U.Mod A.Mod) W.Mod A.Mod)
                  (LinMap.comp (tensorMap (tensorSwap W.Mod (tensorMod U.Mod A.Mod)) (LinMap.id A.Mod))
                    (tensorAssocInv W.Mod (tensorMod U.Mod A.Mod) A.Mod)))))))) =
      LinMap.comp (tensorMap (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))) (LinMap.id U.Mod))
        (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id U.Mod))
            (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) U.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod (tensorMod A.Mod A.Mod)))
                (LinMap.comp (tensorMap (LinMap.id W.Mod)
                  (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv) (tensorSwap A.Mod A.Mod))))
                  (tensorMap (LinMap.id W.Mod) (tensorAssoc U.Mod A.Mod A.Mod)))))) :=
    tensor_ext4_rll fun _ _ _ _ => rfl
  have hs1 := congrArg (fun φ => LinMap.comp φ
    (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap U.coact (LinMap.id A.Mod)) U.coact))) hwire
  simp only [qA] at hs1 ⊢
  rw [hs1, qB, qC, ← U.coact_coassoc, W.act_assoc]
  have hpull : LinMap.comp (tensorMap (LinMap.comp W.act (LinMap.comp (tensorMap (LinMap.id W.Mod) A.mul) (tensorAssoc W.Mod A.Mod A.Mod))) (LinMap.id U.Mod))
      (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id U.Mod))
        (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) U.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod (tensorMod A.Mod A.Mod)))
            (LinMap.comp (tensorMap (LinMap.id W.Mod)
              (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv) (tensorSwap A.Mod A.Mod))))
              (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id U.Mod) A.comul) U.coact)))))) =
      LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.id W.Mod)
              (tensorMap (LinMap.id U.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
                (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)))))
              (tensorMap (LinMap.id W.Mod) U.coact)))) := by
    have hsp1 : tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id U.Mod) A.comul) U.coact) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.comul))
          (tensorMap (LinMap.id W.Mod) U.coact) := by
      rw [qB, qC]
    rw [hsp1]
    have hsp2 : LinMap.comp (tensorMap (LinMap.id W.Mod)
        (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv) (tensorSwap A.Mod A.Mod))))
        (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.comul)) =
        tensorMap (LinMap.id W.Mod)
          (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
            (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))) := by
      rw [qB, qC, qB, qC, qA]
    have hsp3 : tensorMap (LinMap.id W.Mod)
        (tensorMap (LinMap.id U.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
          (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)))) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.mul))
          (tensorMap (LinMap.id W.Mod)
            (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
              (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)))) := by
      rw [qB, qC, qB, qC]
    rw [← qA (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv) (tensorSwap A.Mod A.Mod)))),
        hsp2, hsp3]
    have hww : LinMap.comp (tensorMap (LinMap.comp W.act (LinMap.comp (tensorMap (LinMap.id W.Mod) A.mul) (tensorAssoc W.Mod A.Mod A.Mod))) (LinMap.id U.Mod))
        (LinMap.comp (tensorMap (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.id U.Mod))
          (LinMap.comp (tensorAssocInv W.Mod (tensorMod A.Mod A.Mod) U.Mod)
            (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod (tensorMod A.Mod A.Mod))))) =
        LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
          (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
              (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.mul)))) :=
      tensor_ext4_rr fun _ _ _ _ => rfl
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (LinMap.id W.Mod)
        (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap (LinMap.id A.Mod) B.antipodeInv)
          (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))))
        (tensorMap (LinMap.id W.Mod) U.coact))) hww
    simp only [qA] at this ⊢
    exact this
  rw [hpull, antipode_inv_right A B]
  have hfin : LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
      (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) (LinMap.comp A.unit A.counit)))
            (tensorMap (LinMap.id W.Mod) U.coact)))) =
      tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorRid U.Mod) (LinMap.comp (tensorMap (LinMap.id U.Mod) A.counit) U.coact)) := by
    have hspU : tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) (LinMap.comp A.unit A.counit)) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.unit))
          (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.counit)) := by
      rw [qB, qC, qB, qC]
    have hspR : tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorRid U.Mod) (LinMap.comp (tensorMap (LinMap.id U.Mod) A.counit) U.coact)) =
        LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorRid U.Mod))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.counit))
            (tensorMap (LinMap.id W.Mod) U.coact)) := by
      rw [qB, qC, qB, qC]
    rw [hspU, hspR]
    have hwireU : LinMap.comp (tensorMap W.act (LinMap.id U.Mod))
        (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
            (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.unit)))) =
        tensorMap (LinMap.id W.Mod) (tensorRid U.Mod) :=
      qT fun w u r => by
        let r0 : k.Carrier := r
        let oneK : (KMod.self k).Carrier := k.one
        have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
          have hr : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
            _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
        change tmul (W.act.toFun (tmul w (A.unit.toFun r))) u = tmul w (U.Mod.smul r0 u)
        rw [h1, qG, W.act.map_smul]
        have hw : W.act.toFun (tmul w (A.unit.toFun oneK)) = w :=
          congrArg (fun φ => φ.toFun w) W.act_unit
        rw [hw, qI, ← qG]
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id U.Mod) A.counit))
        (tensorMap (LinMap.id W.Mod) U.coact))) hwireU
    simp only [qA] at this ⊢
    exact this
  rw [hfin, U.coact_counit, qQ]

lemma rrHalfBraid_right_inv {k : CRing} {A : HopfAlgebra k} (B : BijectiveAntipode A)
    (W : RightMod A.toBialgebra) (U : RightComod A.toBialgebra) :
    LinMap.comp (rrHalfBraid W U) (za B W U) =
      LinMap.id (tensorMod U.Mod W.Mod) := by
  unfold rrHalfBraid za
  simp only [qA]
  rw [← qA (tensorMap (LinMap.id W.Mod) U.coact) (tensorMap W.act (LinMap.id U.Mod)),
      qB, qC, qE]
  have h1 : tensorMap W.act U.coact =
      LinMap.comp (tensorMap W.act (LinMap.id (tensorMod U.Mod A.Mod)))
        (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) U.coact) := by
    rw [qB, qE, qC]
  rw [h1]
  simp only [qA]
  have h2 : LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) U.coact)
      (LinMap.comp (tensorAssocInv W.Mod A.Mod U.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap B.antipodeInv (LinMap.id U.Mod)))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap U.Mod A.Mod))
            (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)))) =
      LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod U.Mod A.Mod))
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap B.antipodeInv (LinMap.id (tensorMod U.Mod A.Mod))))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap (tensorMod U.Mod A.Mod) A.Mod))
            (LinMap.comp (tensorSwap (tensorMod (tensorMod U.Mod A.Mod) A.Mod) W.Mod)
              (tensorMap (tensorMap U.coact (LinMap.id A.Mod)) (LinMap.id W.Mod))))) :=
    qO fun _ _ _ => rfl
  have hs0 := congrArg (fun φ => LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
    (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
      (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
          (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod U.Mod A.Mod)))
            (LinMap.comp φ (tensorMap U.coact (LinMap.id W.Mod)))))))) h2
  simp only [qA] at hs0 ⊢
  rw [hs0, qB, qC]
  have hwire : LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
      (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
            (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod U.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv W.Mod A.Mod (tensorMod U.Mod A.Mod))
                (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap B.antipodeInv (LinMap.id (tensorMod U.Mod A.Mod))))
                  (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorSwap (tensorMod U.Mod A.Mod) A.Mod))
                    (tensorSwap (tensorMod (tensorMod U.Mod A.Mod) A.Mod) W.Mod)))))))) =
      LinMap.comp (tensorMap (LinMap.id U.Mod) (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))))
        (LinMap.comp (tensorMap (LinMap.id U.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
          (LinMap.comp (tensorAssoc U.Mod W.Mod (tensorMod A.Mod A.Mod))
            (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv W.Mod U.Mod (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorSwap (tensorMod U.Mod (tensorMod A.Mod A.Mod)) W.Mod)
                  (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod)) (tensorSwap A.Mod A.Mod))) (LinMap.id W.Mod))
                    (tensorMap (tensorAssoc U.Mod A.Mod A.Mod) (LinMap.id W.Mod)))))))) :=
    zS fun _ _ _ _ => rfl
  have hs1 := congrArg (fun φ => LinMap.comp φ
    (tensorMap (LinMap.comp (tensorMap U.coact (LinMap.id A.Mod)) U.coact) (LinMap.id W.Mod))) hwire
  simp only [qA] at hs1 ⊢
  rw [hs1, qB, qC, ← U.coact_coassoc, W.act_assoc]
  have hpull : LinMap.comp (tensorMap (LinMap.id U.Mod) (LinMap.comp W.act (LinMap.comp (tensorMap (LinMap.id W.Mod) A.mul) (tensorAssoc W.Mod A.Mod A.Mod))))
      (LinMap.comp (tensorMap (LinMap.id U.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
        (LinMap.comp (tensorAssoc U.Mod W.Mod (tensorMod A.Mod A.Mod))
          (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
            (LinMap.comp (tensorAssocInv W.Mod U.Mod (tensorMod A.Mod A.Mod))
              (LinMap.comp (tensorSwap (tensorMod U.Mod (tensorMod A.Mod A.Mod)) W.Mod)
                (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod)) (tensorSwap A.Mod A.Mod))) (LinMap.id W.Mod))
                  (tensorMap (LinMap.comp (tensorMap (LinMap.id U.Mod) A.comul) U.coact) (LinMap.id W.Mod)))))))) =
      LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
        (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
              (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
                (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
                  (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)))) (LinMap.id W.Mod))
                  (tensorMap U.coact (LinMap.id W.Mod))))))) := by
    have hsp1 : tensorMap (LinMap.comp (tensorMap (LinMap.id U.Mod) A.comul) U.coact) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) A.comul) (LinMap.id W.Mod))
          (tensorMap U.coact (LinMap.id W.Mod)) := by
      rw [qB, qC]
    rw [hsp1]
    have hsp2 : LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod)) (tensorSwap A.Mod A.Mod))) (LinMap.id W.Mod))
        (tensorMap (tensorMap (LinMap.id U.Mod) A.comul) (LinMap.id W.Mod)) =
        tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
          (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))) (LinMap.id W.Mod) := by
      rw [qB, qC, qB, qC, qA]
    have hsp3 : tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp A.mul (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
        (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul)))) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) A.mul) (LinMap.id W.Mod))
          (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
            (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))) (LinMap.id W.Mod)) := by
      rw [qB, qC, qB, qC]
    rw [← qA (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod)) (tensorSwap A.Mod A.Mod))) (LinMap.id W.Mod)),
        hsp2, hsp3]
    have hww : LinMap.comp (tensorMap (LinMap.id U.Mod) (LinMap.comp W.act (LinMap.comp (tensorMap (LinMap.id W.Mod) A.mul) (tensorAssoc W.Mod A.Mod A.Mod))))
        (LinMap.comp (tensorMap (LinMap.id U.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
          (LinMap.comp (tensorAssoc U.Mod W.Mod (tensorMod A.Mod A.Mod))
            (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv W.Mod U.Mod (tensorMod A.Mod A.Mod))
                (tensorSwap (tensorMod U.Mod (tensorMod A.Mod A.Mod)) W.Mod))))) =
        LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
          (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
                (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
                  (tensorMap (tensorMap (LinMap.id U.Mod) A.mul) (LinMap.id W.Mod)))))) :=
      tensor_ext4_rl fun _ _ _ _ => rfl
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp (tensorMap B.antipodeInv (LinMap.id A.Mod))
        (LinMap.comp (tensorSwap A.Mod A.Mod) A.comul))) (LinMap.id W.Mod))
        (tensorMap U.coact (LinMap.id W.Mod)))) hww
    simp only [qA] at this ⊢
    exact this
  rw [hpull, antipode_inv_left A B]
  have hfin : LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
      (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
            (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
              (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp A.unit A.counit)) (LinMap.id W.Mod))
                (tensorMap U.coact (LinMap.id W.Mod))))))) =
      tensorMap (LinMap.comp (tensorRid U.Mod) (LinMap.comp (tensorMap (LinMap.id U.Mod) A.counit) U.coact)) (LinMap.id W.Mod) := by
    have hspU : tensorMap (tensorMap (LinMap.id U.Mod) (LinMap.comp A.unit A.counit)) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) A.unit) (LinMap.id W.Mod))
          (tensorMap (tensorMap (LinMap.id U.Mod) A.counit) (LinMap.id W.Mod)) := by
      rw [qB, qC, qB, qC]
    have hspR : tensorMap (LinMap.comp (tensorRid U.Mod) (LinMap.comp (tensorMap (LinMap.id U.Mod) A.counit) U.coact)) (LinMap.id W.Mod) =
        LinMap.comp (tensorMap (tensorRid U.Mod) (LinMap.id W.Mod))
          (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) A.counit) (LinMap.id W.Mod))
            (tensorMap U.coact (LinMap.id W.Mod))) := by
      rw [qB, qC, qB, qC]
    rw [hspU, hspR]
    have hwireU : LinMap.comp (tensorMap (LinMap.id U.Mod) W.act)
        (LinMap.comp (tensorAssoc U.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod U.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod U.Mod A.Mod)
              (LinMap.comp (tensorSwap (tensorMod U.Mod A.Mod) W.Mod)
                (tensorMap (tensorMap (LinMap.id U.Mod) A.unit) (LinMap.id W.Mod)))))) =
        tensorMap (tensorRid U.Mod) (LinMap.id W.Mod) :=
      qO fun u r w => by
        let r0 : k.Carrier := r
        let oneK : (KMod.self k).Carrier := k.one
        have h1 : A.unit.toFun r = A.Mod.smul r0 (A.unit.toFun oneK) := by
          have hr : r = (KMod.self k).smul r0 oneK :=
            (k.mul_comm r0 k.one |>.trans (k.one_mul r0)).symm
          calc A.unit.toFun r = A.unit.toFun ((KMod.self k).smul r0 oneK) := congrArg A.unit.toFun hr
            _ = A.Mod.smul r0 (A.unit.toFun oneK) := A.unit.map_smul r0 oneK
        change tmul u (W.act.toFun (tmul w (A.unit.toFun r))) = tmul (U.Mod.smul r0 u) w
        rw [h1, qG, W.act.map_smul]
        have hw : W.act.toFun (tmul w (A.unit.toFun oneK)) = w :=
          congrArg (fun φ => φ.toFun w) W.act_unit
        rw [hw, qG, ← qI]
    have := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap (tensorMap (LinMap.id U.Mod) A.counit) (LinMap.id W.Mod))
        (tensorMap U.coact (LinMap.id W.Mod)))) hwireU
    simp only [qA] at this ⊢
    exact this
  rw [hfin, U.coact_counit, qQ]

lemma leftDrinfeldMod_ext {k : CRing} {A : Bialgebra k}
    {Z₁ Z₂ : LeftDrinfeldMod A}
    (hobj : Z₁.obj = Z₂.obj)
    (hbr : ∀ W, hobj ▸ (Z₁.halfBraid W).toLin = (Z₂.halfBraid W).toLin) :
    Z₁ = Z₂ := by
  cases Z₁ with
  | mk o₁ b₁ ha₁ hn₁ hu₁ hh₁ =>
    cases Z₂ with
    | mk o₂ b₂ ha₂ hn₂ hu₂ hh₂ =>
      dsimp only at hobj hbr
      subst hobj
      have hb : b₁ = b₂ := funext fun W => linIso_ext (hbr W)
      subst hb
      rfl

lemma ydRightRight_ext {k : CRing} {A : Bialgebra k}
    {V₁ V₂ : YDRightRight A}
    (hmod : V₁.mod = V₂.mod)
    (hco : hmod ▸ V₁.coact = V₂.coact) :
    V₁ = V₂ := by
  cases V₁ with
  | mk m₁ c₁ ha₁ hu₁ hy₁ =>
    cases V₂ with
    | mk m₂ c₂ ha₂ hu₂ hy₂ =>
      dsimp only at hmod hco
      subst hmod
      subst hco
      rfl

lemma zE {k : CRing} {A : Bialgebra k}
    (Z : LeftDrinfeldMod A) (W : RightMod A) :
    (Z.halfBraid W).toLin =
      LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) W.act)
        (LinMap.comp (tensorAssoc Z.obj.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod Z.obj.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod Z.obj.Mod A.Mod)
              (tensorMap (LinMap.id W.Mod) (extractRightCoact Z))))) := by
  apply qJ
  intro w v
  let f := rightModActionHom W w
  have hnat := Z.halfBraid_nat f
  have hpt := congrArg (fun φ => φ.toFun (tmul (A.unit.toFun k.one) v)) hnat
  have hL : (LinMap.comp (Z.halfBraid W).toLin (tensorMap f.toLin (LinMap.id Z.obj.Mod))).toFun
      (tmul (A.unit.toFun k.one) v) = (Z.halfBraid W).toLin.toFun (tmul w v) := by
    change (Z.halfBraid W).toLin.toFun (tmul (W.act.toFun (tmul w (A.unit.toFun k.one))) v) = _
    have hw : W.act.toFun (tmul w (A.unit.toFun k.one)) = w :=
      congrArg (fun φ => φ.toFun w) W.act_unit
    rw [hw]
  have hR : (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) f.toLin) (Z.halfBraid (RightMod.regular A)).toLin).toFun
      (tmul (A.unit.toFun k.one) v) =
      (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) W.act)
        (LinMap.comp (tensorAssoc Z.obj.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod Z.obj.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod Z.obj.Mod A.Mod)
              (tensorMap (LinMap.id W.Mod) (extractRightCoact Z)))))).toFun (tmul w v) := by
    let g₁ : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod Z.obj.Mod W.Mod) :=
      tensorMap (LinMap.id Z.obj.Mod) f.toLin
    let g₂ : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod Z.obj.Mod W.Mod) :=
      LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) W.act)
        (LinMap.comp (tensorAssoc Z.obj.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod Z.obj.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod Z.obj.Mod A.Mod)
              (qH (LinMap.id (tensorMod W.Mod (tensorMod Z.obj.Mod A.Mod))) w))))
    have hg : g₁ = g₂ := qJ fun _ _ => rfl
    exact congrArg (fun φ => φ.toFun ((extractRightCoact Z).toFun v)) hg
  exact hL.symm.trans (hpt.trans hR)

def toYDRightRightOfMod {k : CRing} {A : Bialgebra k} (Z : LeftDrinfeldMod A) :
    YDRightRight A where
  mod := Z.obj
  coact := extractRightCoact Z
  coact_coassoc := by
    let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      (Z.halfBraid (RightMod.regular A)).toLin
    let cAA : LinMap (tensorMod (tensorMod A.Mod A.Mod) Z.obj.Mod) (tensorMod Z.obj.Mod (tensorMod A.Mod A.Mod)) :=
      (Z.halfBraid (tensorRightMod (RightMod.regular A) (RightMod.regular A))).toLin
    have hnat : LinMap.comp cAA (tensorMap A.comul (LinMap.id Z.obj.Mod)) =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.comul) cA :=
      Z.halfBraid_nat (rightModComulHom A)
    have hhex : LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod) cAA =
        LinMap.comp (tensorMap cA (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
              (tensorAssoc A.Mod A.Mod Z.obj.Mod))) :=
      Z.halfBraid_hex (RightMod.regular A) (RightMod.regular A)
        (zv (RightMod.regular A) (RightMod.regular A))
        (diagRightAct_unit (RightMod.regular A) (RightMod.regular A))
    have hcAA : cAA = LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
        (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
              (tensorAssoc A.Mod A.Mod Z.obj.Mod)))) := by
      have h0 := congrArg (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)) hhex
      rw [← qA (tensorAssoc Z.obj.Mod A.Mod A.Mod) (tensorAssocInv Z.obj.Mod A.Mod A.Mod),
          qo, qC] at h0
      exact h0
    have hpre := congrArg (fun φ => LinMap.comp φ
      (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod))) hnat
    have hR : LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.comul) (extractRightCoact Z) =
        LinMap.comp cAA (LinMap.comp (tensorMap (LinMap.comp A.comul A.unit) (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) := by
      change LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.comul)
        (LinMap.comp cA (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod))) = _
      rw [← qA, ← hpre]
      simp only [qA]
      rw [← qA (tensorMap A.comul (LinMap.id Z.obj.Mod)), qB, qC]
    rw [hR, A.comul_unit, hcAA]
    unfold extractRightCoact
    have hwire : LinMap.comp (tensorAssoc A.Mod A.Mod Z.obj.Mod)
        (LinMap.comp (tensorMap (LinMap.comp (tensorMap A.unit A.unit) (tensorLidInv (KMod.self k))) (LinMap.id Z.obj.Mod))
          (tensorLidInv Z.obj.Mod)) =
        LinMap.comp (tensorMap A.unit (LinMap.id (tensorMod A.Mod Z.obj.Mod)))
          (LinMap.comp (tensorLidInv (tensorMod A.Mod Z.obj.Mod))
            (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod))) :=
      qV fun _ => rfl
    have hs1 := congrArg (fun φ => LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
      (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
        (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id A.Mod) cA) φ)))) hwire
    simp only [qA] at hs1 ⊢
    rw [hs1, ← qA (tensorMap (LinMap.id A.Mod) cA),
        qB, qC, qE]
    have hsp : tensorMap A.unit cA =
        LinMap.comp (tensorMap A.unit (LinMap.id (tensorMod Z.obj.Mod A.Mod)))
          (tensorMap (LinMap.id (KMod.self k)) cA) := by
      rw [qB, qE, qC]
    rw [hsp]
    simp only [qA]
    rw [← qA (tensorMap (LinMap.id (KMod.self k)) cA) (tensorLidInv (tensorMod A.Mod Z.obj.Mod)),
        tensorLidInv_nat cA]
    have hwire2 : LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
        (LinMap.comp (tensorMap A.unit (LinMap.id (tensorMod Z.obj.Mod A.Mod)))
          (tensorLidInv (tensorMod Z.obj.Mod A.Mod))) =
        tensorMap (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) (LinMap.id A.Mod) :=
      qJ fun _ _ => rfl
    have hs2 := congrArg (fun φ => LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
      (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
        (LinMap.comp φ (LinMap.comp cA (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)))))) hwire2
    simp only [qA] at hs2 ⊢
    rw [hs2, ← qA (tensorMap cA (LinMap.id A.Mod)),
        qB, qC]
    rfl
  coact_counit := by
    let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      (Z.halfBraid (RightMod.regular A)).toLin
    have hnat : LinMap.comp (tensorSwap (KMod.self k) Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod)) =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.counit) cA := by
      have h0 := Z.halfBraid_nat (rightModCounitHom A)
      rw [Z.halfBraid_unit] at h0
      exact h0
    change LinMap.comp (tensorRid Z.obj.Mod)
      (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.counit)
        (LinMap.comp cA (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)))) = _
    have hpre := congrArg (fun φ => LinMap.comp (tensorRid Z.obj.Mod)
      (LinMap.comp φ (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)))) hnat
    simp only [qA] at hpre ⊢
    rw [← hpre, ← qA (tensorMap A.counit (LinMap.id Z.obj.Mod)),
        qB, qC, A.counit_unit, qQ, qC]
    exact qV fun v => by
      change Z.obj.Mod.smul k.one v = v
      exact Z.obj.Mod.one_smul v
  yd_compat := by
    unfold ydRightRightLHS ydRightRightRHS
    let cA : LinMap (tensorMod A.Mod Z.obj.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      (Z.halfBraid (RightMod.regular A)).toLin
    have hact : LinMap.comp cA (diagRightAct (RightMod.regular A) Z.obj) =
        LinMap.comp (diagRightAct Z.obj (RightMod.regular A)) (tensorMap cA (LinMap.id A.Mod)) :=
      Z.halfBraid_act (RightMod.regular A)
    let ins : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod (tensorMod A.Mod Z.obj.Mod) A.Mod) :=
      tensorMap (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) (LinMap.id A.Mod)
    have hpre := congrArg (fun φ => LinMap.comp φ ins) hact
    -- LHS: cA ∘ diagRightAct A Z ∘ ins = ydRightRightLHS
    have hLHS : LinMap.comp (LinMap.comp cA (diagRightAct (RightMod.regular A) Z.obj)) ins =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
          (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap A.Mod Z.obj.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
                (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp (extractRightCoact Z) Z.obj.act))
                  (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                    (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod A.Mod) (LinMap.id A.Mod))
                      (LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
                        (tensorMap (LinMap.id Z.obj.Mod) A.comul)))))))) := by
      have hcA : cA = LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
          (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap A.Mod Z.obj.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
                (tensorMap (LinMap.id A.Mod) (extractRightCoact Z))))) :=
        zE Z (RightMod.regular A)
      have hdiag : LinMap.comp (diagRightAct (RightMod.regular A) Z.obj) ins =
          LinMap.comp (tensorMap (LinMap.id A.Mod) Z.obj.act)
            (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod A.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
                  (tensorMap (LinMap.id Z.obj.Mod) A.comul)))) := by
        unfold diagRightAct ins
        dsimp only [RightMod.regular]
        have h1 : LinMap.comp (tensorMap (LinMap.id (tensorMod A.Mod Z.obj.Mod)) A.comul)
            (tensorMap (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) (LinMap.id A.Mod)) =
            LinMap.comp (tensorMap (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) (LinMap.id (tensorMod A.Mod A.Mod)))
              (tensorMap (LinMap.id Z.obj.Mod) A.comul) := by
          rw [qB, qB, qC, qE, qE, qC]
        simp only [qA]
        rw [h1]
        have hwire : LinMap.comp (tensorMap A.mul Z.obj.act)
            (LinMap.comp (tensorInterchange A.Mod Z.obj.Mod A.Mod A.Mod)
              (tensorMap (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) (LinMap.id (tensorMod A.Mod A.Mod)))) =
            LinMap.comp (tensorMap (LinMap.id A.Mod) Z.obj.act)
              (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod A.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv Z.obj.Mod A.Mod A.Mod))) :=
          qT fun v a₁ a₂ => by
            change tmul (A.mul.toFun (tmul (A.unit.toFun k.one) a₁)) (Z.obj.act.toFun (tmul v a₂)) =
              tmul a₁ (Z.obj.act.toFun (tmul v a₂))
            have ha : A.mul.toFun (tmul (A.unit.toFun k.one) a₁) = a₁ :=
              congrArg (fun φ => φ.toFun a₁) A.one_mul
            rw [ha]
        have := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id Z.obj.Mod) A.comul)) hwire
        simp only [qA] at this ⊢
        exact this
      dsimp only [RightMod.regular] at hdiag ⊢
      rw [qA, hdiag, hcA]
      simp only [qA]
      rw [← qA (tensorMap (LinMap.id A.Mod) (extractRightCoact Z)),
          qB, qC]
    -- RHS: diagRightAct Z A ∘ (cA ⊗ id) ∘ ins = ydRightRightRHS
    have hRHS : LinMap.comp (LinMap.comp (diagRightAct Z.obj (RightMod.regular A)) (tensorMap cA (LinMap.id A.Mod))) ins =
        LinMap.comp (tensorMap Z.obj.act A.mul)
          (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
            (tensorMap (extractRightCoact Z) A.comul)) := by
      unfold diagRightAct ins
      change LinMap.comp (LinMap.comp (LinMap.comp (tensorMap Z.obj.act A.mul)
        (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
          (tensorMap (LinMap.id (tensorMod Z.obj.Mod A.Mod)) A.comul))) (tensorMap cA (LinMap.id A.Mod)))
        (tensorMap (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod)) (LinMap.id A.Mod)) =
        LinMap.comp (tensorMap Z.obj.act A.mul)
          (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
            (tensorMap (LinMap.comp cA (LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorLidInv Z.obj.Mod))) A.comul))
      simp only [qA]
      rw [qB, qC, qB, qC, qE]
    exact hLHS.symm.trans (hpre.trans hRHS)

def ofYDRightRightMod {k : CRing} {A : HopfAlgebra k} (B : BijectiveAntipode A)
    (V : YDRightRight A.toBialgebra) : LeftDrinfeldMod A.toBialgebra where
  obj := V.mod
  halfBraid W :=
    { toLin := halfBraidOfYDRightRightMod V W
      invLin := za B W V.toRightComod
      left_inv := rrHalfBraid_left_inv B W V.toRightComod
      right_inv := rrHalfBraid_right_inv B W V.toRightComod }
  halfBraid_act W := by
    unfold halfBraidOfYDRightRightMod diagRightAct
    simp only [qA]
    have hL : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
        (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) V.coact)
                (LinMap.comp (tensorMap W.act V.mod.act)
                  (LinMap.comp (tensorInterchange W.Mod V.mod.Mod A.Mod A.Mod)
                    (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.comul))))))) =
        LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
          (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (LinMap.id W.Mod) (ydRightRightLHS V.mod V.coact))
                  (tensorAssoc W.Mod V.mod.Mod A.Mod))))) := by
      unfold ydRightRightLHS
      rw [← qA (tensorMap (LinMap.id W.Mod) V.coact) (tensorMap W.act V.mod.act),
          qB, qC]
      have hsp1 : tensorMap W.act (LinMap.comp V.coact V.mod.act) =
          LinMap.comp (tensorMap W.act (LinMap.id (tensorMod V.mod.Mod A.Mod)))
            (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) (LinMap.comp V.coact V.mod.act)) := by
        rw [qB, qE, qC]
      rw [hsp1]
      simp only [qA]
      have hwireL : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
          (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap W.act (LinMap.id (tensorMod V.mod.Mod A.Mod)))
                  (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) (LinMap.comp V.coact V.mod.act))
                    (tensorInterchange W.Mod V.mod.Mod A.Mod A.Mod)))))) =
          LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))))
            (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
              (LinMap.comp (tensorAssoc V.mod.Mod W.Mod (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))
                    (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssoc V.mod.Mod A.Mod A.Mod))
                      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod)))
                        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssocInv A.Mod V.mod.Mod A.Mod))
                          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact V.mod.act)))
                            (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssoc A.Mod V.mod.Mod A.Mod))
                              (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod)))
                                (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssocInv V.mod.Mod A.Mod A.Mod))
                                  (tensorAssoc W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))))))))))))) := by
        apply qZ
        intro w v a₁ a₂
        let gL : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod V.mod.Mod W.Mod) :=
          LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
            (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                  (qH (LinMap.id (tensorMod W.Mod (tensorMod V.mod.Mod A.Mod))) (W.act.toFun (tmul w a₁))))))
        let gR : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod V.mod.Mod W.Mod) :=
          LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp W.act (tensorMap W.act (LinMap.id A.Mod))))
            (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
              (LinMap.comp (tensorAssoc V.mod.Mod W.Mod (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))
                    (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssoc V.mod.Mod A.Mod A.Mod))
                      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod)))
                        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssocInv A.Mod V.mod.Mod A.Mod))
                          (qH (tensorMap (LinMap.id W.Mod) (qH (LinMap.id (tensorMod A.Mod (tensorMod V.mod.Mod A.Mod))) a₁)) w))))))))
        have hg : gL = gR := qJ fun _ _ => rfl
        exact congrArg (fun φ => φ.toFun (V.coact.toFun (V.mod.act.toFun (tmul v a₂)))) hg
      have hs1 := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.comul)) hwireL
      simp only [qA] at hs1 ⊢
      rw [hs1, W.act_assoc]
      have hwireM : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp W.act (LinMap.comp (tensorMap (LinMap.id W.Mod) A.mul) (tensorAssoc W.Mod A.Mod A.Mod))))
          (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
            (LinMap.comp (tensorAssoc V.mod.Mod W.Mod (tensorMod A.Mod A.Mod))
              (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                (tensorAssocInv W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))))) =
          LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
            (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                  (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id V.mod.Mod) A.mul))))) :=
        tensor_ext4_rr fun _ _ _ _ => rfl
      have hpull : LinMap.comp (tensorAssoc W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))
          (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.comul) =
          LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id V.mod.Mod) A.comul))
            (tensorAssoc W.Mod V.mod.Mod A.Mod) :=
        qO fun _ _ _ => rfl
      rw [hpull]
      have hs2 := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssoc V.mod.Mod A.Mod A.Mod))
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod)))
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssocInv A.Mod V.mod.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact V.mod.act)))
                (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssoc A.Mod V.mod.Mod A.Mod))
                  (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod)))
                    (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorAssocInv V.mod.Mod A.Mod A.Mod))
                      (LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id V.mod.Mod) A.comul))
                        (tensorAssoc W.Mod V.mod.Mod A.Mod)))))))))) hwireM
      simp only [qA] at hs2 ⊢
      rw [hs2]
      repeat rw [← qA (tensorMap (LinMap.id W.Mod) _), qB, qC]
      simp only [qA]
    have hR : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
        (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) (ydRightRightRHS V.mod V.coact))
                (tensorAssoc W.Mod V.mod.Mod A.Mod))))) =
        LinMap.comp (tensorMap V.mod.act W.act)
          (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.comul)
              (tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
                (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
                  (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                    (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                      (tensorMap (LinMap.id W.Mod) V.coact))))) (LinMap.id A.Mod)))) := by
      unfold ydRightRightRHS
      -- Compare both sides on `(w ⊗ v) ⊗ a` via `tensor_ext3_l`!
      apply qO
      intro w v a
      -- Pull out `V.coact v` and `A.comul a`!
      have hcomm : ∀ (x : (tensorMod V.mod.Mod A.Mod).Carrier) (y : (tensorMod A.Mod A.Mod).Carrier),
          (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
            (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                  (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
                    (qH (LinMap.id (tensorMod W.Mod (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod)))) w)))))).toFun (tmul x y) =
          (LinMap.comp (tensorMap V.mod.act W.act)
            (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
                (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
                  (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                    (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                      (qH (LinMap.id (tensorMod W.Mod (tensorMod V.mod.Mod A.Mod))) w))))) (LinMap.id (tensorMod A.Mod A.Mod)))
                (LinMap.id (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod)))))).toFun (tmul x y) := by
        intro x y
        have hxy : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
            (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                  (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
                    (qH (LinMap.id (tensorMod W.Mod (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod)))) w))))) =
            LinMap.comp (tensorMap V.mod.act W.act)
              (LinMap.comp (tensorInterchange V.mod.Mod W.Mod A.Mod A.Mod)
                (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W.act)
                  (LinMap.comp (tensorAssoc V.mod.Mod W.Mod A.Mod)
                    (LinMap.comp (tensorMap (tensorSwap W.Mod V.mod.Mod) (LinMap.id A.Mod))
                      (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                        (qH (LinMap.id (tensorMod W.Mod (tensorMod V.mod.Mod A.Mod))) w))))) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (LinMap.id (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod))))) :=
          qZ fun v₀ b a₁ a₂ => by
            change tmul (V.mod.act.toFun (tmul v₀ a₁)) (W.act.toFun (tmul w (A.mul.toFun (tmul b a₂)))) =
              tmul (V.mod.act.toFun (tmul v₀ a₁)) (W.act.toFun (tmul (W.act.toFun (tmul w b)) a₂))
            have hw := congrArg (fun φ => φ.toFun (tmul (tmul w b) a₂)) W.act_assoc
            exact congrArg (tmul (V.mod.act.toFun (tmul v₀ a₁))) hw.symm
        exact congrArg (fun φ => φ.toFun (tmul x y)) hxy
      exact hcomm (V.coact.toFun v) (A.comul.toFun a)
    rw [hL, V.yd_compat, hR]
  halfBraid_nat {W₁ W₂} f := by
    unfold halfBraidOfYDRightRightMod
    simp only [qA]
    rw [qB, qC, qE]
    have h1 : tensorMap f.toLin V.coact =
        LinMap.comp (tensorMap f.toLin (LinMap.id (tensorMod V.mod.Mod A.Mod)))
          (tensorMap (LinMap.id W₁.Mod) V.coact) := by
      rw [qB, qE, qC]
    rw [h1]
    rw [← qA (tensorAssocInv W₂.Mod V.mod.Mod A.Mod),
        ← qQ V.mod.Mod A.Mod,
        zT f.toLin (LinMap.id V.mod.Mod) (LinMap.id A.Mod),
        qA,
        ← qA (tensorMap (tensorSwap W₂.Mod V.mod.Mod) (LinMap.id A.Mod)),
        qB, qC, qv]
    have hsp : tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) f.toLin) (tensorSwap W₁.Mod V.mod.Mod)) (LinMap.id A.Mod) =
        LinMap.comp (tensorMap (tensorMap (LinMap.id V.mod.Mod) f.toLin) (LinMap.id A.Mod))
          (tensorMap (tensorSwap W₁.Mod V.mod.Mod) (LinMap.id A.Mod)) := by
      rw [qB, qC]
    rw [hsp]
    simp only [qA]
    rw [← qA (tensorAssoc V.mod.Mod W₂.Mod A.Mod),
        zD (LinMap.id V.mod.Mod) f.toLin (LinMap.id A.Mod),
        qA,
        ← qA (tensorMap (LinMap.id V.mod.Mod) W₂.act),
        qB, qC, ← f.map_act]
    have hsp2 : tensorMap (LinMap.id V.mod.Mod) (LinMap.comp f.toLin W₁.act) =
        LinMap.comp (tensorMap (LinMap.id V.mod.Mod) f.toLin) (tensorMap (LinMap.id V.mod.Mod) W₁.act) := by
      rw [qB, qC]
    rw [hsp2]
    simp only [qA]
  halfBraid_unit := by
    unfold halfBraidOfYDRightRightMod
    dsimp only [RightMod.unit, trivRightAct]
    have hwire : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorRid (KMod.self k)) (tensorMap (LinMap.id (KMod.self k)) A.counit)))
        (LinMap.comp (tensorAssoc V.mod.Mod (KMod.self k) A.Mod)
          (LinMap.comp (tensorMap (tensorSwap (KMod.self k) V.mod.Mod) (LinMap.id A.Mod))
            (tensorAssocInv (KMod.self k) V.mod.Mod A.Mod))) =
        LinMap.comp (tensorSwap (KMod.self k) V.mod.Mod)
          (tensorMap (LinMap.id (KMod.self k)) (LinMap.comp (tensorRid V.mod.Mod) (tensorMap (LinMap.id V.mod.Mod) A.counit))) :=
      qT fun r v a => by
        let ea : k.Carrier := A.counit.toFun a
        change tmul v ((KMod.self k).smul ea r) = tmul (V.mod.Mod.smul ea v) r
        rw [qG, ← qI]
    have hs := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id (KMod.self k)) V.coact)) hwire
    simp only [qA] at hs ⊢
    rw [hs, qB, qC, qA, V.coact_counit, qQ, qE]
  halfBraid_hex W₁ W₂ _ _ := by
    unfold halfBraidOfYDRightRightMod
    dsimp only
    unfold diagRightAct
    have hsp1 : tensorMap (LinMap.id V.mod.Mod)
        (LinMap.comp (tensorMap W₁.act W₂.act)
          (LinMap.comp (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)
            (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))) =
        LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorMap W₁.act W₂.act) (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)))
          (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul)) := by
      rw [qB, qC, qA]
    rw [hsp1]
    simp only [qA]
    have hpull : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))
        (LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) A.Mod)
          (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod A.Mod)
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.coact)))) =
        LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod))
          (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
            (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod (tensorMod A.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorAssoc V.mod.Mod A.Mod A.Mod))
                (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap V.coact (LinMap.id A.Mod)))
                  (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.coact))))) := by
      have hww : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.comul))
          (LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) A.Mod)
            (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id A.Mod))
              (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod A.Mod))) =
          LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod))
            (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod (tensorMod A.Mod A.Mod))
                (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap (LinMap.id V.mod.Mod) A.comul)))) :=
        qT fun _ _ _ => rfl
      have := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.coact)) hww
      simp only [qA] at this ⊢
      rw [this, qB, qC, V.coact_coassoc]
      have hspA : tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod))
          (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod) (LinMap.comp (tensorMap V.coact (LinMap.id A.Mod)) V.coact)) =
          LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorAssoc V.mod.Mod A.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap V.coact (LinMap.id A.Mod)))
              (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.coact)) := by
        rw [qB, qB, qC, qC]
      rw [hspA]
    rw [hpull]
    have hRHS : LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W₁.act)
          (LinMap.comp (tensorAssoc V.mod.Mod W₁.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap W₁.Mod V.mod.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv W₁.Mod V.mod.Mod A.Mod) (tensorMap (LinMap.id W₁.Mod) V.coact))))) (LinMap.id W₂.Mod))
        (LinMap.comp (tensorAssocInv W₁.Mod V.mod.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₁.Mod)
            (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W₂.act)
              (LinMap.comp (tensorAssoc V.mod.Mod W₂.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap W₂.Mod V.mod.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv W₂.Mod V.mod.Mod A.Mod) (tensorMap (LinMap.id W₂.Mod) V.coact))))))
            (tensorAssoc W₁.Mod W₂.Mod V.mod.Mod))) =
        LinMap.comp (tensorAssocInv V.mod.Mod W₁.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorMap W₁.act W₂.act) (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)))
            (LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod))
              (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod (tensorMod A.Mod A.Mod))
                  (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorAssoc V.mod.Mod A.Mod A.Mod))
                    (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap V.coact (LinMap.id A.Mod)))
                      (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.coact))))))) := by
      -- Compare on pure tensor `(w₁ ⊗ w₂) ⊗ v` via `fL = fR` applied to `(V.coact ⊗ id)(V.coact v)`!
      apply qO
      intro w₁ w₂ v
      let gL : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod (tensorMod V.mod.Mod W₁.Mod) W₂.Mod) :=
        LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W₁.act)
          (LinMap.comp (tensorAssoc V.mod.Mod W₁.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap W₁.Mod V.mod.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv W₁.Mod V.mod.Mod A.Mod) (tensorMap (LinMap.id W₁.Mod) V.coact))))) (LinMap.id W₂.Mod))
          (LinMap.comp (tensorAssocInv W₁.Mod V.mod.Mod W₂.Mod)
            (qH (tensorMap (LinMap.id W₁.Mod)
              (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W₂.act)
                (LinMap.comp (tensorAssoc V.mod.Mod W₂.Mod A.Mod)
                  (LinMap.comp (tensorMap (tensorSwap W₂.Mod V.mod.Mod) (LinMap.id A.Mod))
                    (LinMap.comp (tensorAssocInv W₂.Mod V.mod.Mod A.Mod)
                      (qH (LinMap.id (tensorMod W₂.Mod (tensorMod V.mod.Mod A.Mod))) w₂)))))) w₁))
      let gR : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod (tensorMod V.mod.Mod W₁.Mod) W₂.Mod) :=
        LinMap.comp (tensorAssocInv V.mod.Mod W₁.Mod W₂.Mod)
          (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorMap W₁.act W₂.act) (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)))
            (LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod))
              (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod (tensorMod A.Mod A.Mod))
                  (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorAssoc V.mod.Mod A.Mod A.Mod))
                    (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorMap V.coact (LinMap.id A.Mod)))
                      (qH (LinMap.id (tensorMod (tensorMod W₁.Mod W₂.Mod) (tensorMod V.mod.Mod A.Mod))) (tmul w₁ w₂))))))))
      have hg : gL = gR := by
        apply qJ
        intro v₀ a₂
        let hL' : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod (tensorMod V.mod.Mod W₁.Mod) W₂.Mod) :=
          LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) W₁.act)
            (LinMap.comp (tensorAssoc V.mod.Mod W₁.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap W₁.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv W₁.Mod V.mod.Mod A.Mod)
                  (qH (LinMap.id (tensorMod W₁.Mod (tensorMod V.mod.Mod A.Mod))) w₁))))) (LinMap.id W₂.Mod))
            (qN (LinMap.id (tensorMod (tensorMod V.mod.Mod A.Mod) W₂.Mod)) (W₂.act.toFun (tmul w₂ a₂)))
        let hR' : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod (tensorMod V.mod.Mod W₁.Mod) W₂.Mod) :=
          LinMap.comp (tensorAssocInv V.mod.Mod W₁.Mod W₂.Mod)
            (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorMap W₁.act W₂.act) (tensorInterchange W₁.Mod W₂.Mod A.Mod A.Mod)))
              (LinMap.comp (tensorAssoc V.mod.Mod (tensorMod W₁.Mod W₂.Mod) (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap (tensorMod W₁.Mod W₂.Mod) V.mod.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (LinMap.comp (tensorAssocInv (tensorMod W₁.Mod W₂.Mod) V.mod.Mod (tensorMod A.Mod A.Mod))
                    (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (tensorAssoc V.mod.Mod A.Mod A.Mod))
                      (qH (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) (qN (LinMap.id (tensorMod (tensorMod V.mod.Mod A.Mod) A.Mod)) a₂)) (tmul w₁ w₂)))))))
        have hh : hL' = hR' := qJ fun _ _ => rfl
        exact congrArg (fun φ => φ.toFun (V.coact.toFun v₀)) hh
      exact congrArg (fun φ => φ.toFun (V.coact.toFun v)) hg
    exact hRHS.symm

lemma part3a_ZModLeft_equiv (k : CRing) (A : HopfAlgebra k) (B : BijectiveAntipode A) :
    ∃ (toYDMod : LeftDrinfeldMod A.toBialgebra → YDRightRight A.toBialgebra)
      (ofYDMod : YDRightRight A.toBialgebra → LeftDrinfeldMod A.toBialgebra),
      (∀ Z, ∃ h : (toYDMod Z).mod = Z.obj,
        h ▸ (toYDMod Z).coact = extractRightCoact Z) ∧
      (∀ V, ∃ h : (ofYDMod V).obj = V.mod,
        ∀ W, h ▸ ((ofYDMod V).halfBraid W).toLin = halfBraidOfYDRightRightMod V W) ∧
      (∀ Z, ofYDMod (toYDMod Z) = Z) ∧
      (∀ V, toYDMod (ofYDMod V) = V) ∧
      (∀ Z₁ Z₂ (f : RightModHom Z₁.obj Z₂.obj),
        IsZModLeftHom Z₁ Z₂ f ↔
          LinMap.comp (extractRightCoact Z₂) f.toLin =
            LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) (extractRightCoact Z₁)) := by
  refine ⟨toYDRightRightOfMod, ofYDRightRightMod B, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z; exact ⟨rfl, rfl⟩
  · intro V; exact ⟨rfl, fun _ => rfl⟩
  · intro Z
    exact leftDrinfeldMod_ext rfl fun W => (zE Z W).symm
  · intro V
    refine ydRightRight_ext rfl ?_
    change extractRightCoact (ofYDRightRightMod B V) = V.coact
    unfold extractRightCoact ofYDRightRightMod halfBraidOfYDRightRightMod
    dsimp only [RightMod.regular]
    have hwire : LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.mul)
        (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv A.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap A.unit (LinMap.id (tensorMod V.mod.Mod A.Mod)))
                (tensorLidInv (tensorMod V.mod.Mod A.Mod)))))) =
        LinMap.id (tensorMod V.mod.Mod A.Mod) :=
      qJ fun v a => by
        change tmul v (A.mul.toFun (tmul (A.unit.toFun k.one) a)) = tmul v a
        have ha : A.mul.toFun (tmul (A.unit.toFun k.one) a) = a :=
          congrArg (fun φ => φ.toFun a) A.one_mul
        rw [ha]
    have hcomm : LinMap.comp (tensorMap (LinMap.id A.Mod) V.coact)
        (LinMap.comp (tensorMap A.unit (LinMap.id V.mod.Mod)) (tensorLidInv V.mod.Mod)) =
        LinMap.comp (tensorMap A.unit (LinMap.id (tensorMod V.mod.Mod A.Mod)))
          (LinMap.comp (tensorLidInv (tensorMod V.mod.Mod A.Mod)) V.coact) := by
      rw [← qA, qB, qC, qE]
      have hsp : tensorMap A.unit V.coact =
          LinMap.comp (tensorMap A.unit (LinMap.id (tensorMod V.mod.Mod A.Mod)))
            (tensorMap (LinMap.id (KMod.self k)) V.coact) := by
        rw [qB, qE, qC]
      rw [hsp, qA, ← tensorLidInv_nat V.coact]
    simp only [qA]
    rw [hcomm]
    have hs := congrArg (fun φ => LinMap.comp φ V.coact) hwire
    simp only [qA, qC] at hs ⊢
    exact hs
  · intro Z₁ Z₂ f
    constructor
    · intro h
      have hreg := h (RightMod.regular A.toBialgebra)
      unfold extractRightCoact
      have hpre := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorMap A.unit (LinMap.id Z₁.obj.Mod)) (tensorLidInv Z₁.obj.Mod))) hreg
      have hR : LinMap.comp (tensorMap (LinMap.id A.Mod) f.toLin)
          (LinMap.comp (tensorMap A.unit (LinMap.id Z₁.obj.Mod)) (tensorLidInv Z₁.obj.Mod)) =
          LinMap.comp (LinMap.comp (tensorMap A.unit (LinMap.id Z₂.obj.Mod)) (tensorLidInv Z₂.obj.Mod)) f.toLin := by
        rw [← qA, qB, qC, qE]
        have hsp : tensorMap A.unit f.toLin =
            LinMap.comp (tensorMap A.unit (LinMap.id Z₂.obj.Mod)) (tensorMap (LinMap.id (KMod.self k)) f.toLin) := by
          rw [qB, qE, qC]
        rw [hsp, qA, tensorLidInv_nat f.toLin, qA]
      dsimp only [RightMod.regular] at hpre
      simp only [qA] at hpre ⊢
      rw [hR] at hpre
      simp only [qA] at hpre
      exact hpre.symm
    · intro hco W
      rw [zE Z₁ W, zE Z₂ W]
      simp only [qA]
      rw [qB, qC, hco]
      have hsp1 : tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) (extractRightCoact Z₁)) =
          LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap f.toLin (LinMap.id A.Mod)))
            (tensorMap (LinMap.id W.Mod) (extractRightCoact Z₁)) := by
        rw [qB, qC]
      rw [hsp1]
      rw [← qA (tensorAssocInv W.Mod Z₂.obj.Mod A.Mod),
          zT (LinMap.id W.Mod) f.toLin (LinMap.id A.Mod),
          qA,
          ← qA (tensorMap (tensorSwap W.Mod Z₂.obj.Mod) (LinMap.id A.Mod)),
          qB, qC, qv]
      have hsp2 : tensorMap (LinMap.comp (tensorMap f.toLin (LinMap.id W.Mod)) (tensorSwap W.Mod Z₁.obj.Mod)) (LinMap.id A.Mod) =
          LinMap.comp (tensorMap (tensorMap f.toLin (LinMap.id W.Mod)) (LinMap.id A.Mod))
            (tensorMap (tensorSwap W.Mod Z₁.obj.Mod) (LinMap.id A.Mod)) := by
        rw [qB, qC]
      rw [hsp2]
      simp only [qA]
      rw [← qA (tensorAssoc Z₂.obj.Mod W.Mod A.Mod),
          zD f.toLin (LinMap.id W.Mod) (LinMap.id A.Mod),
          qA,
          ← qA (tensorMap (LinMap.id Z₂.obj.Mod) W.act),
          qB, qC]
      have hsp3 : tensorMap f.toLin (LinMap.comp W.act (tensorMap (LinMap.id W.Mod) (LinMap.id A.Mod))) =
          LinMap.comp (tensorMap f.toLin (LinMap.id W.Mod)) (tensorMap (LinMap.id Z₁.obj.Mod) W.act) := by
        rw [qQ, qE, qB, qE, qC]
      rw [hsp3]
      simp only [qA]

-- ============================================================================
-- Section 5B: Part (3b) Z_r(M^A) ≅ YD^A_A & Unified Part (3)
-- ============================================================================

lemma rightDrinfeldComod_ext {k : CRing} {A : Bialgebra k}
    {Z₁ Z₂ : RightDrinfeldComod A}
    (hobj : Z₁.obj = Z₂.obj)
    (hbr : ∀ W, hobj ▸ (Z₁.halfBraid W).toLin = (Z₂.halfBraid W).toLin) :
    Z₁ = Z₂ := by
  cases Z₁ with
  | mk o₁ b₁ hc₁ hn₁ hu₁ hh₁ =>
    cases Z₂ with
    | mk o₂ b₂ hc₂ hn₂ hu₂ hh₂ =>
      dsimp only at hobj hbr
      subst hobj
      have hb : b₁ = b₂ := funext fun W => linIso_ext (hbr W)
      subst hb
      rfl

lemma rightDrinfeldComod_triv {k : CRing} {A : Bialgebra k}
    (Z : RightDrinfeldComod A) (M : KMod k) :
    (Z.halfBraid (qY A M)).toLin = tensorSwap Z.obj.Mod M := by
  apply qJ
  intro v m
  have hnat := Z.halfBraid_nat (zg A M m)
  rw [Z.halfBraid_unit] at hnat
  have hpt := congrArg (fun φ => φ.toFun (tmul v k.one)) hnat
  change (Z.halfBraid (qY A M)).toLin.toFun (tmul v (M.smul k.one m)) =
    tmul (M.smul k.one m) v at hpt
  rw [M.one_smul m] at hpt
  exact hpt

lemma qu {k : CRing} {A : Bialgebra k}
    (Z : RightDrinfeldComod A) (W : RightComod A) :
    (Z.halfBraid W).toLin =
      LinMap.comp (tensorMap (LinMap.id W.Mod) (extractRightAct Z))
        (LinMap.comp (tensorAssoc W.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod W.Mod) (LinMap.id A.Mod))
            (LinMap.comp (tensorAssocInv Z.obj.Mod W.Mod A.Mod)
              (tensorMap (LinMap.id Z.obj.Mod) W.coact)))) := by
  let cW : LinMap (tensorMod Z.obj.Mod W.Mod) (tensorMod W.Mod Z.obj.Mod) := (Z.halfBraid W).toLin
  let cA : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod A.Mod Z.obj.Mod) :=
    (Z.halfBraid (RightComod.regular A)).toLin
  let cT : LinMap (tensorMod Z.obj.Mod W.Mod) (tensorMod W.Mod Z.obj.Mod) :=
    (Z.halfBraid (qY A W.Mod)).toLin
  let cTA : LinMap (tensorMod Z.obj.Mod (tensorMod W.Mod A.Mod)) (tensorMod (tensorMod W.Mod A.Mod) Z.obj.Mod) :=
    (Z.halfBraid (zF (qY A W.Mod) (RightComod.regular A))).toLin
  have hnat : LinMap.comp cTA (tensorMap (LinMap.id Z.obj.Mod) W.coact) =
      LinMap.comp (tensorMap W.coact (LinMap.id Z.obj.Mod)) cW :=
    Z.halfBraid_nat (rightComodCoactHom W)
  have hhex : LinMap.comp (tensorAssoc W.Mod A.Mod Z.obj.Mod) cTA =
      LinMap.comp (tensorMap (LinMap.id W.Mod) cA)
        (LinMap.comp (tensorAssoc W.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap cT (LinMap.id A.Mod))
            (tensorAssocInv Z.obj.Mod W.Mod A.Mod))) :=
    Z.halfBraid_hex (qY A W.Mod) (RightComod.regular A)
      (zJ (qY A W.Mod) (RightComod.regular A))
      (zN (qY A W.Mod) (RightComod.regular A))
  have hcT : cT = tensorSwap Z.obj.Mod W.Mod := rightDrinfeldComod_triv Z W.Mod
  rw [hcT] at hhex
  have hproj : LinMap.comp (tensorMap (LinMap.comp (tensorRid W.Mod) (tensorMap (LinMap.id W.Mod) A.counit)) (LinMap.id Z.obj.Mod))
      (LinMap.comp (tensorMap W.coact (LinMap.id Z.obj.Mod)) cW) = cW := by
    rw [← qA, qB, qC, qA, W.coact_counit,
        qQ, qC]
  have hstep := congrArg (LinMap.comp (tensorMap (LinMap.comp (tensorRid W.Mod) (tensorMap (LinMap.id W.Mod) A.counit)) (LinMap.id Z.obj.Mod))) hnat
  rw [hproj] at hstep
  change cW = _
  rw [← hstep]
  have hcTA : cTA = LinMap.comp (tensorAssocInv W.Mod A.Mod Z.obj.Mod)
      (LinMap.comp (tensorMap (LinMap.id W.Mod) cA)
        (LinMap.comp (tensorAssoc W.Mod Z.obj.Mod A.Mod)
          (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod W.Mod) (LinMap.id A.Mod))
            (tensorAssocInv Z.obj.Mod W.Mod A.Mod)))) := by
    have h0 := congrArg (LinMap.comp (tensorAssocInv W.Mod A.Mod Z.obj.Mod)) hhex
    rw [← qA (tensorAssocInv W.Mod A.Mod Z.obj.Mod) (tensorAssoc W.Mod A.Mod Z.obj.Mod),
        qw, qC] at h0
    exact h0
  rw [hcTA]
  have hwire : LinMap.comp (tensorMap (LinMap.comp (tensorRid W.Mod) (tensorMap (LinMap.id W.Mod) A.counit)) (LinMap.id Z.obj.Mod))
      (tensorAssocInv W.Mod A.Mod Z.obj.Mod) =
      tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod))) :=
    qT fun w a v => by
      let ea : k.Carrier := A.counit.toFun a
      change tmul (W.Mod.smul ea w) v = tmul w (Z.obj.Mod.smul ea v)
      rw [qI, ← qG]
  have hs := congrArg (fun φ => LinMap.comp φ
    (LinMap.comp (tensorMap (LinMap.id W.Mod) cA)
      (LinMap.comp (tensorAssoc W.Mod Z.obj.Mod A.Mod)
        (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod W.Mod) (LinMap.id A.Mod))
          (LinMap.comp (tensorAssocInv Z.obj.Mod W.Mod A.Mod)
            (tensorMap (LinMap.id Z.obj.Mod) W.coact)))))) hwire
  simp only [qA] at hs ⊢
  rw [hs, ← qA (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod)))),
      qB, qC]
  rfl

def toYDRightRightOfComod {k : CRing} {A : Bialgebra k} (Z : RightDrinfeldComod A) :
    YDRightRight A where
  mod :=
    { Mod := Z.obj.Mod
      act := extractRightAct Z
      act_assoc := by
        let cA : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod A.Mod Z.obj.Mod) :=
          (Z.halfBraid (RightComod.regular A)).toLin
        let cAA : LinMap (tensorMod Z.obj.Mod (tensorMod A.Mod A.Mod)) (tensorMod (tensorMod A.Mod A.Mod) Z.obj.Mod) :=
          (Z.halfBraid (zF (RightComod.regular A) (RightComod.regular A))).toLin
        have hnat : LinMap.comp cA (tensorMap (LinMap.id Z.obj.Mod) A.mul) =
            LinMap.comp (tensorMap A.mul (LinMap.id Z.obj.Mod)) cAA :=
          Z.halfBraid_nat (rightComodMulHom A)
        have hhex : LinMap.comp (tensorAssoc A.Mod A.Mod Z.obj.Mod) cAA =
            LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
              (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
                  (tensorAssocInv Z.obj.Mod A.Mod A.Mod))) :=
          Z.halfBraid_hex (RightComod.regular A) (RightComod.regular A)
            (zJ (RightComod.regular A) (RightComod.regular A))
            (zN (RightComod.regular A) (RightComod.regular A))
        have hcAA : cAA = LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)
            (LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
              (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
                  (tensorAssocInv Z.obj.Mod A.Mod A.Mod)))) := by
          have h0 := congrArg (LinMap.comp (tensorAssocInv A.Mod A.Mod Z.obj.Mod)) hhex
          rw [← qA (tensorAssocInv A.Mod A.Mod Z.obj.Mod) (tensorAssoc A.Mod A.Mod Z.obj.Mod),
              qw, qC] at h0
          exact h0
        have hpost := congrArg (LinMap.comp (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod)))) hnat
        have hL : LinMap.comp (extractRightAct Z) (tensorMap (LinMap.id Z.obj.Mod) A.mul) =
            LinMap.comp (tensorLid Z.obj.Mod)
              (LinMap.comp (tensorMap (LinMap.comp A.counit A.mul) (LinMap.id Z.obj.Mod)) cAA) := by
          change LinMap.comp (LinMap.comp (tensorLid Z.obj.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id Z.obj.Mod)) cA))
            (tensorMap (LinMap.id Z.obj.Mod) A.mul) = _
          rw [qA, qA, hnat, ← qA (tensorMap A.counit (LinMap.id Z.obj.Mod)),
              qB, qC]
        have hLHS_goal : LinMap.comp (extractRightAct Z) (tensorMap (extractRightAct Z) (LinMap.id A.Mod)) =
            LinMap.comp (extractRightAct Z)
              (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul) (tensorAssoc Z.obj.Mod A.Mod A.Mod)) := by
          -- Equate via tensorAssocInv on the right!
          have hR0 : LinMap.comp (extractRightAct Z) (tensorMap (LinMap.id Z.obj.Mod) A.mul) =
              LinMap.comp (LinMap.comp (extractRightAct Z) (tensorMap (extractRightAct Z) (LinMap.id A.Mod)))
                (tensorAssocInv Z.obj.Mod A.Mod A.Mod) := by
            rw [hL, A.counit_mul, hcAA]
            have hwire1 : LinMap.comp (tensorLid Z.obj.Mod)
                (LinMap.comp (tensorMap (LinMap.comp (tensorLid (KMod.self k)) (tensorMap A.counit A.counit)) (LinMap.id Z.obj.Mod))
                  (tensorAssocInv A.Mod A.Mod Z.obj.Mod)) =
                LinMap.comp (tensorLid Z.obj.Mod)
                  (tensorMap A.counit (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod)))) :=
              qT fun a₁ a₂ v => by
                let e1 : k.Carrier := A.counit.toFun a₁
                let e2 : k.Carrier := A.counit.toFun a₂
                change Z.obj.Mod.smul (k.mul e1 e2) v = Z.obj.Mod.smul e1 (Z.obj.Mod.smul e2 v)
                exact Z.obj.Mod.mul_smul e1 e2 v
            have hs1 := congrArg (fun φ => LinMap.comp φ
              (LinMap.comp (tensorMap (LinMap.id A.Mod) cA)
                (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                  (LinMap.comp (tensorMap cA (LinMap.id A.Mod))
                    (tensorAssocInv Z.obj.Mod A.Mod A.Mod))))) hwire1
            simp only [qA] at hs1 ⊢
            rw [hs1, ← qA (tensorMap A.counit (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod)))),
                qB, qE]
            have hwire2 : LinMap.comp (tensorLid Z.obj.Mod)
                (LinMap.comp (tensorMap A.counit (extractRightAct Z)) (tensorAssoc A.Mod Z.obj.Mod A.Mod)) =
                LinMap.comp (extractRightAct Z)
                  (tensorMap (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod))) (LinMap.id A.Mod)) :=
              qO fun a v b => by
                let ea : k.Carrier := A.counit.toFun a
                change Z.obj.Mod.smul ea ((extractRightAct Z).toFun (tmul v b)) =
                  (extractRightAct Z).toFun (tmul (Z.obj.Mod.smul ea v) b)
                rw [qI, (extractRightAct Z).map_smul]
            have hs2 := congrArg (fun φ => LinMap.comp φ
              (LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (tensorAssocInv Z.obj.Mod A.Mod A.Mod))) hwire2
            simp only [qA] at hs2 ⊢
            change LinMap.comp (tensorLid Z.obj.Mod)
              (LinMap.comp (tensorMap A.counit (extractRightAct Z))
                (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                  (LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (tensorAssocInv Z.obj.Mod A.Mod A.Mod)))) = _
            rw [hs2, ← qA (tensorMap (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod))) (LinMap.id A.Mod)),
                qB, qC]
            rfl
          have hcomp := congrArg (fun φ => LinMap.comp φ (tensorAssoc Z.obj.Mod A.Mod A.Mod)) hR0
          rw [qA, qA, qw, qE] at hcomp
          exact hcomp.symm
        exact hLHS_goal
      act_unit := by
        let cA : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod A.Mod Z.obj.Mod) :=
          (Z.halfBraid (RightComod.regular A)).toLin
        have hnat : LinMap.comp cA (tensorMap (LinMap.id Z.obj.Mod) A.unit) =
            LinMap.comp (tensorMap A.unit (LinMap.id Z.obj.Mod)) (tensorSwap Z.obj.Mod (KMod.self k)) := by
          have h0 := Z.halfBraid_nat (rightComodUnitHom A)
          rw [Z.halfBraid_unit] at h0
          exact h0
        change LinMap.comp (LinMap.comp (tensorLid Z.obj.Mod) (LinMap.comp (tensorMap A.counit (LinMap.id Z.obj.Mod)) cA))
          (LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.unit) (tensorRidInv Z.obj.Mod)) = _
        have hpre := congrArg (fun φ => LinMap.comp (tensorLid Z.obj.Mod)
          (LinMap.comp (tensorMap A.counit (LinMap.id Z.obj.Mod)) (LinMap.comp φ (tensorRidInv Z.obj.Mod)))) hnat
        simp only [qA] at hpre ⊢
        rw [hpre, ← qA (tensorMap A.counit (LinMap.id Z.obj.Mod)),
            qB, qC, A.counit_unit, qQ, qC]
        exact qV fun v => by
          change Z.obj.Mod.smul k.one v = v
          exact Z.obj.Mod.one_smul v }
  coact := Z.obj.coact
  coact_coassoc := Z.obj.coact_coassoc
  coact_counit := Z.obj.coact_counit
  yd_compat := by
    unfold ydRightRightLHS ydRightRightRHS
    dsimp only
    let cA : LinMap (tensorMod Z.obj.Mod A.Mod) (tensorMod A.Mod Z.obj.Mod) :=
      (Z.halfBraid (RightComod.regular A)).toLin
    have hco : LinMap.comp (diagRightCoact (RightComod.regular A) Z.obj) cA =
        LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (diagRightCoact Z.obj (RightComod.regular A)) :=
      Z.halfBraid_coact (RightComod.regular A)
    let proj : LinMap (tensorMod (tensorMod A.Mod Z.obj.Mod) A.Mod) (tensorMod Z.obj.Mod A.Mod) :=
      tensorMap (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod))) (LinMap.id A.Mod)
    have hpost := congrArg (LinMap.comp proj) hco
    -- LHS: proj ∘ diagRightCoact A Z ∘ cA = ydRightRightLHS
    have hLHS : LinMap.comp proj (LinMap.comp (diagRightCoact (RightComod.regular A) Z.obj) cA) =
        LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
          (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap A.Mod Z.obj.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
                (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp Z.obj.coact (extractRightAct Z)))
                  (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
                    (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod A.Mod) (LinMap.id A.Mod))
                      (LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
                        (tensorMap (LinMap.id Z.obj.Mod) A.comul)))))))) := by
      have hcA : cA = LinMap.comp (tensorMap (LinMap.id A.Mod) (extractRightAct Z))
          (LinMap.comp (tensorAssoc A.Mod Z.obj.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap Z.obj.Mod A.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv Z.obj.Mod A.Mod A.Mod)
                (tensorMap (LinMap.id Z.obj.Mod) A.comul)))) :=
        qu Z (RightComod.regular A)
      have hdiag : LinMap.comp proj (diagRightCoact (RightComod.regular A) Z.obj) =
          LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
            (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap A.Mod Z.obj.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
                  (tensorMap (LinMap.id A.Mod) Z.obj.coact)))) := by
        unfold proj diagRightCoact
        dsimp only [RightComod.regular]
        rw [← qA (tensorMap (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod))) (LinMap.id A.Mod)),
            qB, qE, qC]
        have hwire : LinMap.comp (tensorMap (LinMap.comp (tensorLid Z.obj.Mod) (tensorMap A.counit (LinMap.id Z.obj.Mod))) A.mul)
            (tensorInterchange A.Mod A.Mod Z.obj.Mod A.Mod) =
            LinMap.comp (tensorMap (LinMap.id Z.obj.Mod) A.mul)
              (LinMap.comp (tensorAssoc Z.obj.Mod A.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap A.Mod Z.obj.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv A.Mod Z.obj.Mod A.Mod)
                    (tensorMap (LinMap.comp (tensorLid A.Mod) (tensorMap A.counit (LinMap.id A.Mod))) (LinMap.id (tensorMod Z.obj.Mod A.Mod)))))) :=
          qZ fun a₁ a₂ v b => by
            let e1 : k.Carrier := A.counit.toFun a₁
            change tmul (Z.obj.Mod.smul e1 v) (A.mul.toFun (tmul a₂ b)) =
              tmul v (A.mul.toFun (tmul (A.Mod.smul e1 a₂) b))
            rw [qI, ← qG, ← A.mul.map_smul, ← qI]
        have hs := congrArg (fun φ => LinMap.comp φ (tensorMap A.comul Z.obj.coact)) hwire
        rw [← qA, hs]
        simp only [qA]
        rw [qB, qC, qA, A.counit_left]
      dsimp only [RightComod.regular] at hdiag ⊢
      rw [← qA, hdiag, hcA]
      simp only [qA]
      rw [← qA (tensorMap (LinMap.id A.Mod) Z.obj.coact),
          qB, qC]
    -- RHS: proj ∘ (cA ⊗ id) ∘ diagRightCoact Z A = ydRightRightRHS
    have hRHS : LinMap.comp proj (LinMap.comp (tensorMap cA (LinMap.id A.Mod)) (diagRightCoact Z.obj (RightComod.regular A))) =
        LinMap.comp (tensorMap (extractRightAct Z) A.mul)
          (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
            (tensorMap Z.obj.coact A.comul)) := by
      dsimp only [proj, RightComod.regular]
      unfold diagRightCoact
      rw [← qA (tensorMap _ (LinMap.id A.Mod)) (tensorMap cA (LinMap.id A.Mod)),
          qB, qC]
      change LinMap.comp (tensorMap (extractRightAct Z) (LinMap.id A.Mod))
        (LinMap.comp (tensorMap (LinMap.id (tensorMod Z.obj.Mod A.Mod)) A.mul)
          (LinMap.comp (tensorInterchange Z.obj.Mod A.Mod A.Mod A.Mod)
            (tensorMap Z.obj.coact A.comul))) = _
      rw [← qA (tensorMap (extractRightAct Z) (LinMap.id A.Mod)),
          qB, qE, qC]
    exact hLHS.symm.trans (hpost.trans hRHS)

def zq {k : CRing} {A : HopfAlgebra k} (B : BijectiveAntipode A)
    (V : YDRightRight A.toBialgebra) : RightDrinfeldComod A.toBialgebra where
  obj := V.toRightComod
  halfBraid W :=
    { toLin := halfBraidOfYDRightRightComod V W
      invLin := za B V.mod W
      left_inv := rrHalfBraid_left_inv B V.mod W
      right_inv := rrHalfBraid_right_inv B V.mod W }
  halfBraid_coact W := by
    unfold halfBraidOfYDRightRightComod diagRightCoact
    dsimp only [YDRightRight.toRightComod]
    simp only [qA]
    have hL : LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.mul)
        (LinMap.comp (tensorInterchange W.Mod A.Mod V.mod.Mod A.Mod)
          (LinMap.comp (tensorMap W.coact V.coact)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                    (tensorMap (LinMap.id V.mod.Mod) W.coact))))))) =
        LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod) (ydRightRightLHS V.mod V.coact))
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                  (tensorMap (LinMap.id V.mod.Mod) W.coact))))) := by
      unfold ydRightRightLHS
      rw [← qA (tensorMap W.coact V.coact) (tensorMap (LinMap.id W.Mod) V.mod.act),
          qB, qE]
      have hsp1 : tensorMap W.coact (LinMap.comp V.coact V.mod.act) =
          LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) (LinMap.comp V.coact V.mod.act))
            (tensorMap W.coact (LinMap.id (tensorMod V.mod.Mod A.Mod))) := by
        rw [qB, qC, qE]
      rw [hsp1]
      simp only [qA]
      have hpullW : LinMap.comp (tensorMap W.coact (LinMap.id (tensorMod V.mod.Mod A.Mod)))
          (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                (tensorMap (LinMap.id V.mod.Mod) W.coact)))) =
          LinMap.comp (tensorAssoc (tensorMod W.Mod A.Mod) V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod (tensorMod W.Mod A.Mod)) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W.Mod A.Mod) A.Mod)
                (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
                  (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id W.Mod) A.comul))
                    (tensorMap (LinMap.id V.mod.Mod) W.coact))))) := by
        have hww : LinMap.comp (tensorMap W.coact (LinMap.id (tensorMod V.mod.Mod A.Mod)))
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W.Mod A.Mod))) =
            LinMap.comp (tensorAssoc (tensorMod W.Mod A.Mod) V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod (tensorMod W.Mod A.Mod)) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W.Mod A.Mod) A.Mod)
                  (tensorMap (LinMap.id V.mod.Mod) (tensorMap W.coact (LinMap.id A.Mod))))) :=
          qT fun _ _ _ => rfl
        have := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id V.mod.Mod) W.coact)) hww
        simp only [qA] at this ⊢
        rw [this, qB, qC]
        have hco : LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact =
            LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact) := by
          have h0 := congrArg (LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod)) W.coact_coassoc
          rw [← qA (tensorAssocInv W.Mod A.Mod A.Mod) (tensorAssoc W.Mod A.Mod A.Mod),
              qw, qC] at h0
          exact h0.symm
        rw [hco]
        have hspA : tensorMap (LinMap.id V.mod.Mod)
            (LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact)) =
            LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id W.Mod) A.comul))
                (tensorMap (LinMap.id V.mod.Mod) W.coact)) := by
          rw [qB, qB, qC, qC]
        rw [hspA]
      rw [hpullW]
      have hpullC : LinMap.comp (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id V.mod.Mod) A.comul))
          (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
              (tensorAssocInv V.mod.Mod W.Mod A.Mod))) =
          LinMap.comp (tensorAssoc W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod (tensorMod A.Mod A.Mod))
                (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id W.Mod) A.comul)))) :=
        qT fun _ _ _ => rfl
      have hspC : tensorMap (LinMap.id W.Mod)
          (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.mul)
            (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv A.Mod V.mod.Mod A.Mod)
                  (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact V.mod.act))
                    (LinMap.comp (tensorAssoc A.Mod V.mod.Mod A.Mod)
                      (LinMap.comp (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod))
                        (LinMap.comp (tensorAssocInv V.mod.Mod A.Mod A.Mod)
                          (tensorMap (LinMap.id V.mod.Mod) A.comul))))))))) =
          LinMap.comp (tensorMap (LinMap.id W.Mod)
            (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.mul)
              (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv A.Mod V.mod.Mod A.Mod)
                    (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact V.mod.act))
                      (LinMap.comp (tensorAssoc A.Mod V.mod.Mod A.Mod)
                        (LinMap.comp (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod))
                          (tensorAssocInv V.mod.Mod A.Mod A.Mod)))))))))
            (tensorMap (LinMap.id W.Mod) (tensorMap (LinMap.id V.mod.Mod) A.comul)) := by
        rw [qB, qC]
        simp only [qA]
      rw [hspC]
      simp only [qA]
      have hpullC2 := congrArg (fun φ => LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod)
          (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.mul)
            (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv A.Mod V.mod.Mod A.Mod)
                  (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact V.mod.act))
                    (LinMap.comp (tensorAssoc A.Mod V.mod.Mod A.Mod)
                      (LinMap.comp (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod))
                        (tensorAssocInv V.mod.Mod A.Mod A.Mod)))))))))
          (LinMap.comp φ (tensorMap (LinMap.id V.mod.Mod) W.coact)))) hpullC
      simp only [qA] at hpullC2 ⊢
      rw [hpullC2]
      have hwire : LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.mul)
          (LinMap.comp (tensorInterchange W.Mod A.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod A.Mod)) (LinMap.comp V.coact V.mod.act))
              (LinMap.comp (tensorAssoc (tensorMod W.Mod A.Mod) V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod (tensorMod W.Mod A.Mod)) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W.Mod A.Mod) A.Mod)
                    (tensorMap (LinMap.id V.mod.Mod) (tensorAssocInv W.Mod A.Mod A.Mod))))))) =
          LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod)
              (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.mul)
                (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod)
                  (LinMap.comp (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod))
                    (LinMap.comp (tensorAssocInv A.Mod V.mod.Mod A.Mod)
                      (LinMap.comp (tensorMap (LinMap.id A.Mod) (LinMap.comp V.coact V.mod.act))
                        (LinMap.comp (tensorAssoc A.Mod V.mod.Mod A.Mod)
                          (LinMap.comp (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod))
                            (tensorAssocInv V.mod.Mod A.Mod A.Mod)))))))))
              (LinMap.comp (tensorAssoc W.Mod V.mod.Mod (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (tensorAssocInv V.mod.Mod W.Mod (tensorMod A.Mod A.Mod))))) := by
        apply tensor_ext4_rr
        intro v w a₁ a₂
        let gL : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
          LinMap.comp (tensorMap (LinMap.id (tensorMod W.Mod V.mod.Mod)) A.mul)
            (LinMap.comp (tensorInterchange W.Mod A.Mod V.mod.Mod A.Mod)
              (qH (LinMap.id (tensorMod (tensorMod W.Mod A.Mod) (tensorMod V.mod.Mod A.Mod))) (tmul w a₁)))
        let gR : LinMap (tensorMod V.mod.Mod A.Mod) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
          LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) A.mul)
              (LinMap.comp (tensorAssoc V.mod.Mod A.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap A.Mod V.mod.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv A.Mod V.mod.Mod A.Mod)))))
              (qH (tensorMap (LinMap.id W.Mod) (qH (LinMap.id (tensorMod A.Mod (tensorMod V.mod.Mod A.Mod))) a₁)) w))
        have hg : gL = gR := qJ fun _ _ => rfl
        exact congrArg (fun φ => φ.toFun (V.coact.toFun (V.mod.act.toFun (tmul v a₂)))) hg
      have hs := congrArg (fun φ => LinMap.comp φ
        (LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorMap (LinMap.id W.Mod) A.comul))
          (tensorMap (LinMap.id V.mod.Mod) W.coact))) hwire
      simp only [qA] at hs ⊢
      exact hs
    have hR : LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
        (LinMap.comp (tensorMap (LinMap.id W.Mod) (ydRightRightRHS V.mod V.coact))
          (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                (tensorMap (LinMap.id V.mod.Mod) W.coact))))) =
        LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
          (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                (tensorMap (LinMap.id V.mod.Mod) W.coact))))) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.mul)
            (LinMap.comp (tensorInterchange V.mod.Mod A.Mod W.Mod A.Mod)
              (tensorMap V.coact W.coact))) := by
      unfold ydRightRightRHS
      -- Compare on pure tensor `v ⊗ w` via `V.coact v` and `W.coact w`!
      apply qJ
      intro v w
      -- Use `W.coact_coassoc` on `w`!
      have hcomm : ∀ (x : (tensorMod V.mod.Mod A.Mod).Carrier) (y : (tensorMod W.Mod (tensorMod A.Mod A.Mod)).Carrier),
          (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
              (LinMap.comp (tensorAssoc W.Mod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap (tensorMod V.mod.Mod A.Mod) W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (tensorAssocInv (tensorMod V.mod.Mod A.Mod) W.Mod (tensorMod A.Mod A.Mod)))))).toFun (tmul x y) =
          (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
              (LinMap.comp (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod)
                (tensorMap (LinMap.id (tensorMod V.mod.Mod A.Mod)) (tensorAssocInv W.Mod A.Mod A.Mod))))).toFun (tmul x y) := by
        intro x y
        have hxy : LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
              (LinMap.comp (tensorAssoc W.Mod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap (tensorMod V.mod.Mod A.Mod) W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (tensorAssocInv (tensorMod V.mod.Mod A.Mod) W.Mod (tensorMod A.Mod A.Mod))))) =
            LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
              (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
                (LinMap.comp (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod)
                  (tensorMap (LinMap.id (tensorMod V.mod.Mod A.Mod)) (tensorAssocInv W.Mod A.Mod A.Mod)))) :=
          qZ fun v₀ b w₀ a12 =>
            congrArg (fun φ => φ.toFun a12)
              (qJ (f := qH (qH (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
                  (LinMap.comp (tensorAssoc W.Mod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod))
                    (LinMap.comp (tensorMap (tensorSwap (tensorMod V.mod.Mod A.Mod) W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                      (tensorAssocInv (tensorMod V.mod.Mod A.Mod) W.Mod (tensorMod A.Mod A.Mod)))))) (tmul v₀ b)) w₀)
                (g := qH (qH (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
                  (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
                    (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                      (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
                  (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
                    (LinMap.comp (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod)
                      (tensorMap (LinMap.id (tensorMod V.mod.Mod A.Mod)) (tensorAssocInv W.Mod A.Mod A.Mod))))) (tmul v₀ b)) w₀)
                fun _ _ => rfl)
        exact congrArg (fun φ => φ.toFun (tmul x y)) hxy
      -- Relate LHS to hcomm at `(V.coact v, (id ⊗ A.comul)(W.coact w))` and RHS via `W.coact_coassoc`!
      have hL1 : (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
          (LinMap.comp (tensorMap (LinMap.id W.Mod)
            (LinMap.comp (tensorMap V.mod.act A.mul)
              (LinMap.comp (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod) (tensorMap V.coact A.comul))))
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                  (tensorMap (LinMap.id V.mod.Mod) W.coact)))))).toFun (tmul v w) =
          (LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
              (LinMap.comp (tensorAssoc W.Mod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap (tensorMod V.mod.Mod A.Mod) W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (tensorAssocInv (tensorMod V.mod.Mod A.Mod) W.Mod (tensorMod A.Mod A.Mod)))))).toFun
            (tmul (V.coact.toFun v) ((LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact).toFun w)) := by
        let fL : LinMap (tensorMod W.Mod A.Mod) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
          LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod)
              (LinMap.comp (tensorMap V.mod.act A.mul)
                (LinMap.comp (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod) (tensorMap V.coact A.comul))))
              (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                    (qH (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) v)))))
        let fR : LinMap (tensorMod W.Mod A.Mod) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
          LinMap.comp (tensorAssocInv W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (LinMap.id W.Mod) (LinMap.comp (tensorMap V.mod.act A.mul) (tensorInterchange V.mod.Mod A.Mod A.Mod A.Mod)))
              (LinMap.comp (tensorAssoc W.Mod (tensorMod V.mod.Mod A.Mod) (tensorMod A.Mod A.Mod))
                (LinMap.comp (tensorMap (tensorSwap (tensorMod V.mod.Mod A.Mod) W.Mod) (LinMap.id (tensorMod A.Mod A.Mod)))
                  (LinMap.comp (tensorAssocInv (tensorMod V.mod.Mod A.Mod) W.Mod (tensorMod A.Mod A.Mod))
                    (LinMap.comp (qH (LinMap.id (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod W.Mod (tensorMod A.Mod A.Mod)))) (V.coact.toFun v))
                      (tensorMap (LinMap.id W.Mod) A.comul))))))
        have hf : fL = fR := qJ fun _ _ => rfl
        exact congrArg (fun φ => φ.toFun (W.coact.toFun w)) hf
      have hR1 : (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
          (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
              (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                (tensorMap (LinMap.id V.mod.Mod) W.coact))))) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.mul)
            (LinMap.comp (tensorInterchange V.mod.Mod A.Mod W.Mod A.Mod)
              (tensorMap V.coact W.coact)))).toFun (tmul v w) =
          (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
              (LinMap.comp (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod)
                (tensorMap (LinMap.id (tensorMod V.mod.Mod A.Mod)) (tensorAssocInv W.Mod A.Mod A.Mod))))).toFun
            (tmul (V.coact.toFun v) ((LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact).toFun w)) := by
        have hco : ((LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact)).toFun w) =
            (LinMap.comp (tensorMap W.coact (LinMap.id A.Mod)) W.coact).toFun w := by
          have h0 := congrArg (LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod)) W.coact_coassoc
          rw [← qA (tensorAssocInv W.Mod A.Mod A.Mod) (tensorAssoc W.Mod A.Mod A.Mod),
              qw, qC] at h0
          exact congrArg (fun φ => φ.toFun w) h0
        change _ = (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
          (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
            (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
              (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
          (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
            (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod))).toFun
          (tmul (V.coact.toFun v) ((LinMap.comp (tensorAssocInv W.Mod A.Mod A.Mod) (LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact)).toFun w))
        rw [hco]
        let gL : LinMap (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod W.Mod A.Mod)) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
          LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                  (tensorMap (LinMap.id V.mod.Mod) W.coact))))) (LinMap.id A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod W.Mod)) A.mul)
              (tensorInterchange V.mod.Mod A.Mod W.Mod A.Mod))
        let gR : LinMap (tensorMod (tensorMod V.mod.Mod A.Mod) (tensorMod W.Mod A.Mod)) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
          LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
            (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
              (LinMap.comp (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod)
                (tensorMap (LinMap.id (tensorMod V.mod.Mod A.Mod)) (tensorMap W.coact (LinMap.id A.Mod)))))
        have hg : gL = gR := qZ fun v₀ b w₀ a => by
          let pL : LinMap (tensorMod W.Mod A.Mod) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
            LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv V.mod.Mod W.Mod A.Mod)
                    (qH (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) v₀))))) (LinMap.id A.Mod))
              (qN (LinMap.id (tensorMod (tensorMod W.Mod A.Mod) A.Mod)) (A.mul.toFun (tmul b a)))
          let pR : LinMap (tensorMod W.Mod A.Mod) (tensorMod (tensorMod W.Mod V.mod.Mod) A.Mod) :=
            LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod W.Mod A.Mod)))) (LinMap.id A.Mod))
              (LinMap.comp (tensorMap (LinMap.id (tensorMod V.mod.Mod (tensorMod W.Mod A.Mod))) A.mul)
                (LinMap.comp (tensorInterchange V.mod.Mod A.Mod (tensorMod W.Mod A.Mod) A.Mod)
                  (qH (tensorMap (LinMap.id (tensorMod V.mod.Mod A.Mod)) (qN (LinMap.id (tensorMod (tensorMod W.Mod A.Mod) A.Mod)) a)) (tmul v₀ b))))
          have hp : pL = pR := qJ fun _ _ => rfl
          exact congrArg (fun φ => φ.toFun (W.coact.toFun w₀)) hp
        exact congrArg (fun φ => φ.toFun (tmul (V.coact.toFun v) (W.coact.toFun w))) hg
      exact hL1.trans ((hcomm (V.coact.toFun v) ((LinMap.comp (tensorMap (LinMap.id W.Mod) A.comul) W.coact).toFun w)).trans hR1.symm)
    rw [hL, V.yd_compat, hR]
  halfBraid_nat {W₁ W₂} f := by
    unfold halfBraidOfYDRightRightComod
    dsimp only [YDRightRight.toRightComod]
    simp only [qA]
    rw [qB, qC, f.map_coact]
    have hsp1 : tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) W₁.coact) =
        LinMap.comp (tensorMap (LinMap.id V.mod.Mod) (tensorMap f.toLin (LinMap.id A.Mod)))
          (tensorMap (LinMap.id V.mod.Mod) W₁.coact) := by
      rw [qB, qC]
    rw [hsp1]
    rw [← qA (tensorAssocInv V.mod.Mod W₂.Mod A.Mod),
        zT (LinMap.id V.mod.Mod) f.toLin (LinMap.id A.Mod),
        qA,
        ← qA (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod)),
        qB, qC, qv]
    have hsp2 : tensorMap (LinMap.comp (tensorMap f.toLin (LinMap.id V.mod.Mod)) (tensorSwap V.mod.Mod W₁.Mod)) (LinMap.id A.Mod) =
        LinMap.comp (tensorMap (tensorMap f.toLin (LinMap.id V.mod.Mod)) (LinMap.id A.Mod))
          (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod)) := by
      rw [qB, qC]
    rw [hsp2]
    simp only [qA]
    rw [← qA (tensorAssoc W₂.Mod V.mod.Mod A.Mod),
        zD f.toLin (LinMap.id V.mod.Mod) (LinMap.id A.Mod),
        qA,
        ← qA (tensorMap (LinMap.id W₂.Mod) V.mod.act),
        qB, qC]
    have hsp3 : tensorMap f.toLin (LinMap.comp V.mod.act (tensorMap (LinMap.id V.mod.Mod) (LinMap.id A.Mod))) =
        LinMap.comp (tensorMap f.toLin (LinMap.id V.mod.Mod)) (tensorMap (LinMap.id W₁.Mod) V.mod.act) := by
      rw [qQ, qE, qB, qE, qC]
    rw [hsp3]
    simp only [qA]
  halfBraid_unit := by
    unfold halfBraidOfYDRightRightComod
    dsimp only [YDRightRight.toRightComod, RightComod.unit, trivRightCoact]
    exact qJ fun v r => by
      change tmul r (V.mod.act.toFun (tmul v (A.unit.toFun k.one))) = tmul r v
      have hv : V.mod.act.toFun (tmul v (A.unit.toFun k.one)) = v :=
        congrArg (fun φ => φ.toFun v) V.mod.act_unit
      rw [hv]
  halfBraid_hex W₁ W₂ _ _ := by
    unfold halfBraidOfYDRightRightComod
    dsimp only [YDRightRight.toRightComod]
    unfold diagRightCoact
    apply qT
    intro v w₁ w₂
    have hcomm : ∀ (x : (tensorMod W₁.Mod A.Mod).Carrier) (y : (tensorMod W₂.Mod A.Mod).Carrier),
        (LinMap.comp (tensorAssoc W₁.Mod W₂.Mod V.mod.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.mod.act)
            (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod (tensorMod W₁.Mod W₂.Mod)) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W₁.Mod W₂.Mod) A.Mod)
                  (LinMap.comp (qH (LinMap.id (tensorMod V.mod.Mod (tensorMod (tensorMod W₁.Mod W₂.Mod) A.Mod))) v)
                    (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
                      (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod)))))))).toFun (tmul x y) =
        (LinMap.comp (tensorMap (LinMap.id W₁.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W₂.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W₂.Mod A.Mod)))))
          (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod (tensorMod W₂.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod W₁.Mod A.Mod)))) (LinMap.id (tensorMod W₂.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))
                (qH (LinMap.id (tensorMod V.mod.Mod (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod)))) v))))).toFun (tmul x y) := by
      intro x y
      have hxy : LinMap.comp (tensorAssoc W₁.Mod W₂.Mod V.mod.Mod)
          (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) V.mod.act)
            (LinMap.comp (tensorAssoc (tensorMod W₁.Mod W₂.Mod) V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod (tensorMod W₁.Mod W₂.Mod)) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W₁.Mod W₂.Mod) A.Mod)
                  (LinMap.comp (qH (LinMap.id (tensorMod V.mod.Mod (tensorMod (tensorMod W₁.Mod W₂.Mod) A.Mod))) v)
                    (LinMap.comp (tensorMap (LinMap.id (tensorMod W₁.Mod W₂.Mod)) A.mul)
                      (tensorInterchange W₁.Mod A.Mod W₂.Mod A.Mod))))))) =
          LinMap.comp (tensorMap (LinMap.id W₁.Mod)
            (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W₂.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod W₂.Mod A.Mod)))))
            (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod (tensorMod W₂.Mod A.Mod))
              (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.mod.act)
                (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod A.Mod)
                  (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod))
                    (tensorAssocInv V.mod.Mod W₁.Mod A.Mod)))) (LinMap.id (tensorMod W₂.Mod A.Mod)))
                (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))
                  (qH (LinMap.id (tensorMod V.mod.Mod (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod)))) v)))) :=
        qZ fun x₁ a₁ x₂ a₂ => by
          change tmul x₁ (tmul x₂ (V.mod.act.toFun (tmul v (A.mul.toFun (tmul a₁ a₂))))) =
            tmul x₁ (tmul x₂ (V.mod.act.toFun (tmul (V.mod.act.toFun (tmul v a₁)) a₂)))
          have hv := congrArg (fun φ => φ.toFun (tmul (tmul v a₁) a₂)) V.mod.act_assoc
          exact congrArg (fun u => tmul x₁ (tmul x₂ u)) hv.symm
      exact congrArg (fun φ => φ.toFun (tmul x y)) hxy
    have hR1 : (LinMap.comp (tensorMap (LinMap.id W₁.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W₂.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W₂.Mod A.Mod)))))
          (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod (tensorMod W₂.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod W₁.Mod A.Mod)))) (LinMap.id (tensorMod W₂.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))
                (qH (LinMap.id (tensorMod V.mod.Mod (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod)))) v))))).toFun
          (tmul (W₁.coact.toFun w₁) (W₂.coact.toFun w₂)) =
        (LinMap.comp (tensorMap (LinMap.id W₁.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W₂.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod W₂.Mod A.Mod) (tensorMap (LinMap.id V.mod.Mod) W₂.coact))))))
          (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod W₂.Mod)
            (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv V.mod.Mod W₁.Mod A.Mod) (tensorMap (LinMap.id V.mod.Mod) W₁.coact))))) (LinMap.id W₂.Mod))
              (tensorAssocInv V.mod.Mod W₁.Mod W₂.Mod)))).toFun (tmul v (tmul w₁ w₂)) := by
      let pL : LinMap (tensorMod W₁.Mod A.Mod) (tensorMod W₁.Mod (tensorMod W₂.Mod V.mod.Mod)) :=
        LinMap.comp (tensorMap (LinMap.id W₁.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W₂.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod))
                (tensorAssocInv V.mod.Mod W₂.Mod A.Mod)))))
          (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod (tensorMod W₂.Mod A.Mod))
            (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod W₁.Mod A.Mod)))) (LinMap.id (tensorMod W₂.Mod A.Mod)))
              (LinMap.comp (tensorAssocInv V.mod.Mod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))
                (LinMap.comp (qH (LinMap.id (tensorMod V.mod.Mod (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod)))) v)
                  (qN (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) (tensorMod W₂.Mod A.Mod))) (W₂.coact.toFun w₂))))))
      let pR : LinMap (tensorMod W₁.Mod A.Mod) (tensorMod W₁.Mod (tensorMod W₂.Mod V.mod.Mod)) :=
        LinMap.comp (tensorMap (LinMap.id W₁.Mod)
          (LinMap.comp (tensorMap (LinMap.id W₂.Mod) V.mod.act)
            (LinMap.comp (tensorAssoc W₂.Mod V.mod.Mod A.Mod)
              (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₂.Mod) (LinMap.id A.Mod))
                (LinMap.comp (tensorAssocInv V.mod.Mod W₂.Mod A.Mod) (tensorMap (LinMap.id V.mod.Mod) W₂.coact))))))
          (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod W₂.Mod)
            (LinMap.comp (tensorMap (LinMap.comp (tensorMap (LinMap.id W₁.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc W₁.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod W₁.Mod) (LinMap.id A.Mod))
                  (LinMap.comp (tensorAssocInv V.mod.Mod W₁.Mod A.Mod)
                    (qH (LinMap.id (tensorMod V.mod.Mod (tensorMod W₁.Mod A.Mod))) v))))) (LinMap.id W₂.Mod))
              (qN (LinMap.id (tensorMod (tensorMod W₁.Mod A.Mod) W₂.Mod)) w₂)))
      have hp : pL = pR := qJ fun _ _ => rfl
      exact congrArg (fun φ => φ.toFun (W₁.coact.toFun w₁)) hp
    exact (hcomm (W₁.coact.toFun w₁) (W₂.coact.toFun w₂)).trans hR1

lemma part3b_ZComodRight_equiv (k : CRing) (A : HopfAlgebra k) (B : BijectiveAntipode A) :
    ∃ (toYDComod : RightDrinfeldComod A.toBialgebra → YDRightRight A.toBialgebra)
      (ofYDComod : YDRightRight A.toBialgebra → RightDrinfeldComod A.toBialgebra),
      (∀ Z, ∃ h : (toYDComod Z).toRightComod = Z.obj,
        (congrArg RightComod.Mod h) ▸ (toYDComod Z).mod.act = extractRightAct Z) ∧
      (∀ V, ∃ h : (ofYDComod V).obj = V.toRightComod,
        ∀ W, (@Eq.trans (KMod k) (ofYDComod V).obj.Mod V.toRightComod.Mod V.mod.Mod (congrArg RightComod.Mod h) rfl) ▸
          ((ofYDComod V).halfBraid W).toLin = halfBraidOfYDRightRightComod V W) ∧
      (∀ Z, ofYDComod (toYDComod Z) = Z) ∧
      (∀ V, toYDComod (ofYDComod V) = V) ∧
      (∀ Z₁ Z₂ (f : RightComodHom Z₁.obj Z₂.obj),
        IsZComodRightHom Z₁ Z₂ f ↔
          LinMap.comp f.toLin (extractRightAct Z₁) =
            LinMap.comp (extractRightAct Z₂) (tensorMap f.toLin (LinMap.id A.Mod))) := by
  refine ⟨toYDRightRightOfComod, zq B, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z; exact ⟨rfl, rfl⟩
  · intro V; exact ⟨rfl, fun _ => rfl⟩
  · intro Z
    exact rightDrinfeldComod_ext rfl fun W => (qu Z W).symm
  · intro V
    have hact : extractRightAct (zq B V) = V.mod.act := by
      unfold extractRightAct zq halfBraidOfYDRightRightComod
      dsimp only [YDRightRight.toRightComod, RightComod.regular]
      have hwire : LinMap.comp (tensorLid V.mod.Mod)
          (LinMap.comp (tensorMap A.counit (LinMap.id V.mod.Mod))
            (LinMap.comp (tensorMap (LinMap.id A.Mod) V.mod.act)
              (LinMap.comp (tensorAssoc A.Mod V.mod.Mod A.Mod)
                (LinMap.comp (tensorMap (tensorSwap V.mod.Mod A.Mod) (LinMap.id A.Mod))
                  (tensorAssocInv V.mod.Mod A.Mod A.Mod))))) =
          LinMap.comp V.mod.act (tensorMap (LinMap.id V.mod.Mod) (LinMap.comp (tensorLid A.Mod) (tensorMap A.counit (LinMap.id A.Mod)))) :=
        qT fun v a₁ a₂ => by
          let e1 : k.Carrier := A.counit.toFun a₁
          change V.mod.Mod.smul e1 (V.mod.act.toFun (tmul v a₂)) = V.mod.act.toFun (tmul v (A.Mod.smul e1 a₂))
          rw [qG, V.mod.act.map_smul]
      have hs := congrArg (fun φ => LinMap.comp φ (tensorMap (LinMap.id V.mod.Mod) A.comul)) hwire
      simp only [qA] at hs ⊢
      rw [hs, qB, qC, qA, A.counit_left, qQ, qE]
    have hext : ∀ {M : KMod k} {act₁ act₂ : LinMap (tensorMod M A.Mod) M}
        {ha₁ ha₂ hu₁ hu₂} {c : LinMap M (tensorMod M A.Mod)} {hc1₁ hc1₂ hc2₁ hc2₂ hy₁ hy₂},
        act₁ = act₂ →
        (⟨⟨M, act₁, ha₁, hu₁⟩, c, hc1₁, hc2₁, hy₁⟩ : YDRightRight A.toBialgebra) =
          ⟨⟨M, act₂, ha₂, hu₂⟩, c, hc1₂, hc2₂, hy₂⟩ := by
      intro M act₁ act₂ ha₁ ha₂ hu₁ hu₂ c hc1₁ hc1₂ hc2₁ hc2₂ hy₁ hy₂ h
      subst h
      rfl
    cases V with
    | mk m c hc1 hc2 hy =>
      cases m with
      | mk M act ha hu =>
        exact hext hact
  · intro Z₁ Z₂ f
    constructor
    · intro h
      have hreg := h (RightComod.regular A.toBialgebra)
      unfold extractRightAct
      have hpost := congrArg (LinMap.comp (LinMap.comp (tensorLid Z₂.obj.Mod) (tensorMap A.counit (LinMap.id Z₂.obj.Mod)))) hreg
      have hL : LinMap.comp (LinMap.comp (tensorLid Z₂.obj.Mod) (tensorMap A.counit (LinMap.id Z₂.obj.Mod)))
          (tensorMap (LinMap.id A.Mod) f.toLin) =
          LinMap.comp f.toLin (LinMap.comp (tensorLid Z₁.obj.Mod) (tensorMap A.counit (LinMap.id Z₁.obj.Mod))) :=
        qJ fun a v => (f.toLin.map_smul (A.counit.toFun a) v).symm
      dsimp only [RightComod.regular] at hpost
      rw [← qA, hL] at hpost
      exact hpost
    · intro hact W
      rw [qu Z₁ W, qu Z₂ W]
      simp only [qA]
      have h1 : LinMap.comp (tensorMap (LinMap.id Z₂.obj.Mod) W.coact) (tensorMap f.toLin (LinMap.id W.Mod)) =
          LinMap.comp (tensorMap f.toLin (LinMap.id (tensorMod W.Mod A.Mod))) (tensorMap (LinMap.id Z₁.obj.Mod) W.coact) := by
        rw [qB, qB, qC, qE, qE, qC]
      rw [h1, ← qA (tensorAssocInv Z₂.obj.Mod W.Mod A.Mod),
          ← qQ W.Mod A.Mod,
          zT f.toLin (LinMap.id W.Mod) (LinMap.id A.Mod),
          qA,
          ← qA (tensorMap (tensorSwap Z₂.obj.Mod W.Mod) (LinMap.id A.Mod)),
          qB, qC, qv]
      have hsp1 : tensorMap (LinMap.comp (tensorMap (LinMap.id W.Mod) f.toLin) (tensorSwap Z₁.obj.Mod W.Mod)) (LinMap.id A.Mod) =
          LinMap.comp (tensorMap (tensorMap (LinMap.id W.Mod) f.toLin) (LinMap.id A.Mod))
            (tensorMap (tensorSwap Z₁.obj.Mod W.Mod) (LinMap.id A.Mod)) := by
        rw [qB, qC]
      rw [hsp1]
      simp only [qA]
      rw [← qA (tensorAssoc W.Mod Z₂.obj.Mod A.Mod),
          zD (LinMap.id W.Mod) f.toLin (LinMap.id A.Mod),
          qA,
          ← qA (tensorMap (LinMap.id W.Mod) (extractRightAct Z₂)),
          qB, qC, ← hact]
      have hsp2 : tensorMap (LinMap.id W.Mod) (LinMap.comp f.toLin (extractRightAct Z₁)) =
          LinMap.comp (tensorMap (LinMap.id W.Mod) f.toLin) (tensorMap (LinMap.id W.Mod) (extractRightAct Z₁)) := by
        rw [qB, qC]
      rw [hsp2]
      simp only [qA]

lemma part3_bijectiveAntipode_equiv (k : CRing) (A : HopfAlgebra k) (B : BijectiveAntipode A) :
    ∃ (toYDMod : LeftDrinfeldMod A.toBialgebra → YDRightRight A.toBialgebra)
      (ofYDMod : YDRightRight A.toBialgebra → LeftDrinfeldMod A.toBialgebra)
      (toYDComod : RightDrinfeldComod A.toBialgebra → YDRightRight A.toBialgebra)
      (ofYDComod : YDRightRight A.toBialgebra → RightDrinfeldComod A.toBialgebra),
      (∀ Z, ∃ h : (toYDMod Z).mod = Z.obj,
        h ▸ (toYDMod Z).coact = extractRightCoact Z) ∧
      (∀ V, ∃ h : (ofYDMod V).obj = V.mod,
        ∀ W, h ▸ ((ofYDMod V).halfBraid W).toLin = halfBraidOfYDRightRightMod V W) ∧
      (∀ Z, ofYDMod (toYDMod Z) = Z) ∧
      (∀ V, toYDMod (ofYDMod V) = V) ∧
      (∀ Z₁ Z₂ (f : RightModHom Z₁.obj Z₂.obj),
        IsZModLeftHom Z₁ Z₂ f ↔
          LinMap.comp (extractRightCoact Z₂) f.toLin =
            LinMap.comp (tensorMap f.toLin (LinMap.id A.Mod)) (extractRightCoact Z₁)) ∧
      (∀ Z, ∃ h : (toYDComod Z).toRightComod = Z.obj,
        (congrArg RightComod.Mod h) ▸ (toYDComod Z).mod.act = extractRightAct Z) ∧
      (∀ V, ∃ h : (ofYDComod V).obj = V.toRightComod,
        ∀ W, (@Eq.trans (KMod k) (ofYDComod V).obj.Mod V.toRightComod.Mod V.mod.Mod (congrArg RightComod.Mod h) rfl) ▸
          ((ofYDComod V).halfBraid W).toLin = halfBraidOfYDRightRightComod V W) ∧
      (∀ Z, ofYDComod (toYDComod Z) = Z) ∧
      (∀ V, toYDComod (ofYDComod V) = V) ∧
      (∀ Z₁ Z₂ (f : RightComodHom Z₁.obj Z₂.obj),
        IsZComodRightHom Z₁ Z₂ f ↔
          LinMap.comp f.toLin (extractRightAct Z₁) =
            LinMap.comp (extractRightAct Z₂) (tensorMap f.toLin (LinMap.id A.Mod))) ∧
      (∀ (V U : YDRightRight A.toBialgebra),
        halfBraidOfYDRightRightMod U V.mod =
          halfBraidOfYDRightRightComod V U.toRightComod) := by
  obtain ⟨toM, ofM, hm1, hm2, hm3, hm4, hm5⟩ := part3a_ZModLeft_equiv k A B
  obtain ⟨toC, ofC, hc1, hc2, hc3, hc4, hc5⟩ := part3b_ZComodRight_equiv k A B
  exact ⟨toM, ofM, toC, ofC, hm1, hm2, hm3, hm4, hm5, hc1, hc2, hc3, hc4, hc5, fun _ _ => rfl⟩

-- ============================================================================
-- Section 6: Infinite-Dimensional Witnesses (Z[Z], Z[N]) & Main Theorem

lemma zd {a b : Int} (h : a = b) : (a == b) = true := by
  subst h
  change decide (a = a) = true
  exact decide_eq_true rfl

lemma zQ {a b : Int} (h : a ≠ b) : (a == b) = false := by
  change decide (a = b) = false
  exact decide_eq_false h

lemma int_bne_eq_false {a b : Int} (h : a = b) : (a != b) = false := by
  change (!(a == b)) = false
  rw [zd h]
  rfl

lemma int_bne_eq_true {a b : Int} (h : a ≠ b) : (a != b) = true := by
  change (!(a == b)) = true
  rw [zQ h]
  rfl

lemma zt {a b : Nat} (h : a = b) : (a == b) = true := by
  subst h
  change decide (a = a) = true
  exact decide_eq_true rfl

lemma zO {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  change decide (a = b) = false
  exact decide_eq_false h

lemma nat_bne_eq_false {a b : Nat} (h : a = b) : (a != b) = false := by
  change (!(a == b)) = false
  rw [zt h]
  rfl

lemma nat_bne_eq_true {a b : Nat} (h : a ≠ b) : (a != b) = true := by
  change (!(a == b)) = true
  rw [zO h]
  rfl

-- ============================================================================

lemma qs (l : List (Int × Int)) (n init : Int) :
    l.foldl (fun acc p => if p.1 == n then acc + p.2 else acc) init =
      init + laurentEval l n := by
  induction l generalizing init with
  | nil =>
    unfold laurentEval
    exact (Int.add_zero init).symm
  | cons p t ih =>
    unfold laurentEval
    dsimp only [List.foldl]
    rcases Decidable.em ((p.1 == n) = true) with h | h
    · simp only [h, ite_true]
      rw [ih (init + p.2), ih (0 + p.2), Int.zero_add, Int.add_assoc]
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [ih init]
      rfl

lemma zU (l₁ l₂ : List (Int × Int)) (n : Int) :
    laurentEval (l₁ ++ l₂) n = laurentEval l₁ n + laurentEval l₂ n := by
  unfold laurentEval
  rw [List.foldl_append, qs]
  rfl

lemma laurentEval_neg (l : List (Int × Int)) (n : Int) :
    laurentEval (l.map fun p => (p.1, -p.2)) n = -(laurentEval l n) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    unfold laurentEval
    dsimp only [List.map, List.foldl]
    rcases Decidable.em ((p.1 == n) = true) with h | h
    · simp only [h, ite_true]
      rw [qs, qs, Int.zero_add, Int.zero_add, ih]
      exact Int.neg_add.symm
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih

lemma laurentEval_smul (r : Int) (l : List (Int × Int)) (n : Int) :
    laurentEval (l.map fun p => (p.1, r * p.2)) n = r * laurentEval l n := by
  induction l with
  | nil => exact (Int.mul_zero r).symm
  | cons p t ih =>
    unfold laurentEval
    dsimp only [List.map, List.foldl]
    rcases Decidable.em ((p.1 == n) = true) with h | h
    · simp only [h, ite_true]
      rw [qs, qs, Int.zero_add, Int.zero_add, ih]
      exact (Int.mul_add r p.2 (laurentEval t n)).symm
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih

def qU (x : IntLaurent) (n : Int) : Int :=
  Quot.lift (fun l => laurentEval l n) (fun _ _ h => h n) x

lemma zI {x y : IntLaurent} (h : ∀ n, qU x n = qU y n) :
    x = y := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ => exact Quot.sound h

def intLaurentAdd : IntLaurent → IntLaurent → IntLaurent :=
  Quot.lift₂ (fun l₁ l₂ => Quot.mk LaurentRel (l₁ ++ l₂))
    (fun _ _ _ h => Quot.sound fun n => by rw [zU, zU, h n])
    (fun _ _ _ h => Quot.sound fun n => by rw [zU, zU, h n])

def intLaurentNeg : IntLaurent → IntLaurent :=
  Quot.lift (fun l => Quot.mk LaurentRel (l.map fun p => (p.1, -p.2)))
    (fun _ _ h => Quot.sound fun n => by rw [laurentEval_neg, laurentEval_neg, h n])

def intLaurentSmul (r : Int) : IntLaurent → IntLaurent :=
  Quot.lift (fun l => Quot.mk LaurentRel (l.map fun p => (p.1, r * p.2)))
    (fun _ _ h => Quot.sound fun n => by rw [laurentEval_smul, laurentEval_smul, h n])

lemma zk (n : Int) : qU (Quot.mk LaurentRel []) n = 0 := rfl

lemma qb (x y : IntLaurent) (n : Int) :
    qU (intLaurentAdd x y) n = qU x n + qU y n := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ => exact zU l₁ l₂ n

lemma laurentCoeff_neg (x : IntLaurent) (n : Int) :
    qU (intLaurentNeg x) n = -(qU x n) := by
  induction x using Quot.ind with
  | _ l => exact laurentEval_neg l n

lemma qa (r : Int) (x : IntLaurent) (n : Int) :
    qU (intLaurentSmul r x) n = r * qU x n := by
  induction x using Quot.ind with
  | _ l => exact laurentEval_smul r l n

lemma zP (m n : Int) :
    qU (laurentBasis m) n = if m == n then 1 else 0 := by
  change (if m == n then 0 + 1 else 0) = if m == n then 1 else 0
  rcases Decidable.em ((m == n) = true) with h | h
  · simp [h]
  · simp [h]


abbrev qD : KMod intCRing where
  Carrier := IntLaurent
  zero := Quot.mk LaurentRel []
  add := intLaurentAdd
  neg := intLaurentNeg
  smul := intLaurentSmul
  add_assoc x y z := zI fun n => by
    erw [qb, qb, qb, qb]
    exact Int.add_assoc _ _ _
  zero_add x := zI fun n => by
    erw [qb, zk]
    exact Int.zero_add _
  add_left_neg x := zI fun n => by
    erw [qb, laurentCoeff_neg, zk]
    exact Int.add_left_neg _
  add_comm x y := zI fun n => by
    erw [qb, qb]
    exact Int.add_comm _ _
  one_smul x := zI fun n => by
    erw [qa]
    exact Int.one_mul _
  mul_smul r s x := zI fun n => by
    erw [qa, qa, qa]
    exact Int.mul_assoc _ _ _
  smul_add r x y := zI fun n => by
    erw [qa, qb, qb, qa, qa]
    exact Int.mul_add _ _ _
  add_smul r s x := zI fun n => by
    erw [qa, qb, qa, qa]
    exact Int.add_mul _ _ _

def qg {M : KMod intCRing} (f : Int → M.Carrier) : List (Int × Int) → M.Carrier
  | [] => M.zero
  | (k, c) :: t => M.add (M.smul c (f k)) (qg f t)

lemma laurentEvalMod_append {M : KMod intCRing} (f : Int → M.Carrier)
    (l₁ l₂ : List (Int × Int)) :
    qg f (l₁ ++ l₂) = M.add (qg f l₁) (qg f l₂) := by
  induction l₁ with
  | nil => exact (M.zero_add _).symm
  | cons p t ih =>
    dsimp only [List.cons_append, qg]
    rw [ih, M.add_assoc]

lemma laurentEvalMod_smul {M : KMod intCRing} (f : Int → M.Carrier) (r : Int)
    (l : List (Int × Int)) :
    qg f (l.map fun p => (p.1, r * p.2)) = M.smul r (qg f l) := by
  induction l with
  | nil => exact (zm M r).symm
  | cons p t ih =>
    dsimp only [List.map, qg]
    rw [ih]
    erw [M.smul_add, M.mul_smul]

def zM (a : Int) (l : List (Int × Int)) : List (Int × Int) :=
  l.filter (fun p => p.1 != a)

lemma zR (p : Int × Int) (t : List (Int × Int)) (n : Int) :
    laurentEval (p :: t) n = (if p.1 == n then p.2 else 0) + laurentEval t n := by
  unfold laurentEval
  dsimp only [List.foldl]
  rcases Decidable.em ((p.1 == n) = true) with h | h
  · simp only [h, ite_true]
    rw [qs, Int.zero_add]
    rfl
  · simp only [h, Bool.false_eq_true, ite_false]
    exact (Int.zero_add _).symm

lemma zW (a n : Int) (l : List (Int × Int)) :
    laurentEval (zM a l) n = if n == a then 0 else laurentEval l n := by
  induction l with
  | nil =>
    cases h : (n == a) <;> rfl
  | cons p t ih =>
    unfold zM at ih ⊢
    dsimp only [List.filter]
    rcases Decidable.em (p.1 = a) with hpa | hpa
    · have hne : (p.1 != a) = false := int_bne_eq_false hpa
      rw [hne]; dsimp only
      rw [ih, zR]
      rcases Decidable.em (n = a) with hna | hna
      · subst hna; rw [zd rfl]; rfl
      · have hna_b : (n == a) = false := zQ hna
        have hpn_b : (p.1 == n) = false := zQ (fun h => hna (h.symm.trans hpa))
        rw [hna_b, hpn_b]
        exact (Int.zero_add _).symm
    · have hne : (p.1 != a) = true := int_bne_eq_true hpa
      rw [hne]; dsimp only
      rw [zR, zR, ih]
      rcases Decidable.em (n = a) with hna | hna
      · subst hna
        have hpn_b : (p.1 == n) = false := zQ hpa
        rw [hpn_b, zd rfl]
        rfl
      · have hna_b : (n == a) = false := zQ hna
        rw [hna_b]
        rfl

lemma zX {M : KMod intCRing} (f : Int → M.Carrier)
    (a : Int) (l : List (Int × Int)) :
    qg f l = M.add (M.smul (laurentEval l a) (f a)) (qg f (zM a l)) := by
  induction l with
  | nil =>
    change M.zero = M.add (M.smul (0 : Int) (f a)) M.zero
    have hz : M.smul (0 : Int) (f a) = M.zero := by
      have h0 := M.add_smul (0 : Int) (0 : Int) (f a)
      change M.smul ((0 : Int) + (0 : Int)) (f a) = M.add (M.smul (0 : Int) (f a)) (M.smul (0 : Int) (f a)) at h0
      rw [Int.add_zero] at h0
      have h1 := congrArg (M.add (M.neg (M.smul (0 : Int) (f a)))) h0
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm
    rw [hz, M.zero_add]
  | cons p t ih =>
    unfold zM at ih ⊢
    dsimp only [qg, List.filter]
    rw [zR]
    rcases Decidable.em (p.1 = a) with hpa | hpa
    · have hbeq : (p.1 == a) = true := zd hpa
      have hbne : (p.1 != a) = false := int_bne_eq_false hpa
      rw [hbeq, hbne]; dsimp only
      erw [M.add_smul, M.add_assoc, ← ih, hpa]; rfl
    · have hbeq : (p.1 == a) = false := zQ hpa
      have hbne : (p.1 != a) = true := int_bne_eq_true hpa
      rw [hbeq, hbne]; dsimp only [qg]
      erw [Int.zero_add, ih, ← M.add_assoc, M.add_comm (M.smul p.2 (f p.1)), M.add_assoc]

lemma laurentFilterNe_length_le (a : Int) (l : List (Int × Int)) :
    (zM a l).length ≤ l.length :=
  List.length_filter_le _ _

lemma zp (a c : Int) (t : List (Int × Int)) :
    (zM a ((a, c) :: t)).length < ((a, c) :: t).length := by
  unfold zM
  dsimp only [List.filter]
  have hb : (a != a) = false := int_bne_eq_false rfl
  rw [hb]; dsimp only
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

lemma zZ {M : KMod intCRing} (f : Int → M.Carrier) :
    ∀ (k : Nat) (l₁ l₂ : List (Int × Int)), l₁.length + l₂.length ≤ k →
      LaurentRel l₁ l₂ → qg f l₁ = qg f l₂
  | 0, l₁, l₂, hlen, _ => by
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons _ _ => simp at hlen
  | k + 1, [], [], _, _ => rfl
  | k + 1, (a, c) :: t₁, l₂, hlen, hrel => by
    rw [zX f a ((a, c) :: t₁), zX f a l₂, hrel a]
    congr 1
    apply zZ f k
    · have h1 := zp a c t₁
      have h2 := laurentFilterNe_length_le a l₂
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le h1 h2) hlen)
    · intro n
      rw [zW, zW]
      rcases Decidable.em ((n == a) = true) with h | h
      · simp [h]
      · simp [h, hrel n]
  | k + 1, [], (a, c) :: t₂, hlen, hrel => by
    rw [zX f a [], zX f a ((a, c) :: t₂), hrel a]
    congr 1
    apply zZ f k
    · have h1 := zp a c t₂
      have h0 : (zM a []).length = 0 := rfl
      rw [h0, Nat.zero_add]
      have hlen' : ((a, c) :: t₂).length ≤ k + 1 := by
        simpa [List.length] using hlen
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h1 hlen')
    · intro n
      rw [zW, zW]
      rcases Decidable.em ((n == a) = true) with h | h
      · simp [h]
      · simp [h, hrel n]

def qP {M : KMod intCRing} (f : Int → M.Carrier) : LinMap qD M where
  toFun := Quot.lift (qg f)
    (fun l₁ l₂ h => zZ f (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) h)
  map_add x y := by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ => exact laurentEvalMod_append f l₁ l₂
  map_smul r x := by
    induction x using Quot.ind with
    | _ l => exact laurentEvalMod_smul f r l

lemma qK {M : KMod intCRing} (f : Int → M.Carrier) (n : Int) :
    (qP (M := M) f).toFun (laurentBasis n) = f n := by
  change M.add (M.smul intCRing.one (f n)) M.zero = f n
  rw [M.one_smul, kmod_add_zero]

lemma qS {M : KMod intCRing} {f g : LinMap qD M}
    (h : ∀ n : Int, f.toFun (laurentBasis n) = g.toFun (laurentBasis n)) :
    f = g := by
  apply qV
  intro x
  induction x using Quot.ind with
  | _ l =>
  induction l with
  | nil =>
    change f.toFun qD.zero = g.toFun qD.zero
    rw [qn, qn]
  | cons p t ih =>
    let qt : IntLaurent := Quot.mk LaurentRel t
    have hsplit : (Quot.mk LaurentRel (p :: t) : IntLaurent) =
        qD.add (qD.smul p.2 (laurentBasis p.1)) qt :=
      zI fun n => by
        change laurentEval (p :: t) n = qU (intLaurentAdd (intLaurentSmul p.2 (laurentBasis p.1)) qt) n
        rw [qb, qa, zP]
        change laurentEval (p :: t) n = p.2 * (if p.1 == n then 1 else 0) + laurentEval t n
        rw [zR]
        rcases Decidable.em ((p.1 == n) = true) with hpn | hpn
        · rw [hpn]; simp
        · have hpn' : (p.1 == n) = false := by
            cases h0 : (p.1 == n)
            · rfl
            · exact absurd h0 hpn
          rw [hpn']; simp
    erw [hsplit, f.map_add, g.map_add, f.map_smul, g.map_smul, h p.1, ih]

def qM : LinMap (tensorMod qD qD) qD :=
  tensorLift
    (fun x y => (qP (M := qD) (fun m => (qP (M := qD) (fun n => laurentBasis (m + n))).toFun y)).toFun x)
    (fun x₁ x₂ y => (qP (M := qD) _).map_add x₁ x₂)
    (fun x y₁ y₂ => by
      have h : qP (M := qD) (fun m => (qP (M := qD) (fun n => laurentBasis (m + n))).toFun (qD.add y₁ y₂)) =
          { toFun := fun z => qD.add
              ((qP (M := qD) (fun m => (qP (M := qD) (fun n => laurentBasis (m + n))).toFun y₁)).toFun z)
              ((qP (M := qD) (fun m => (qP (M := qD) (fun n => laurentBasis (m + n))).toFun y₂)).toFun z)
            map_add := fun a b => by
              rw [(qP (M := qD) _).map_add, (qP (M := qD) _).map_add]
              rw [qD.add_assoc, qD.add_assoc]
              congr 1
              rw [← qD.add_assoc, qD.add_comm ((qP (M := qD) _).toFun b), qD.add_assoc]
            map_smul := fun r a => by
              rw [(qP (M := qD) _).map_smul, (qP (M := qD) _).map_smul, qD.smul_add] } :=
        qS fun m => by
          dsimp only
          erw [qK, qK, qK, (qP (M := qD) _).map_add]
      exact congrArg (fun φ => φ.toFun x) h)
    (fun r x y => (qP (M := qD) _).map_smul r x)
    (fun r x y => by
      have h : qP (M := qD) (fun m => (qP (M := qD) (fun n => laurentBasis (m + n))).toFun (qD.smul r y)) =
          { toFun := fun z => qD.smul r
              ((qP (M := qD) (fun m => (qP (M := qD) (fun n => laurentBasis (m + n))).toFun y)).toFun z)
            map_add := fun a b => by rw [(qP (M := qD) _).map_add, qD.smul_add]
            map_smul := fun s a => by
              rw [(qP (M := qD) _).map_smul, ← qD.mul_smul, ← qD.mul_smul]
              rw [intCRing.mul_comm r s] } :=
        qS fun m => by
          dsimp only
          erw [qK, qK, (qP (M := qD) _).map_smul]
      exact congrArg (fun φ => φ.toFun x) h)
    (fun y => qn _)
    (fun x => by
      have h : qP (M := qD) (fun m => (qP (M := qD) (fun n => laurentBasis (m + n))).toFun qD.zero) =
          { toFun := fun _ => qD.zero
            map_add := fun _ _ => (qD.zero_add _).symm
            map_smul := fun r _ => (zm qD r).symm } :=
        qS fun m => by
          erw [qK, qn]
      exact congrArg (fun φ => φ.toFun x) h)

lemma qR (m n : Int) :
    qM.toFun (tmul (laurentBasis m) (laurentBasis n)) = laurentBasis (m + n) := by
  change (qP (M := qD) (fun m' => (qP (M := qD) (fun n' => laurentBasis (m' + n'))).toFun (laurentBasis n))).toFun (laurentBasis m) = _
  rw [qK, qK]

def intLaurentUnit : LinMap (KMod.self intCRing) qD where
  toFun r := qD.smul r (laurentBasis 0)
  map_add r s := qD.add_smul r s (laurentBasis 0)
  map_smul r s := qD.mul_smul r s (laurentBasis 0)

def qL : LinMap qD (tensorMod qD qD) :=
  qP (M := tensorMod qD qD) fun n => tmul (laurentBasis n) (laurentBasis n)

def qc : LinMap qD (KMod.self intCRing) :=
  qP (M := KMod.self intCRing) (fun _ => (intCRing.one : (KMod.self intCRing).Carrier))

lemma ql (n : Int) :
    qc.toFun (laurentBasis n) = intCRing.one :=
  qK (M := KMod.self intCRing) (fun _ => (intCRing.one : (KMod.self intCRing).Carrier)) n

def qf : LinMap qD qD :=
  qP (M := qD) fun n => laurentBasis (-n)

lemma zu {M : KMod intCRing}
    {f g : LinMap (tensorMod qD qD) M}
    (h : ∀ m n : Int, f.toFun (tmul (laurentBasis m) (laurentBasis n)) =
      g.toFun (tmul (laurentBasis m) (laurentBasis n))) :
    f = g :=
  qJ fun x y =>
    congrArg (fun φ => φ.toFun x)
      (qS (f := qN f y) (g := qN g y) fun m =>
        congrArg (fun ψ => ψ.toFun y)
          (qS (f := qH f (laurentBasis m)) (g := qH g (laurentBasis m)) fun n => h m n))

lemma laurent_tensor_ext3_l {M : KMod intCRing}
    {f g : LinMap (tensorMod (tensorMod qD qD) qD) M}
    (h : ∀ a b c : Int,
      f.toFun (tmul (tmul (laurentBasis a) (laurentBasis b)) (laurentBasis c)) =
      g.toFun (tmul (tmul (laurentBasis a) (laurentBasis b)) (laurentBasis c))) :
    f = g :=
  qJ fun xy z =>
    congrArg (fun φ => φ.toFun xy)
      (zu (f := qN f z) (g := qN g z) fun a b =>
        congrArg (fun ψ => ψ.toFun z)
          (qS (f := qH f (tmul (laurentBasis a) (laurentBasis b)))
                              (g := qH g (tmul (laurentBasis a) (laurentBasis b))) fun c => h a b c))

def qq : HopfAlgebra intCRing where
  Mod := qD
  mul := qM
  unit := intLaurentUnit
  comul := qL
  counit := qc
  mul_assoc := laurent_tensor_ext3_l fun a b c => by
    change qM.toFun (tmul (qM.toFun (tmul (laurentBasis a) (laurentBasis b))) (laurentBasis c)) =
      qM.toFun (tmul (laurentBasis a) (qM.toFun (tmul (laurentBasis b) (laurentBasis c))))
    rw [qR, qR, qR, qR, Int.add_assoc]
  one_mul := qS fun n => by
    change qM.toFun (tmul (qD.smul intCRing.one (laurentBasis 0)) (laurentBasis n)) = laurentBasis n
    rw [qD.one_smul, qR, Int.zero_add]
  mul_one := qS fun n => by
    change qM.toFun (tmul (laurentBasis n) (qD.smul intCRing.one (laurentBasis 0))) = laurentBasis n
    rw [qD.one_smul, qR, Int.add_zero]
  comul_coassoc := qS fun n => by
    change (tensorMap (LinMap.id qD) qL).toFun (qL.toFun (laurentBasis n)) =
      (tensorAssoc qD qD qD).toFun
        ((tensorMap qL (LinMap.id qD)).toFun (qL.toFun (laurentBasis n)))
    unfold qL
    rw [qK]
    change tmul (laurentBasis n) ((qP (M := tensorMod qD qD) _).toFun (laurentBasis n)) =
      (tensorAssoc qD qD qD).toFun (tmul ((qP (M := tensorMod qD qD) _).toFun (laurentBasis n)) (laurentBasis n))
    rw [qK]
    rfl
  counit_left := qS fun n => by
    change (tensorLid qD).toFun ((tensorMap qc (LinMap.id qD)).toFun (qL.toFun (laurentBasis n))) = laurentBasis n
    unfold qL
    rw [qK]
    change qD.smul (qc.toFun (laurentBasis n)) (laurentBasis n) = laurentBasis n
    rw [ql]
    exact qD.one_smul _
  counit_right := qS fun n => by
    change (tensorRid qD).toFun ((tensorMap (LinMap.id qD) qc).toFun (qL.toFun (laurentBasis n))) = laurentBasis n
    unfold qL
    rw [qK]
    change qD.smul (qc.toFun (laurentBasis n)) (laurentBasis n) = laurentBasis n
    rw [ql]
    exact qD.one_smul _
  comul_mul := zu fun m n => by
    change qL.toFun (qM.toFun (tmul (laurentBasis m) (laurentBasis n))) =
      (tensorMap qM qM).toFun
        ((tensorInterchange qD qD qD qD).toFun
          ((tensorMap qL qL).toFun (tmul (laurentBasis m) (laurentBasis n))))
    unfold qL
    rw [qR, qK]
    change tmul (laurentBasis (m + n)) (laurentBasis (m + n)) =
      (tensorMap qM qM).toFun
        ((tensorInterchange qD qD qD qD).toFun
          (tmul ((qP (M := tensorMod qD qD) _).toFun (laurentBasis m))
                ((qP (M := tensorMod qD qD) _).toFun (laurentBasis n))))
    rw [qK, qK]
    change tmul (laurentBasis (m + n)) (laurentBasis (m + n)) =
      tmul (qM.toFun (tmul (laurentBasis m) (laurentBasis n)))
           (qM.toFun (tmul (laurentBasis m) (laurentBasis n)))
    rw [qR]
  comul_unit := qV fun r => by
    change qL.toFun (qD.smul r (laurentBasis 0)) =
      tmul (qD.smul intCRing.one (laurentBasis 0)) (qD.smul r (laurentBasis 0))
    erw [qL.map_smul, qD.one_smul]
    unfold qL
    erw [qK, qG]
  counit_mul := zu fun m n => by
    change qc.toFun (qM.toFun (tmul (laurentBasis m) (laurentBasis n))) =
      intCRing.mul (qc.toFun (laurentBasis m)) (qc.toFun (laurentBasis n))
    rw [qR, ql, ql, ql]
    rfl
  counit_unit := qV fun r => by
    change qc.toFun (qD.smul r (laurentBasis 0)) = r
    erw [qc.map_smul]
    unfold qc
    erw [qK]
    exact Int.mul_one r
  antipode := qf
  antipode_left := qS fun n => by
    change qM.toFun ((tensorMap qf (LinMap.id qD)).toFun (qL.toFun (laurentBasis n))) =
      intLaurentUnit.toFun (qc.toFun (laurentBasis n))
    unfold qL qf
    rw [qK, ql]
    change qM.toFun (tmul ((qP (M := qD) _).toFun (laurentBasis n)) (laurentBasis n)) =
      qD.smul intCRing.one (laurentBasis 0)
    rw [qK, qR, Int.add_left_neg, qD.one_smul]
  antipode_right := qS fun n => by
    change qM.toFun ((tensorMap (LinMap.id qD) qf).toFun (qL.toFun (laurentBasis n))) =
      intLaurentUnit.toFun (qc.toFun (laurentBasis n))
    unfold qL qf
    rw [qK, ql]
    change qM.toFun (tmul (laurentBasis n) ((qP (M := qD) _).toFun (laurentBasis n))) =
      qD.smul intCRing.one (laurentBasis 0)
    rw [qK, qR, Int.add_right_neg, qD.one_smul]

def intLaurentBijectiveAntipode : BijectiveAntipode qq where
  antipodeInv := qf
  left_inv := qS fun n => by
    change qf.toFun (qf.toFun (laurentBasis n)) = laurentBasis n
    unfold qf
    rw [qK, qK, Int.neg_neg]
  right_inv := qS fun n => by
    change qf.toFun (qf.toFun (laurentBasis n)) = laurentBasis n
    unfold qf
    rw [qK, qK, Int.neg_neg]

lemma laurentEval_zero_gt (l : List (Int × Int)) :
    ∃ N : Int, ∀ n : Int, N < n → laurentEval l n = 0 := by
  induction l with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons p t ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨if p.1 < N then N else p.1, fun n hn => ?_⟩
    have h1 : p.1 < n := by
      rcases Decidable.em (p.1 < N) with h | h
      · simp only [h, ite_true] at hn; exact Int.lt_trans h hn
      · simp only [h, ite_false] at hn; exact hn
    have h2 : N < n := by
      rcases Decidable.em (p.1 < N) with h | h
      · simp only [h, ite_true] at hn; exact hn
      · simp only [h, ite_false] at hn; exact Int.lt_of_le_of_lt (Int.not_lt.mp h) hn
    have hne : (p.1 == n) = false := zQ (Int.ne_of_lt h1)
    rw [zR, hne]
    simp only [Bool.false_eq_true, ite_false, Int.zero_add]
    exact hN n h2

lemma intLaurent_list_bound (B : List IntLaurent) :
    ∃ N : Int, ∀ b ∈ B, ∀ n : Int, N < n → qU b n = 0 := by
  induction B with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons b bs ih =>
    obtain ⟨N₂, hN₂⟩ := ih
    have h1 : ∃ N₁ : Int, ∀ n : Int, N₁ < n → qU b n = 0 := by
      induction b using Quot.ind with
      | _ l => exact laurentEval_zero_gt l
    obtain ⟨N₁, hN₁⟩ := h1
    refine ⟨if N₁ < N₂ then N₂ else N₁, fun x hx n hn => ?_⟩
    have hn1 : N₁ < n := by
      rcases Decidable.em (N₁ < N₂) with h | h
      · simp only [h, ite_true] at hn; exact Int.lt_trans h hn
      · simp only [h, ite_false] at hn; exact hn
    have hn2 : N₂ < n := by
      rcases Decidable.em (N₁ < N₂) with h | h
      · simp only [h, ite_true] at hn; exact hn
      · simp only [h, ite_false] at hn; exact Int.lt_of_le_of_lt (Int.not_lt.mp h) hn
    cases hx with
    | head => exact hN₁ n hn1
    | tail _ hmem => exact hN₂ x hmem n hn2

lemma laurentCoeff_linComb_zero (n : Int) (cs : List Int) (B : List IntLaurent)
    (hB : ∀ b ∈ B, qU b n = 0) :
    qU (linComb qD cs B) n = 0 := by
  induction cs generalizing B with
  | nil => rfl
  | cons c cs ih =>
    cases B with
    | nil => rfl
    | cons b bs =>
      dsimp only [linComb]
      erw [qb, qa, hB b List.mem_cons_self, Int.mul_zero, Int.zero_add]
      exact ih bs fun x hx => hB x (List.mem_cons_of_mem b hx)

lemma intLaurent_infiniteRank : IsInfiniteRank qD := by
  intro B
  obtain ⟨N, hN⟩ := intLaurent_list_bound B
  refine ⟨laurentBasis (N + 1), fun cs heq => ?_⟩
  have h1 := congrArg (fun x => qU x (N + 1)) heq
  rw [laurentCoeff_linComb_zero (N + 1) cs B (fun b hb => hN b hb (N + 1) (Int.lt_add_of_pos_right N (by decide : (0 : Int) < 1))),
      zP] at h1
  rw [zd rfl] at h1; exact absurd h1 (by decide)

def zw (n : Int) : Int :=
  if n % 2 == 0 then 1 else -1

lemma signOfInt_zero : zw 0 = 1 := rfl

lemma signOfInt_one : zw 1 = -1 := rfl

lemma signOfInt_add (m n : Int) : zw (m + n) = zw m * zw n := by
  unfold zw
  have emod2 : ∀ x : Int, x % 2 = 0 ∨ x % 2 = 1 := fun x =>
    match h : x % 2, Int.emod_nonneg x (by decide : (2 : Int) ≠ 0), Int.emod_lt_of_pos x (by decide : (0 : Int) < 2) with
    | Int.ofNat 0, _, _ => Or.inl rfl
    | Int.ofNat 1, _, _ => Or.inr rfl
    | Int.ofNat (k + 2), _, hlt =>
      absurd (Int.ofNat_lt.mp hlt) (Nat.not_lt.mpr (Nat.le_add_left 2 k))
    | Int.negSucc _, hge, _ => nomatch hge
  have hm : m % 2 = 0 ∨ m % 2 = 1 := emod2 m
  have hn : n % 2 = 0 ∨ n % 2 = 1 := emod2 n
  rcases hm with hm | hm <;> rcases hn with hn | hn <;>
    have hmn : (m + n) % 2 = (m % 2 + n % 2) % 2 := Int.add_emod m n 2
  · rw [hm, hn] at hmn; rw [hm, hn, hmn]; decide
  · rw [hm, hn] at hmn; rw [hm, hn, hmn]; decide
  · rw [hm, hn] at hmn; rw [hm, hn, hmn]; decide
  · rw [hm, hn] at hmn; rw [hm, hn, hmn]; decide

def zo (n : Int) : (KMod.self intCRing).Carrier := zw n

def signAct : LinMap (tensorMod (KMod.self intCRing) qD) (KMod.self intCRing) :=
  tensorLift
    (fun (r : Int) x => Int.mul r ((qP (M := KMod.self intCRing) zo).toFun x))
    (fun (r₁ r₂ : Int) x => Int.add_mul r₁ r₂ _)
    (fun (r : Int) x₁ x₂ => by
      erw [(qP (M := KMod.self intCRing) zo).map_add]
      exact Int.mul_add r _ _)
    (fun (s r : Int) x => Int.mul_assoc s r _)
    (fun (s r : Int) x => by
      erw [(qP (M := KMod.self intCRing) zo).map_smul]
      let z : Int := (qP (M := KMod.self intCRing) zo).toFun x
      change r * (s * z) = s * (r * z)
      rw [← Int.mul_assoc, Int.mul_comm r s, Int.mul_assoc])
    (fun x => Int.zero_mul _)
    (fun (r : Int) => by
      erw [qn (qP (M := KMod.self intCRing) zo)]
      exact Int.mul_zero r)

lemma zr (r n : Int) :
    signAct.toFun (tmul (M := KMod.self intCRing) (N := qD) r (laurentBasis n)) = r * zw n := by
  change Int.mul r ((qP (M := KMod.self intCRing) zo).toFun (laurentBasis n)) = _
  rw [qK]
  rfl

def signRightMod : RightMod qq.toBialgebra where
  Mod := KMod.self intCRing
  act := signAct
  act_assoc := qJ fun p y => by
    have hp : qN (LinMap.comp signAct (tensorMap signAct (LinMap.id qD))) y =
        qN (LinMap.comp signAct (LinMap.comp (tensorMap (LinMap.id (KMod.self intCRing)) qM)
          (tensorAssoc (KMod.self intCRing) qD qD))) y :=
      qJ fun r x =>
        congrArg (fun φ => φ.toFun x)
          (qS
            (f := qH (qN (LinMap.comp signAct (tensorMap signAct (LinMap.id qD))) y) r)
            (g := qH (qN (LinMap.comp signAct (LinMap.comp (tensorMap (LinMap.id (KMod.self intCRing)) qM)
              (tensorAssoc (KMod.self intCRing) qD qD))) y) r)
            fun m =>
              congrArg (fun ψ => ψ.toFun y)
                (qS
                  (f := qH (LinMap.comp signAct (tensorMap signAct (LinMap.id qD))) (tmul r (laurentBasis m)))
                  (g := qH (LinMap.comp signAct (LinMap.comp (tensorMap (LinMap.id (KMod.self intCRing)) qM)
                    (tensorAssoc (KMod.self intCRing) qD qD))) (tmul r (laurentBasis m)))
                  fun n => by
                    change signAct.toFun (tmul (signAct.toFun (tmul r (laurentBasis m))) (laurentBasis n)) =
                      signAct.toFun (tmul r (qM.toFun (tmul (laurentBasis m) (laurentBasis n))))
                    erw [zr, zr, qR, zr,
                         signOfInt_add, Int.mul_assoc]))
    exact congrArg (fun φ => φ.toFun p) hp
  act_unit := qV fun r => by
    change signAct.toFun (tmul r (qD.smul intCRing.one (laurentBasis 0))) = r
    erw [qD.one_smul, zr, signOfInt_zero, Int.mul_one]

def signCoact : LinMap (KMod.self intCRing) (tensorMod (KMod.self intCRing) qD) where
  toFun r := tmul (M := KMod.self intCRing) (N := qD) r (laurentBasis 1)
  map_add r s := zl (M := KMod.self intCRing) (N := qD) r s (laurentBasis 1)
  map_smul r s := qI (M := KMod.self intCRing) (N := qD) r s (laurentBasis 1)

def signYDRightRight : YDRightRight qq.toBialgebra where
  mod := signRightMod
  coact := signCoact
  coact_coassoc := qV fun r => by
    change tmul r (qL.toFun (laurentBasis 1)) =
      tmul r (tmul (laurentBasis 1) (laurentBasis 1))
    unfold qL
    rw [qK]
  coact_counit := qV fun r => by
    change intCRing.mul (qc.toFun (laurentBasis 1)) r = r
    rw [ql]
    exact intCRing.one_mul r
  yd_compat := qJ fun r x =>
    congrArg (fun φ => φ.toFun x)
      (qS
        (f := qH (ydRightRightLHS signRightMod signCoact) r)
        (g := qH (ydRightRightRHS signRightMod signCoact) r)
        fun n => by
          unfold ydRightRightLHS ydRightRightRHS
          dsimp only [signRightMod, signCoact, qq]
          change (tensorMap (LinMap.id (KMod.self intCRing)) qM).toFun
            ((tensorAssoc (KMod.self intCRing) qD qD).toFun
              ((tensorMap (tensorSwap qD (KMod.self intCRing)) (LinMap.id qD)).toFun
                ((tensorAssocInv qD (KMod.self intCRing) qD).toFun
                  ((tensorMap (LinMap.id qD) (LinMap.comp signCoact signAct)).toFun
                    ((tensorAssoc qD (KMod.self intCRing) qD).toFun
                      ((tensorMap (tensorSwap (KMod.self intCRing) qD) (LinMap.id qD)).toFun
                        ((tensorAssocInv (KMod.self intCRing) qD qD).toFun
                          (tmul r (qL.toFun (laurentBasis n)))))))))) =
            (tensorMap signAct qM).toFun
              ((tensorInterchange (KMod.self intCRing) qD qD qD).toFun
                (tmul (tmul r (laurentBasis 1)) (qL.toFun (laurentBasis n))))
          unfold qL
          rw [qK]
          change tmul (signAct.toFun (tmul r (laurentBasis n))) (qM.toFun (tmul (laurentBasis n) (laurentBasis 1))) =
            tmul (signAct.toFun (tmul r (laurentBasis n))) (qM.toFun (tmul (laurentBasis 1) (laurentBasis n)))
          rw [qR, qR, Int.add_comm n 1])

lemma part4_positive_witness :
    ∃ (A : HopfAlgebra intCRing) (_ : BijectiveAntipode A),
      A.Mod.Carrier = IntLaurent ∧
      IsInfiniteRank A.Mod ∧
      ∃ (V : YDRightRight A.toBialgebra),
        halfBraidOfYDRightRightMod V V.mod ≠ tensorSwap V.mod.Mod V.mod.Mod := by
  refine ⟨qq, intLaurentBijectiveAntipode, rfl, intLaurent_infiniteRank, signYDRightRight, ?_⟩
  intro heq
  have hpt := congrArg (fun φ => (tensorLid (KMod.self intCRing)).toFun (φ.toFun (tmul (1 : Int) (1 : Int)))) heq
  change Int.mul (1 : Int) (signAct.toFun (tmul (M := KMod.self intCRing) (N := qD) (1 : Int) (laurentBasis 1))) = Int.mul (1 : Int) (1 : Int) at hpt
  erw [zr, signOfInt_one] at hpt
  exact absurd hpt (by decide)

lemma part5_negative_witness_yd :
    ∃ (A : HopfAlgebra intCRing),
      A.Mod.Carrier = IntLaurent ∧
      ydRightRightLHS (RightMod.regular A.toBialgebra) A.comul ≠
        ydRightRightRHS (RightMod.regular A.toBialgebra) A.comul := by
  refine ⟨qq, rfl, ?_⟩
  intro heq
  let probe : LinMap (tensorMod qD qD) (KMod.self intCRing) :=
    tensorLift
      (fun x y => qU x 1 * qU y 2)
      (fun x₁ x₂ y => by erw [qb]; exact Int.add_mul _ _ _)
      (fun x y₁ y₂ => by erw [qb]; exact Int.mul_add _ _ _)
      (fun (r : Int) x y => by erw [qa]; exact Int.mul_assoc r _ _)
      (fun (r : Int) x y => by
        erw [qa]
        change qU x 1 * (r * qU y 2) = r * (qU x 1 * qU y 2)
        rw [← Int.mul_assoc, Int.mul_comm _ r, Int.mul_assoc])
      (fun y => by erw [zk]; exact Int.zero_mul _)
      (fun x => by erw [zk]; exact Int.mul_zero _)
  have hpt := congrArg (fun φ => probe.toFun (φ.toFun (tmul (laurentBasis 0) (laurentBasis 1)))) heq
  have hL : probe.toFun ((ydRightRightLHS (RightMod.regular qq.toBialgebra) qq.comul).toFun
      (tmul (laurentBasis 0) (laurentBasis 1))) = (1 : Int) := by
    unfold ydRightRightLHS
    dsimp only [RightMod.regular, qq]
    change probe.toFun
      ((tensorMap (LinMap.id qD) qM).toFun
        ((tensorAssoc qD qD qD).toFun
          ((tensorMap (tensorSwap qD qD) (LinMap.id qD)).toFun
            ((tensorAssocInv qD qD qD).toFun
              ((tensorMap (LinMap.id qD) (LinMap.comp qL qM)).toFun
                ((tensorAssoc qD qD qD).toFun
                  ((tensorMap (tensorSwap qD qD) (LinMap.id qD)).toFun
                    ((tensorAssocInv qD qD qD).toFun
                      (tmul (laurentBasis 0) (qL.toFun (laurentBasis 1))))))))))) = (1 : Int)
    change probe.toFun
      ((tensorMap (LinMap.id qD) qM).toFun
        ((tensorAssoc qD qD qD).toFun
          ((tensorMap (tensorSwap qD qD) (LinMap.id qD)).toFun
            ((tensorAssocInv qD qD qD).toFun
              ((tensorMap (LinMap.id qD) (LinMap.comp qL qM)).toFun
                ((tensorAssoc qD qD qD).toFun
                  ((tensorMap (tensorSwap qD qD) (LinMap.id qD)).toFun
                    ((tensorAssocInv qD qD qD).toFun
                      (tmul (laurentBasis 0) (tmul (laurentBasis 1) (laurentBasis 1))))))))))) = (1 : Int)
    change probe.toFun
      ((tensorMap (LinMap.id qD) qM).toFun
        ((tensorAssoc qD qD qD).toFun
          ((tensorMap (tensorSwap qD qD) (LinMap.id qD)).toFun
            ((tensorAssocInv qD qD qD).toFun
              (tmul (laurentBasis 1) (qL.toFun (qM.toFun (tmul (laurentBasis 0) (laurentBasis 1))))))))) = (1 : Int)
    rw [qR, Int.zero_add]
    unfold qL
    rw [qK]
    change qU (laurentBasis 1) 1 * qU (qM.toFun (tmul (laurentBasis 1) (laurentBasis 1))) 2 = (1 : Int)
    rw [qR, zP, zP]
    decide
  have hR : probe.toFun ((ydRightRightRHS (RightMod.regular qq.toBialgebra) qq.comul).toFun
      (tmul (laurentBasis 0) (laurentBasis 1))) = (0 : Int) := by
    unfold ydRightRightRHS
    dsimp only [RightMod.regular, qq]
    change probe.toFun
      ((tensorMap qM qM).toFun
        ((tensorInterchange qD qD qD qD).toFun
          (tmul (qL.toFun (laurentBasis 0)) (qL.toFun (laurentBasis 1))))) = (0 : Int)
    unfold qL
    rw [qK, qK]
    change qU (qM.toFun (tmul (laurentBasis 0) (laurentBasis 1))) 1 *
      qU (qM.toFun (tmul (laurentBasis 0) (laurentBasis 1))) 2 = (0 : Int)
    rw [qR, Int.zero_add, zP, zP]
    decide
  rw [hL, hR] at hpt
  change (1 : Int) = (0 : Int) at hpt
  exact absurd hpt (by decide)

-- ============================================================================
-- Part (6): Monoid Bialgebra Z[N] (`IntPoly`) & Non-Invertible Half-Braiding
-- ============================================================================

lemma zG (l : List (Nat × Int)) (n : Nat) (init : Int) :
    l.foldl (fun acc p => if p.1 == n then acc + p.2 else acc) init =
      init + polyEval l n := by
  induction l generalizing init with
  | nil =>
    unfold polyEval
    exact (Int.add_zero init).symm
  | cons p t ih =>
    unfold polyEval
    dsimp only [List.foldl]
    rcases Decidable.em ((p.1 == n) = true) with h | h
    · simp only [h, ite_true]
      rw [ih (init + p.2), ih (0 + p.2), Int.zero_add, Int.add_assoc]
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [ih init]
      rfl

lemma zc (l₁ l₂ : List (Nat × Int)) (n : Nat) :
    polyEval (l₁ ++ l₂) n = polyEval l₁ n + polyEval l₂ n := by
  unfold polyEval
  rw [List.foldl_append, zG]
  rfl

lemma polyEval_neg (l : List (Nat × Int)) (n : Nat) :
    polyEval (l.map fun p => (p.1, -p.2)) n = -(polyEval l n) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    unfold polyEval
    dsimp only [List.map, List.foldl]
    rcases Decidable.em ((p.1 == n) = true) with h | h
    · simp only [h, ite_true]
      rw [zG, zG, Int.zero_add, Int.zero_add, ih]
      exact Int.neg_add.symm
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih

lemma polyEval_smul (r : Int) (l : List (Nat × Int)) (n : Nat) :
    polyEval (l.map fun p => (p.1, r * p.2)) n = r * polyEval l n := by
  induction l with
  | nil => exact (Int.mul_zero r).symm
  | cons p t ih =>
    unfold polyEval
    dsimp only [List.map, List.foldl]
    rcases Decidable.em ((p.1 == n) = true) with h | h
    · simp only [h, ite_true]
      rw [zG, zG, Int.zero_add, Int.zero_add, ih]
      exact (Int.mul_add r p.2 (polyEval t n)).symm
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih

def zH (x : IntPoly) (n : Nat) : Int :=
  Quot.lift (fun l => polyEval l n) (fun _ _ h => h n) x

lemma zY {x y : IntPoly} (h : ∀ n, zH x n = zH y n) :
    x = y := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ => exact Quot.sound h

def intPolyAdd : IntPoly → IntPoly → IntPoly :=
  Quot.lift₂ (fun l₁ l₂ => Quot.mk PolyRel (l₁ ++ l₂))
    (fun _ _ _ h => Quot.sound fun n => by rw [zc, zc, h n])
    (fun _ _ _ h => Quot.sound fun n => by rw [zc, zc, h n])

def intPolyNeg : IntPoly → IntPoly :=
  Quot.lift (fun l => Quot.mk PolyRel (l.map fun p => (p.1, -p.2)))
    (fun _ _ h => Quot.sound fun n => by rw [polyEval_neg, polyEval_neg, h n])

def intPolySmul (r : Int) : IntPoly → IntPoly :=
  Quot.lift (fun l => Quot.mk PolyRel (l.map fun p => (p.1, r * p.2)))
    (fun _ _ h => Quot.sound fun n => by rw [polyEval_smul, polyEval_smul, h n])

lemma polyCoeff_zero (n : Nat) : zH (Quot.mk PolyRel []) n = 0 := rfl

lemma qr (x y : IntPoly) (n : Nat) :
    zH (intPolyAdd x y) n = zH x n + zH y n := by
  induction x using Quot.ind with
  | _ l₁ =>
    induction y using Quot.ind with
    | _ l₂ => exact zc l₁ l₂ n

lemma polyCoeff_neg (x : IntPoly) (n : Nat) :
    zH (intPolyNeg x) n = -(zH x n) := by
  induction x using Quot.ind with
  | _ l => exact polyEval_neg l n

lemma qp (r : Int) (x : IntPoly) (n : Nat) :
    zH (intPolySmul r x) n = r * zH x n := by
  induction x using Quot.ind with
  | _ l => exact polyEval_smul r l n

lemma polyCoeff_basis (m n : Nat) :
    zH (polyBasis m) n = if m == n then 1 else 0 := by
  change (if m == n then 0 + 1 else 0) = if m == n then 1 else 0
  rcases Decidable.em ((m == n) = true) with h | h
  · simp [h]
  · simp [h]

abbrev qF : KMod intCRing where
  Carrier := IntPoly
  zero := Quot.mk PolyRel []
  add := intPolyAdd
  neg := intPolyNeg
  smul := intPolySmul
  add_assoc x y z := zY fun n => by
    erw [qr, qr, qr, qr]
    exact Int.add_assoc _ _ _
  zero_add x := zY fun n => by
    erw [qr, polyCoeff_zero]
    exact Int.zero_add _
  add_left_neg x := zY fun n => by
    erw [qr, polyCoeff_neg, polyCoeff_zero]
    exact Int.add_left_neg _
  add_comm x y := zY fun n => by
    erw [qr, qr]
    exact Int.add_comm _ _
  one_smul x := zY fun n => by
    erw [qp]
    exact Int.one_mul _
  mul_smul r s x := zY fun n => by
    erw [qp, qp, qp]
    exact Int.mul_assoc _ _ _
  smul_add r x y := zY fun n => by
    erw [qp, qr, qr, qp, qp]
    exact Int.mul_add _ _ _
  add_smul r s x := zY fun n => by
    erw [qp, qr, qp, qp]
    exact Int.add_mul _ _ _

def qx {M : KMod intCRing} (f : Nat → M.Carrier) : List (Nat × Int) → M.Carrier
  | [] => M.zero
  | (k, c) :: t => M.add (M.smul c (f k)) (qx f t)

lemma polyEvalMod_append {M : KMod intCRing} (f : Nat → M.Carrier)
    (l₁ l₂ : List (Nat × Int)) :
    qx f (l₁ ++ l₂) = M.add (qx f l₁) (qx f l₂) := by
  induction l₁ with
  | nil => exact (M.zero_add _).symm
  | cons p t ih =>
    dsimp only [List.cons_append, qx]
    rw [ih, M.add_assoc]

lemma polyEvalMod_smul {M : KMod intCRing} (f : Nat → M.Carrier) (r : Int)
    (l : List (Nat × Int)) :
    qx f (l.map fun p => (p.1, r * p.2)) = M.smul r (qx f l) := by
  induction l with
  | nil => exact (zm M r).symm
  | cons p t ih =>
    dsimp only [List.map, qx]
    rw [ih]
    erw [M.smul_add, M.mul_smul]

def zV (a : Nat) (l : List (Nat × Int)) : List (Nat × Int) :=
  l.filter (fun p => p.1 != a)

lemma zs (p : Nat × Int) (t : List (Nat × Int)) (n : Nat) :
    polyEval (p :: t) n = (if p.1 == n then p.2 else 0) + polyEval t n := by
  unfold polyEval
  dsimp only [List.foldl]
  rcases Decidable.em ((p.1 == n) = true) with h | h
  · simp only [h, ite_true]
    rw [zG, Int.zero_add]
    rfl
  · simp only [h, Bool.false_eq_true, ite_false]
    exact (Int.zero_add _).symm

lemma zi (a n : Nat) (l : List (Nat × Int)) :
    polyEval (zV a l) n = if n == a then 0 else polyEval l n := by
  induction l with
  | nil =>
    cases h : (n == a) <;> rfl
  | cons p t ih =>
    unfold zV at ih ⊢
    dsimp only [List.filter]
    rcases Decidable.em (p.1 = a) with hpa | hpa
    · have hne : (p.1 != a) = false := nat_bne_eq_false hpa
      rw [hne]; dsimp only
      rw [ih, zs]
      rcases Decidable.em (n = a) with hna | hna
      · subst hna; rw [zt rfl]; rfl
      · have hna_b : (n == a) = false := zO hna
        have hpn_b : (p.1 == n) = false := zO (fun h => hna (h.symm.trans hpa))
        rw [hna_b, hpn_b]
        exact (Int.zero_add _).symm
    · have hne : (p.1 != a) = true := nat_bne_eq_true hpa
      rw [hne]; dsimp only
      rw [zs, zs, ih]
      rcases Decidable.em (n = a) with hna | hna
      · subst hna
        have hpn_b : (p.1 == n) = false := zO hpa
        rw [hpn_b, zt rfl]
        rfl
      · have hna_b : (n == a) = false := zO hna
        rw [hna_b]
        rfl

lemma zj {M : KMod intCRing} (f : Nat → M.Carrier)
    (a : Nat) (l : List (Nat × Int)) :
    qx f l = M.add (M.smul (polyEval l a) (f a)) (qx f (zV a l)) := by
  induction l with
  | nil =>
    change M.zero = M.add (M.smul (0 : Int) (f a)) M.zero
    have hz : M.smul (0 : Int) (f a) = M.zero := by
      have h0 := M.add_smul (0 : Int) (0 : Int) (f a)
      change M.smul ((0 : Int) + (0 : Int)) (f a) = M.add (M.smul (0 : Int) (f a)) (M.smul (0 : Int) (f a)) at h0
      rw [Int.add_zero] at h0
      have h1 := congrArg (M.add (M.neg (M.smul (0 : Int) (f a)))) h0
      rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h1
      exact h1.symm
    rw [hz, M.zero_add]
  | cons p t ih =>
    unfold zV at ih ⊢
    dsimp only [qx, List.filter]
    rw [zs]
    rcases Decidable.em (p.1 = a) with hpa | hpa
    · have hbeq : (p.1 == a) = true := zt hpa
      have hbne : (p.1 != a) = false := nat_bne_eq_false hpa
      rw [hbeq, hbne]; dsimp only
      erw [M.add_smul, M.add_assoc, ← ih, hpa]; rfl
    · have hbeq : (p.1 == a) = false := zO hpa
      have hbne : (p.1 != a) = true := nat_bne_eq_true hpa
      rw [hbeq, hbne]; dsimp only [qx]
      erw [Int.zero_add, ih, ← M.add_assoc, M.add_comm (M.smul p.2 (f p.1)), M.add_assoc]

lemma polyFilterNe_length_le (a : Nat) (l : List (Nat × Int)) :
    (zV a l).length ≤ l.length :=
  List.length_filter_le _ _

lemma polyFilterNe_length_lt (a : Nat) (c : Int) (t : List (Nat × Int)) :
    (zV a ((a, c) :: t)).length < ((a, c) :: t).length := by
  unfold zV
  dsimp only [List.filter]
  have hb : (a != a) = false := nat_bne_eq_false rfl
  rw [hb]; dsimp only
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

lemma zh {M : KMod intCRing} (f : Nat → M.Carrier) :
    ∀ (k : Nat) (l₁ l₂ : List (Nat × Int)), l₁.length + l₂.length ≤ k →
      PolyRel l₁ l₂ → qx f l₁ = qx f l₂
  | 0, l₁, l₂, hlen, _ => by
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons _ _ => simp at hlen
  | k + 1, [], [], _, _ => rfl
  | k + 1, (a, c) :: t₁, l₂, hlen, hrel => by
    rw [zj f a ((a, c) :: t₁), zj f a l₂, hrel a]
    congr 1
    apply zh f k
    · have h1 := polyFilterNe_length_lt a c t₁
      have h2 := polyFilterNe_length_le a l₂
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le h1 h2) hlen)
    · intro n
      rw [zi, zi]
      rcases Decidable.em ((n == a) = true) with h | h
      · simp [h]
      · simp [h, hrel n]
  | k + 1, [], (a, c) :: t₂, hlen, hrel => by
    rw [zj f a [], zj f a ((a, c) :: t₂), hrel a]
    congr 1
    apply zh f k
    · have h1 := polyFilterNe_length_lt a c t₂
      have h0 : (zV a []).length = 0 := rfl
      rw [h0, Nat.zero_add]
      have hlen' : ((a, c) :: t₂).length ≤ k + 1 := by
        simpa [List.length] using hlen
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h1 hlen')
    · intro n
      rw [zi, zi]
      rcases Decidable.em ((n == a) = true) with h | h
      · simp [h]
      · simp [h, hrel n]

def qd {M : KMod intCRing} (f : Nat → M.Carrier) : LinMap qF M where
  toFun := Quot.lift (qx f)
    (fun l₁ l₂ h => zh f (l₁.length + l₂.length) l₁ l₂ (Nat.le_refl _) h)
  map_add x y := by
    induction x using Quot.ind with
    | _ l₁ =>
      induction y using Quot.ind with
      | _ l₂ => exact polyEvalMod_append f l₁ l₂
  map_smul r x := by
    induction x using Quot.ind with
    | _ l => exact polyEvalMod_smul f r l

lemma qW {M : KMod intCRing} (f : Nat → M.Carrier) (n : Nat) :
    (qd (M := M) f).toFun (polyBasis n) = f n := by
  change M.add (M.smul intCRing.one (f n)) M.zero = f n
  rw [M.one_smul, kmod_add_zero]

lemma qj {M : KMod intCRing} {f g : LinMap qF M}
    (h : ∀ n : Nat, f.toFun (polyBasis n) = g.toFun (polyBasis n)) :
    f = g := by
  apply qV
  intro x
  induction x using Quot.ind with
  | _ l =>
  induction l with
  | nil =>
    change f.toFun qF.zero = g.toFun qF.zero
    rw [qn, qn]
  | cons p t ih =>
    let qt : IntPoly := Quot.mk PolyRel t
    have hsplit : (Quot.mk PolyRel (p :: t) : IntPoly) =
        qF.add (qF.smul p.2 (polyBasis p.1)) qt :=
      zY fun n => by
        change polyEval (p :: t) n = zH (intPolyAdd (intPolySmul p.2 (polyBasis p.1)) qt) n
        rw [qr, qp, polyCoeff_basis]
        change polyEval (p :: t) n = p.2 * (if p.1 == n then 1 else 0) + polyEval t n
        rw [zs]
        rcases Decidable.em ((p.1 == n) = true) with hpn | hpn
        · rw [hpn]; simp
        · have hpn' : (p.1 == n) = false := by
            cases h0 : (p.1 == n)
            · rfl
            · exact absurd h0 hpn
          rw [hpn']; simp
    erw [hsplit, f.map_add, g.map_add, f.map_smul, g.map_smul, h p.1, ih]

def qm : LinMap (tensorMod qF qF) qF :=
  tensorLift
    (fun x y => (qd (M := qF) (fun m => (qd (M := qF) (fun n => polyBasis (m + n))).toFun y)).toFun x)
    (fun x₁ x₂ y => (qd (M := qF) _).map_add x₁ x₂)
    (fun x y₁ y₂ => by
      have h : qd (M := qF) (fun m => (qd (M := qF) (fun n => polyBasis (m + n))).toFun (qF.add y₁ y₂)) =
          { toFun := fun z => qF.add
              ((qd (M := qF) (fun m => (qd (M := qF) (fun n => polyBasis (m + n))).toFun y₁)).toFun z)
              ((qd (M := qF) (fun m => (qd (M := qF) (fun n => polyBasis (m + n))).toFun y₂)).toFun z)
            map_add := fun a b => by
              rw [(qd (M := qF) _).map_add, (qd (M := qF) _).map_add]
              rw [qF.add_assoc, qF.add_assoc]
              congr 1
              rw [← qF.add_assoc, qF.add_comm ((qd (M := qF) _).toFun b), qF.add_assoc]
            map_smul := fun r a => by
              rw [(qd (M := qF) _).map_smul, (qd (M := qF) _).map_smul, qF.smul_add] } :=
        qj fun m => by
          dsimp only
          erw [qW, qW, qW, (qd (M := qF) _).map_add]
      exact congrArg (fun φ => φ.toFun x) h)
    (fun r x y => (qd (M := qF) _).map_smul r x)
    (fun r x y => by
      have h : qd (M := qF) (fun m => (qd (M := qF) (fun n => polyBasis (m + n))).toFun (qF.smul r y)) =
          { toFun := fun z => qF.smul r
              ((qd (M := qF) (fun m => (qd (M := qF) (fun n => polyBasis (m + n))).toFun y)).toFun z)
            map_add := fun a b => by rw [(qd (M := qF) _).map_add, qF.smul_add]
            map_smul := fun s a => by
              rw [(qd (M := qF) _).map_smul, ← qF.mul_smul, ← qF.mul_smul]
              rw [intCRing.mul_comm r s] } :=
        qj fun m => by
          dsimp only
          erw [qW, qW, (qd (M := qF) _).map_smul]
      exact congrArg (fun φ => φ.toFun x) h)
    (fun y => qn _)
    (fun x => by
      have h : qd (M := qF) (fun m => (qd (M := qF) (fun n => polyBasis (m + n))).toFun qF.zero) =
          { toFun := fun _ => qF.zero
            map_add := fun _ _ => (qF.zero_add _).symm
            map_smul := fun r _ => (zm qF r).symm } :=
        qj fun m => by
          erw [qW, qn]
      exact congrArg (fun φ => φ.toFun x) h)

lemma qk (m n : Nat) :
    qm.toFun (tmul (polyBasis m) (polyBasis n)) = polyBasis (m + n) := by
  change (qd (M := qF) (fun m' => (qd (M := qF) (fun n' => polyBasis (m' + n'))).toFun (polyBasis n))).toFun (polyBasis m) = _
  rw [qW, qW]

def intPolyUnit : LinMap (KMod.self intCRing) qF where
  toFun r := qF.smul r (polyBasis 0)
  map_add r s := qF.add_smul r s (polyBasis 0)
  map_smul r s := qF.mul_smul r s (polyBasis 0)

def qX : LinMap qF (tensorMod qF qF) :=
  qd (M := tensorMod qF qF) fun n => tmul (polyBasis n) (polyBasis n)

def qh : LinMap qF (KMod.self intCRing) :=
  qd (M := KMod.self intCRing) (fun _ => (intCRing.one : (KMod.self intCRing).Carrier))

lemma zL (n : Nat) :
    qh.toFun (polyBasis n) = intCRing.one :=
  qW (M := KMod.self intCRing) (fun _ => (intCRing.one : (KMod.self intCRing).Carrier)) n

lemma poly_tensor_ext {M : KMod intCRing}
    {f g : LinMap (tensorMod qF qF) M}
    (h : ∀ m n : Nat, f.toFun (tmul (polyBasis m) (polyBasis n)) =
      g.toFun (tmul (polyBasis m) (polyBasis n))) :
    f = g :=
  qJ fun x y =>
    congrArg (fun φ => φ.toFun x)
      (qj (f := qN f y) (g := qN g y) fun m =>
        congrArg (fun ψ => ψ.toFun y)
          (qj (f := qH f (polyBasis m)) (g := qH g (polyBasis m)) fun n => h m n))

lemma poly_tensor_ext3_l {M : KMod intCRing}
    {f g : LinMap (tensorMod (tensorMod qF qF) qF) M}
    (h : ∀ a b c : Nat,
      f.toFun (tmul (tmul (polyBasis a) (polyBasis b)) (polyBasis c)) =
      g.toFun (tmul (tmul (polyBasis a) (polyBasis b)) (polyBasis c))) :
    f = g :=
  qJ fun xy z =>
    congrArg (fun φ => φ.toFun xy)
      (poly_tensor_ext (f := qN f z) (g := qN g z) fun a b =>
        congrArg (fun ψ => ψ.toFun z)
          (qj (f := qH f (tmul (polyBasis a) (polyBasis b)))
                           (g := qH g (tmul (polyBasis a) (polyBasis b))) fun c => h a b c))

def zA : Bialgebra intCRing where
  Mod := qF
  mul := qm
  unit := intPolyUnit
  comul := qX
  counit := qh
  mul_assoc := poly_tensor_ext3_l fun a b c => by
    change qm.toFun (tmul (qm.toFun (tmul (polyBasis a) (polyBasis b))) (polyBasis c)) =
      qm.toFun (tmul (polyBasis a) (qm.toFun (tmul (polyBasis b) (polyBasis c))))
    rw [qk, qk, qk, qk, Nat.add_assoc]
  one_mul := qj fun n => by
    change qm.toFun (tmul (qF.smul intCRing.one (polyBasis 0)) (polyBasis n)) = polyBasis n
    rw [qF.one_smul, qk, Nat.zero_add]
  mul_one := qj fun n => by
    change qm.toFun (tmul (polyBasis n) (qF.smul intCRing.one (polyBasis 0))) = polyBasis n
    rw [qF.one_smul, qk, Nat.add_zero]
  comul_coassoc := qj fun n => by
    change (tensorMap (LinMap.id qF) qX).toFun (qX.toFun (polyBasis n)) =
      (tensorAssoc qF qF qF).toFun
        ((tensorMap qX (LinMap.id qF)).toFun (qX.toFun (polyBasis n)))
    unfold qX
    rw [qW]
    change tmul (polyBasis n) ((qd (M := tensorMod qF qF) _).toFun (polyBasis n)) =
      (tensorAssoc qF qF qF).toFun (tmul ((qd (M := tensorMod qF qF) _).toFun (polyBasis n)) (polyBasis n))
    rw [qW]
    rfl
  counit_left := qj fun n => by
    change (tensorLid qF).toFun ((tensorMap qh (LinMap.id qF)).toFun (qX.toFun (polyBasis n))) = polyBasis n
    unfold qX
    rw [qW]
    change qF.smul (qh.toFun (polyBasis n)) (polyBasis n) = polyBasis n
    rw [zL]
    exact qF.one_smul _
  counit_right := qj fun n => by
    change (tensorRid qF).toFun ((tensorMap (LinMap.id qF) qh).toFun (qX.toFun (polyBasis n))) = polyBasis n
    unfold qX
    rw [qW]
    change qF.smul (qh.toFun (polyBasis n)) (polyBasis n) = polyBasis n
    rw [zL]
    exact qF.one_smul _
  comul_mul := poly_tensor_ext fun m n => by
    change qX.toFun (qm.toFun (tmul (polyBasis m) (polyBasis n))) =
      (tensorMap qm qm).toFun
        ((tensorInterchange qF qF qF qF).toFun
          ((tensorMap qX qX).toFun (tmul (polyBasis m) (polyBasis n))))
    unfold qX
    rw [qk, qW]
    change tmul (polyBasis (m + n)) (polyBasis (m + n)) =
      (tensorMap qm qm).toFun
        ((tensorInterchange qF qF qF qF).toFun
          (tmul ((qd (M := tensorMod qF qF) _).toFun (polyBasis m))
                ((qd (M := tensorMod qF qF) _).toFun (polyBasis n))))
    rw [qW, qW]
    change tmul (polyBasis (m + n)) (polyBasis (m + n)) =
      tmul (qm.toFun (tmul (polyBasis m) (polyBasis n)))
           (qm.toFun (tmul (polyBasis m) (polyBasis n)))
    rw [qk]
  comul_unit := qV fun r => by
    change qX.toFun (qF.smul r (polyBasis 0)) =
      tmul (qF.smul intCRing.one (polyBasis 0)) (qF.smul r (polyBasis 0))
    erw [qX.map_smul, qF.one_smul]
    unfold qX
    erw [qW, qG]
  counit_mul := poly_tensor_ext fun m n => by
    change qh.toFun (qm.toFun (tmul (polyBasis m) (polyBasis n))) =
      intCRing.mul (qh.toFun (polyBasis m)) (qh.toFun (polyBasis n))
    rw [qk, zL, zL, zL]
    rfl
  counit_unit := qV fun r => by
    change qh.toFun (qF.smul r (polyBasis 0)) = r
    erw [qh.map_smul]
    unfold qh
    erw [qW]
    exact Int.mul_one r

def zb : LinMap (KMod.self intCRing) (tensorMod qF (KMod.self intCRing)) where
  toFun r := tmul (M := qF) (N := KMod.self intCRing) (polyBasis 1) r
  map_add r s := zf (M := qF) (N := KMod.self intCRing) (polyBasis 1) r s
  map_smul r s := qG (M := qF) (N := KMod.self intCRing) r (polyBasis 1) s

def polyShiftYD : YDLeftRight zA where
  mod := RightMod.unit zA
  coact := zb
  coact_coassoc := qV fun r => by
    change tmul (qX.toFun (polyBasis 1)) r = tmul (tmul (polyBasis 1) (polyBasis 1)) r
    unfold qX
    rw [qW]
  coact_counit := qV fun r => by
    change intCRing.mul (qh.toFun (polyBasis 1)) r = r
    rw [zL]
    exact intCRing.one_mul r
  yd_compat := qJ fun r x =>
    congrArg (fun φ => φ.toFun x)
      (qj
        (f := qH (ydLeftRightLHS (RightMod.unit zA) zb) r)
        (g := qH (ydLeftRightRHS (RightMod.unit zA) zb) r)
        fun n => by
          unfold ydLeftRightLHS ydLeftRightRHS
          dsimp only [RightMod.unit, trivRightAct, zb, zA]
          change (tensorMap qm (LinMap.id (KMod.self intCRing))).toFun
            ((tensorAssocInv qF qF (KMod.self intCRing)).toFun
              ((tensorSwap (tensorMod qF (KMod.self intCRing)) qF).toFun
                ((tensorMap (LinMap.comp zb (LinMap.comp (tensorRid (KMod.self intCRing)) (tensorMap (LinMap.id (KMod.self intCRing)) qh))) (LinMap.id qF)).toFun
                  ((tensorAssocInv (KMod.self intCRing) qF qF).toFun
                    (tmul r (qX.toFun (polyBasis n))))))) =
            (tensorMap qm (LinMap.comp (tensorRid (KMod.self intCRing)) (tensorMap (LinMap.id (KMod.self intCRing)) qh))).toFun
              ((tensorInterchange qF (KMod.self intCRing) qF qF).toFun
                (tmul (tmul (polyBasis 1) r) (qX.toFun (polyBasis n))))
          unfold qX qh
          rw [qW]
          change tmul (M := qF) (N := KMod.self intCRing) (qm.toFun (tmul (polyBasis n) (polyBasis 1))) ((KMod.self intCRing).smul ((qd (M := KMod.self intCRing) (fun _ => (intCRing.one : (KMod.self intCRing).Carrier))).toFun (polyBasis n)) r) =
            tmul (M := qF) (N := KMod.self intCRing) (qm.toFun (tmul (polyBasis 1) (polyBasis n))) ((KMod.self intCRing).smul ((qd (M := KMod.self intCRing) (fun _ => (intCRing.one : (KMod.self intCRing).Carrier))).toFun (polyBasis n)) r)
          rw [qk, qk, Nat.add_comm n 1])

lemma part6_negative_witness_bialgebra :
    ∃ (B : Bialgebra intCRing) (V : YDLeftRight B),
      B.Mod.Carrier = IntPoly ∧
      ¬ ∃ inv : LinMap (tensorMod B.Mod V.mod.Mod) (tensorMod V.mod.Mod B.Mod),
          LinMap.comp (halfBraidOfYDLeftRight V (RightMod.regular B)) inv =
            LinMap.id (tensorMod B.Mod V.mod.Mod) := by
  refine ⟨zA, polyShiftYD, rfl, ?_⟩
  rintro ⟨inv, hinv⟩
  let constEval : LinMap (tensorMod qF (KMod.self intCRing)) (KMod.self intCRing) :=
    tensorLift
      (fun p (r : Int) => zH p 0 * r)
      (fun p₁ p₂ (r : Int) => by erw [qr]; exact Int.add_mul _ _ r)
      (fun p (r₁ r₂ : Int) => Int.mul_add _ r₁ r₂)
      (fun (s : Int) p (r : Int) => by erw [qp]; exact Int.mul_assoc s _ r)
      (fun (s : Int) p (r : Int) => by
        change zH p 0 * (s * r) = s * (zH p 0 * r)
        rw [← Int.mul_assoc, Int.mul_comm _ s, Int.mul_assoc])
      (fun (r : Int) => by erw [polyCoeff_zero]; exact Int.zero_mul r)
      (fun p => Int.mul_zero _)
  let zeroMap : LinMap (tensorMod (KMod.self intCRing) qF) (KMod.self intCRing) :=
    { toFun := fun _ => (0 : Int)
      map_add := fun _ _ => rfl
      map_smul := fun (r : Int) _ => (Int.mul_zero r).symm }
  have hzero : LinMap.comp constEval (halfBraidOfYDLeftRight polyShiftYD (RightMod.regular zA)) = zeroMap :=
    qJ fun r x =>
      congrArg (fun φ => φ.toFun x)
        (qj
          (f := qH (LinMap.comp constEval (halfBraidOfYDLeftRight polyShiftYD (RightMod.regular zA))) r)
          (g := qH zeroMap r)
          fun n => by
            unfold halfBraidOfYDLeftRight
            dsimp only [polyShiftYD, RightMod.regular, RightMod.unit, zb, zA]
            change Int.mul (zH (qm.toFun (tmul (polyBasis n) (polyBasis 1))) 0) r = (0 : Int)
            rw [qk, polyCoeff_basis]
            have hne : (n + 1 == 0) = false := zO (Nat.succ_ne_zero n)
            simp [hne]
            exact Int.zero_mul r)
  have hpt := congrArg (fun φ => (LinMap.comp constEval φ).toFun (tmul (polyBasis 0) (1 : Int))) hinv
  erw [← qA, hzero] at hpt
  change (0 : Int) = zH (polyBasis 0) 0 * (1 : Int) at hpt
  rw [polyCoeff_basis] at hpt
  exact absurd hpt (by decide)

end OMA.S_mo_498672.Proof

theorem OMA.solution : type_of% @OMA.S_mo_498672.main :=
  ⟨OMA.S_mo_498672.Proof.part1_ZModRight_equiv,
   OMA.S_mo_498672.Proof.part2_ZComodLeft_equiv,
   OMA.S_mo_498672.Proof.part3_bijectiveAntipode_equiv,
   OMA.S_mo_498672.Proof.part4_positive_witness,
   OMA.S_mo_498672.Proof.part5_negative_witness_yd,
   OMA.S_mo_498672.Proof.part6_negative_witness_bialgebra⟩
