import OMAStatements.S_mo_187327

namespace OMA.S_mo_187327

universe u v w

/-! ## Section 1: QAlg, Koszul Sign, and LinEq Algebra -/

private lemma qh (R : QAlg.{u}) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma zl (R : QAlg.{u}) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private lemma qc (R : QAlg.{u}) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma zA (R : QAlg.{u}) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma qF (R : QAlg.{u}) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul a R.zero))) h1
  rw [R.add_assoc, R.add_neg, qh] at h2
  exact h2

private lemma qT (R : QAlg.{u}) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, qF]

private lemma zC (R : QAlg.{u}) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h1 : R.add (R.mul a b) (R.mul a (R.neg b)) = R.zero := by
    rw [← R.left_distrib, R.add_neg, qF]
  have h2 := congrArg (fun t => R.add (R.neg (R.mul a b)) t) h1
  rw [← R.add_assoc, zl, R.zero_add, qh] at h2
  exact h2

private lemma zu (R : QAlg.{u}) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, zC, R.mul_comm]

private lemma zk (R : QAlg.{u}) (a : R.Carrier) : R.neg (R.neg a) = a := by
  have h1 := congrArg (fun t => R.add t a) (zl R (R.neg a))
  rw [R.add_assoc, zl, qh, R.zero_add] at h1
  exact h1

private lemma qv (R : QAlg.{u}) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h1 : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) = R.zero := by
    rw [R.add_assoc, ← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc (R.neg a),
        R.add_neg, qh, R.add_neg]
  have h2 := congrArg (fun t => R.add (R.neg (R.add a b)) t) h1
  rw [← R.add_assoc, zl, R.zero_add, qh] at h2
  exact h2.symm

private lemma zS (R : QAlg.{u}) : R.neg R.zero = R.zero := by
  have h := R.zero_add (R.neg R.zero)
  rw [R.add_neg] at h
  exact h.symm

private lemma qalg_ofNat_eq_rec (R : QAlg.{u}) (n : Nat) :
    R.ofNat n = Nat.rec R.zero (fun _ acc => R.add acc R.one) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change R.add (R.ofNat k) R.one = R.add (Nat.rec R.zero (fun _ acc => R.add acc R.one) k) R.one
    rw [ih]

private lemma zG (R : QAlg.{u}) (n : Nat) (hn : n ≠ 0) :
    R.mul (R.ofNat n) (R.invNat n hn) = R.one := by
  rw [qalg_ofNat_eq_rec]
  exact R.mul_invNat n hn

private lemma qalg_ofNat_add (R : QAlg.{u}) (m n : Nat) :
    R.ofNat (m + n) = R.add (R.ofNat m) (R.ofNat n) := by
  induction n with
  | zero => simp [QAlg.ofNat, qh]
  | succ k ih =>
    change R.add (R.ofNat (m + k)) R.one = R.add (R.ofNat m) (R.add (R.ofNat k) R.one)
    rw [ih, R.add_assoc]

private lemma qu (R : QAlg.{u}) : R.ofInt 1 = R.one := by
  change R.add R.zero R.one = R.one
  exact R.zero_add R.one

private lemma qalg_ofInt_neg_one (R : QAlg.{u}) : R.ofInt (-1) = R.neg R.one := by
  change R.neg (R.add R.zero R.one) = R.neg R.one
  rw [R.zero_add]

private lemma ql (R : QAlg.{u}) (s₁ s₂ : Int)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    R.mul (R.ofInt s₁) (R.ofInt s₂) = R.ofInt (s₁ * s₂) := by
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · rw [qu, R.one_mul]; exact (qu R).symm
  · rw [qu, qalg_ofInt_neg_one, R.one_mul]; exact (qalg_ofInt_neg_one R).symm
  · rw [qalg_ofInt_neg_one, qu, qc]; exact (qalg_ofInt_neg_one R).symm
  · rw [qalg_ofInt_neg_one, zu, R.one_mul, zk]
    exact (qu R).symm

/-! ### Koszul Sign Lemmas -/

private lemma qL (a b : Int) :
    koszulSign a b = 1 ∨ koszulSign a b = -1 := by
  unfold koszulSign
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma qk (a b : Int) : koszulSign a b = koszulSign b a := by
  unfold koszulSign
  by_cases ha : a % 2 ≠ 0 <;> by_cases hb : b % 2 ≠ 0 <;> simp [ha, hb]

private lemma koszulSign_zero_left (b : Int) : koszulSign 0 b = 1 := by
  simp [koszulSign]

private lemma zO (a : Int) : koszulSign a 0 = 1 := by
  simp [koszulSign]

private lemma zM (a b : Int) : koszulSign a b * koszulSign a b = 1 := by
  rcases qL a b with h | h <;> rw [h] <;> decide

private lemma koszulSign_add_left (a b c : Int) :
    koszulSign (a + b) c = koszulSign a c * koszulSign b c := by
  unfold koszulSign
  have h : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    simp [h, ha, hb, hc]

private lemma qU (a b c : Int) :
    koszulSign a (b + c) = koszulSign a b * koszulSign a c := by
  rw [qk, koszulSign_add_left, qk b a, qk c a]

private lemma zV (A : GradedBasis.{v}) (u v : List A.Idx) :
    wordDeg A (u ++ v) = wordDeg A u + wordDeg A v := by
  induction u with
  | nil => simp [wordDeg]
  | cons a us ih => simp [wordDeg, ih, Int.add_assoc]

/-! ### LinEq and Lin.coeff Lemmas -/

private lemma qP {R : QAlg.{u}} {X : Type v} [DecidableEq X] (v : Lin R X) :
    LinEq v v := fun _ => rfl

private lemma qD {R : QAlg.{u}} {X : Type v} [DecidableEq X] {v w : Lin R X}
    (h : LinEq v w) : LinEq w v := fun x => (h x).symm

private lemma qA {R : QAlg.{u}} {X : Type v} [DecidableEq X] {u v w : Lin R X}
    (h1 : LinEq u v) (h2 : LinEq v w) : LinEq u w := fun x => (h1 x).trans (h2 x)

private lemma qb {R : QAlg.{u}} {X : Type v} [DecidableEq X] (x : X) :
    Lin.coeff (Lin.zero : Lin R X) x = R.zero := rfl

private lemma qM {R : QAlg.{u}} {X : Type v} [DecidableEq X] (y x : X) :
    Lin.coeff (Lin.single (R := R) y) x = if y = x then R.one else R.zero := by
  simp only [Lin.single, Lin.coeff]
  split
  · exact qh R R.one
  · rfl

private lemma qQ {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (u v : Lin R X) (x : X) :
    Lin.coeff (Lin.add u v) x = R.add (Lin.coeff u x) (Lin.coeff v x) := by
  induction u with
  | nil => simp [Lin.add, Lin.coeff, R.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨r, y⟩
    change Lin.coeff ((r, y) :: Lin.add tl v) x = _
    simp only [Lin.coeff]
    split
    · rw [ih, R.add_assoc]
    · exact ih

private lemma qJ {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (s : R.Carrier) (u : Lin R X) (x : X) :
    Lin.coeff (Lin.smul s u) x = R.mul s (Lin.coeff u x) := by
  induction u with
  | nil => simp [Lin.smul, Lin.coeff, qF]
  | cons hd tl ih =>
    rcases hd with ⟨r, y⟩
    change Lin.coeff ((R.mul s r, y) :: Lin.smul s tl) x = _
    simp only [Lin.coeff]
    split
    · rw [ih, R.left_distrib]
    · exact ih

private lemma zU {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (u : Lin R X) (x : X) :
    Lin.coeff (Lin.neg u) x = R.neg (Lin.coeff u x) := by
  rw [Lin.neg, qJ, zu, R.one_mul]

private lemma qi {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (u v : Lin R X) (x : X) :
    Lin.coeff (Lin.sub u v) x = R.add (Lin.coeff u x) (R.neg (Lin.coeff v x)) := by
  rw [Lin.sub, qQ, zU]

private lemma qO {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    {u₁ u₂ v₁ v₂ : Lin R X} (hu : LinEq u₁ u₂) (hv : LinEq v₁ v₂) :
    LinEq (Lin.add u₁ v₁) (Lin.add u₂ v₂) := fun x => by
  rw [qQ, qQ, hu x, hv x]

private lemma qG {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (s : R.Carrier) {u v : Lin R X} (h : LinEq u v) :
    LinEq (Lin.smul s u) (Lin.smul s v) := fun x => by
  rw [qJ, qJ, h x]

private lemma linEq_neg_congr {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    {u v : Lin R X} (h : LinEq u v) :
    LinEq (Lin.neg u) (Lin.neg v) :=
  qG (R.neg R.one) h

private lemma qy {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    {u₁ u₂ v₁ v₂ : Lin R X} (hu : LinEq u₁ u₂) (hv : LinEq v₁ v₂) :
    LinEq (Lin.sub u₁ v₁) (Lin.sub u₂ v₂) :=
  qO hu (linEq_neg_congr hv)

private lemma qY {R : QAlg.{u}} {X : Type v} {Y : Type w} [DecidableEq Y]
    (f : X → Lin R Y) (r : R.Carrier) (a : X) (tl : Lin R X) (y : Y) :
    Lin.coeff (Lin.lift f ((r, a) :: tl)) y =
    R.add (R.mul r (Lin.coeff (f a) y)) (Lin.coeff (Lin.lift f tl) y) := by
  simp only [Lin.lift, List.flatMap_cons]
  rw [show (Lin.smul r (f a) ++ tl.flatMap fun p => Lin.smul p.1 (f p.2)) =
      Lin.add (Lin.smul r (f a)) (Lin.lift f tl) from rfl]
  rw [qQ, qJ]; rfl

private def zh {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (g : X → R.Carrier) (l : Lin R X) : List X → R.Carrier
  | [] => R.zero
  | k :: ks => R.add (R.mul (Lin.coeff l k) (g k)) (zh g l ks)

private def zi {X : Type v} [DecidableEq X] : List X → List X
  | [] => []
  | x :: xs => if x ∈ xs then zi xs else x :: zi xs

private lemma zc {X : Type v} [DecidableEq X] (xs : List X) (x : X) :
    x ∈ zi xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [zi]
  | cons y ys ih =>
    simp only [zi]
    split
    · rename_i hy
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem y hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hy
        · exact hx'
    · simp only [List.mem_cons, ih]

private lemma zf {X : Type v} [DecidableEq X] (xs : List X) :
    (zi xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    simp only [zi]
    split
    · exact ih
    · rename_i hy
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      rw [zc]
      exact hy

private lemma sumKeysR_cons {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (g : X → R.Carrier) (r : R.Carrier) (a : X) (l : Lin R X) (ks : List X)
    (hnd : ks.Nodup) (ha : a ∈ ks) :
    zh g ((r, a) :: l) ks = R.add (R.mul r (g a)) (zh g l ks) := by
  induction ks with
  | nil => cases ha
  | cons k rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [zh, Lin.coeff]
    rcases Decidable.em (a = k) with rfl | hne
    · simp only [ite_true]
      have hrest : zh g ((r, a) :: l) rest = zh g l rest := by
        have ha_not : a ∉ rest := hnd'.1
        clear ih ha hnd hnd'
        induction rest with
        | nil => rfl
        | cons z zs ihz =>
          have hnez : a ≠ z := fun h => ha_not (h ▸ List.mem_cons_self)
          have hnotzs : a ∉ zs := fun h => ha_not (List.mem_cons_of_mem z h)
          simp only [zh, Lin.coeff, if_neg hnez]
          rw [ihz hnotzs]
      rw [hrest, zA, R.add_assoc]
    · simp only [if_neg hne]
      have ha' : a ∈ rest := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h hne
        · exact h
      rw [ih hnd'.2 ha', ← R.add_assoc, R.add_comm (R.mul (Lin.coeff l k) (g k)), R.add_assoc]

private lemma qm {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y]
    (f : X → Lin R Y) (y : Y) (l : Lin R X) (ks : List X)
    (hnd : ks.Nodup) (hcov : ∀ p ∈ l, p.2 ∈ ks) :
    zh (fun x => Lin.coeff (f x) y) l ks = Lin.coeff (Lin.lift f l) y := by
  induction l with
  | nil =>
    clear hnd hcov
    simp only [Lin.lift, List.flatMap_nil, Lin.coeff]
    induction ks with
    | nil => rfl
    | cons k rest ih =>
      simp only [zh, Lin.coeff, qT, R.zero_add]
      exact ih
  | cons hd tl ih =>
    rcases hd with ⟨r, a⟩
    have ha : a ∈ ks := hcov (r, a) List.mem_cons_self
    have hcov' : ∀ p ∈ tl, p.2 ∈ ks := fun p hp => hcov p (List.mem_cons_of_mem _ hp)
    rw [sumKeysR_cons _ r a tl ks hnd ha, ih hcov', qY]

private lemma qE {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y]
    (f : X → Lin R Y) {u v : Lin R X} (h : LinEq u v) :
    LinEq (Lin.lift f u) (Lin.lift f v) := by
  intro y
  let ks := zi (u.map Prod.snd ++ v.map Prod.snd)
  have hnd : ks.Nodup := zf _
  have hcu : ∀ p ∈ u, p.2 ∈ ks := fun p hp =>
    (zc _ _).mpr (List.mem_append_left _ (List.mem_map_of_mem hp))
  have hcv : ∀ p ∈ v, p.2 ∈ ks := fun p hp =>
    (zc _ _).mpr (List.mem_append_right _ (List.mem_map_of_mem hp))
  rw [← qm f y u ks hnd hcu,
      ← qm f y v ks hnd hcv]
  clear hnd hcu hcv
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [zh, h k, ih]

private lemma qH {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq Y]
    {f g : X → Lin R Y} (h : ∀ x, LinEq (f x) (g x)) (u : Lin R X) :
    LinEq (Lin.lift f u) (Lin.lift g u) := by
  induction u with
  | nil => intro y; rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, x⟩
    intro y
    rw [qY, qY, h x y, ih y]

private lemma qX {R : QAlg.{u}} {X : Type v} {Y : Type w} [DecidableEq Y]
    (f : X → Lin R Y) (u v : Lin R X) :
    LinEq (Lin.lift f (Lin.add u v)) (Lin.add (Lin.lift f u) (Lin.lift f v)) := by
  intro y
  simp only [Lin.lift, Lin.add, List.flatMap_append]

private lemma qN {R : QAlg.{u}} {X : Type v} {Y : Type w} [DecidableEq Y]
    (f : X → Lin R Y) (s : R.Carrier) (u : Lin R X) :
    LinEq (Lin.lift f (Lin.smul s u)) (Lin.smul s (Lin.lift f u)) := by
  induction u with
  | nil => intro y; rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, x⟩
    intro y
    change Lin.coeff (Lin.lift f ((R.mul s r, x) :: Lin.smul s tl)) y = _
    rw [qY, ih y, qJ, qJ, qY, R.left_distrib, R.mul_assoc]

private lemma linEq_lift_neg {R : QAlg.{u}} {X : Type v} {Y : Type w} [DecidableEq Y]
    (f : X → Lin R Y) (u : Lin R X) :
    LinEq (Lin.lift f (Lin.neg u)) (Lin.neg (Lin.lift f u)) :=
  qN f (R.neg R.one) u

private lemma zH {R : QAlg.{u}} {X : Type v} {Y : Type w} [DecidableEq Y]
    (f : X → Lin R Y) (u v : Lin R X) :
    LinEq (Lin.lift f (Lin.sub u v)) (Lin.sub (Lin.lift f u) (Lin.lift f v)) :=
  qA (qX f u (Lin.neg v))
    (qO (qP _) (linEq_lift_neg f v))

private lemma qB {R : QAlg.{u}} {X : Type v} {Y : Type w} [DecidableEq Y]
    (f : X → Lin R Y) (x : X) :
    LinEq (Lin.lift f (Lin.single x)) (f x) := by
  intro y
  rw [Lin.single, qY, R.one_mul]
  exact qh R _

private lemma qn {R : QAlg.{u}} {X : Type v} {Y : Type w} [DecidableEq Y]
    (f : X → Lin R Y) :
    LinEq (Lin.lift f Lin.zero) Lin.zero := fun _ => rfl

private lemma qC {R : QAlg.{u}} {X : Type v} {Y : Type w} {Z : Type x}
    [DecidableEq Z] (g : Y → Lin R Z) (f : X → Lin R Y) (u : Lin R X) :
    LinEq (Lin.lift g (Lin.lift f u)) (Lin.lift (fun x => Lin.lift g (f x)) u) := by
  induction u with
  | nil => intro z; rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, x⟩
    intro z
    have h1 : Lin.lift f ((r, x) :: tl) = Lin.add (Lin.smul r (f x)) (Lin.lift f tl) := rfl
    rw [h1, qX g _ _ z, qQ, qN g r (f x) z, qJ,
        ih z, qY]

private lemma linEq_lift_add_fn {R : QAlg.{u}} {X : Type v} {Y : Type w} [DecidableEq Y]
    (f g : X → Lin R Y) (u : Lin R X) :
    LinEq (Lin.lift (fun x => Lin.add (f x) (g x)) u)
          (Lin.add (Lin.lift f u) (Lin.lift g u)) := by
  induction u with
  | nil => intro y; simp [Lin.lift, Lin.add, Lin.coeff]
  | cons hd tl ih =>
    rcases hd with ⟨r, x⟩
    intro y
    rw [qY, qQ, R.left_distrib, ih y, qQ, qQ,
        qY, qY]
    rw [R.add_assoc, ← R.add_assoc (R.mul r (Lin.coeff (g x) y)),
        R.add_comm (R.mul r (Lin.coeff (g x) y)), R.add_assoc (Lin.coeff (Lin.lift f tl) y),
        ← R.add_assoc]

private lemma qj {R : QAlg.{u}} {X : Type v} {Y : Type w} [DecidableEq Y]
    (s : R.Carrier) (f : X → Lin R Y) (u : Lin R X) :
    LinEq (Lin.lift (fun x => Lin.smul s (f x)) u) (Lin.smul s (Lin.lift f u)) := by
  induction u with
  | nil => intro y; rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, x⟩
    intro y
    rw [qY, qJ, ih y, qJ, qJ, qY,
        R.left_distrib, ← R.mul_assoc, ← R.mul_assoc, R.mul_comm r s]

private lemma zp {R : QAlg.{u}} {X : Type v} {Y : Type w} [DecidableEq Y]
    (f g : X → Lin R Y) (u : Lin R X) :
    LinEq (Lin.lift (fun x => Lin.sub (f x) (g x)) u)
          (Lin.sub (Lin.lift f u) (Lin.lift g u)) := by
  refine qA (linEq_lift_add_fn f (fun x => Lin.neg (g x)) u) ?_
  exact qO (qP _) (qj (R.neg R.one) g u)

private lemma linEq_lift_zero_fn {R : QAlg.{u}} {X : Type v} {Y : Type w} [DecidableEq Y]
    (u : Lin R X) :
    LinEq (Lin.lift (fun _ : X => (Lin.zero : Lin R Y)) u) Lin.zero := by
  induction u with
  | nil => intro y; rfl
  | cons hd tl ih =>
    intro y
    rw [qY, qb, qF, R.zero_add, ih y]; rfl

private lemma zZ {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (u : Lin R X) :
    LinEq (Lin.lift (fun x => Lin.single x) u) u := by
  induction u with
  | nil => intro y; rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, a⟩
    intro y
    rw [qY, qM, ih y]
    simp only [Lin.coeff]
    split
    · rw [qc]
    · rw [qF, R.zero_add]

/-! ### Shuffle Ideal Closure Helpers -/

private lemma inShuffleIdeal_neg {R : QAlg.{u}} {A : GradedBasis.{v}} {n : Nat}
    {v : Lin R (Word A n)} (hv : InShuffleIdeal R A n v) :
    InShuffleIdeal R A n (Lin.neg v) :=
  InShuffleIdeal.smul (R.neg R.one) hv

private lemma inShuffleIdeal_sub {R : QAlg.{u}} {A : GradedBasis.{v}} {n : Nat}
    {u v : Lin R (Word A n)} (hu : InShuffleIdeal R A n u) (hv : InShuffleIdeal R A n v) :
    InShuffleIdeal R A n (Lin.sub u v) :=
  InShuffleIdeal.add hu (inShuffleIdeal_neg hv)

private lemma inShuffleIdeal2_neg {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    {v : Lin R (Word A p × Word A q)} (hv : InShuffleIdeal2 R A p q v) :
    InShuffleIdeal2 R A p q (Lin.neg v) :=
  InShuffleIdeal2.smul (R.neg R.one) hv

private lemma inShuffleIdeal2_sub {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    {u v : Lin R (Word A p × Word A q)}
    (hu : InShuffleIdeal2 R A p q u) (hv : InShuffleIdeal2 R A p q v) :
    InShuffleIdeal2 R A p q (Lin.sub u v) :=
  InShuffleIdeal2.add hu (inShuffleIdeal2_neg hv)

private lemma inShuffleIdeal2_tprod_left {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    {u : Lin R (Word A p)} (hu : InShuffleIdeal R A p u) (v : Lin R (Word A q)) :
    InShuffleIdeal2 R A p q (Lin.tprod u v) := by
  induction v with
  | nil =>
    refine InShuffleIdeal2.of_linEq ?_ InShuffleIdeal2.zero
    apply qD
    refine qA ?_ (linEq_lift_zero_fn u)
    exact qH (fun _ => qP _) u
  | cons hd tl ih =>
    rcases hd with ⟨r, b⟩
    have hsplit : LinEq (Lin.tprod u ((r, b) :: tl))
        (Lin.add (Lin.smul r (Lin.tprod u (Lin.single b))) (Lin.tprod u tl)) := by
      intro pair
      have h1 : LinEq (Lin.tprod u ((r, b) :: tl))
          (Lin.lift (fun x => Lin.add (Lin.smul r (Lin.single (x, b)))
            (Lin.lift (fun y => Lin.single (x, y)) tl)) u) := by
        apply qH; intro x y
        rw [qY, qQ, qJ]
      rw [h1 pair, linEq_lift_add_fn _ _ u pair, qQ, qQ,
          qj r _ u pair]
      have h2 : LinEq (Lin.tprod u (Lin.single b))
          (Lin.lift (fun x => Lin.single (x, b)) u) :=
        qH (fun x => qB (fun y => Lin.single (x, y)) b) u
      rw [qG r h2 pair]
      rfl
    exact InShuffleIdeal2.of_linEq (qD hsplit)
      (InShuffleIdeal2.add (InShuffleIdeal2.smul r (InShuffleIdeal2.left_sh hu b)) ih)

private lemma zv {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    (u : Lin R (Word A p)) {v : Lin R (Word A q)} (hv : InShuffleIdeal R A q v) :
    InShuffleIdeal2 R A p q (Lin.tprod u v) := by
  induction u with
  | nil => exact InShuffleIdeal2.zero
  | cons hd tl ih =>
    rcases hd with ⟨r, a⟩
    have hsplit : LinEq (Lin.tprod ((r, a) :: tl) v)
        (Lin.add (Lin.smul r (Lin.tprod (Lin.single a) v)) (Lin.tprod tl v)) := by
      intro pair
      show Lin.coeff (Lin.lift _ ((r, a) :: tl)) pair = _
      rw [qY, qQ, qJ]
      have h1 : LinEq (Lin.tprod (Lin.single a) v)
          (Lin.lift (fun y => Lin.single (a, y)) v) :=
        qB (fun x => Lin.lift (fun y => Lin.single (x, y)) v) a
      rw [h1 pair]; rfl
    exact InShuffleIdeal2.of_linEq (qD hsplit)
      (InShuffleIdeal2.add (InShuffleIdeal2.smul r (InShuffleIdeal2.right_sh a hv)) ih)

/-! ## Section 2: Shuffle-Deconcatenation Bialgebra and Pillar 1 -/

private lemma qf {R : QAlg.{u}} {A : GradedBasis.{v}} (w : List A.Idx) :
    shList R A w [] = Lin.single w := by
  cases w <;> simp [shList]

private lemma zK {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (c : X) (t : Lin R (List X)) (l : List X) :
    Lin.coeff (Lin.lift (fun w => Lin.single (c :: w)) t) l =
    match l with
    | [] => R.zero
    | d :: ds => if c = d then Lin.coeff t ds else R.zero := by
  induction t with
  | nil =>
    cases l with
    | nil => rfl
    | cons d ds => dsimp only; split <;> rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, w⟩
    rw [qY, qM, ih]
    cases l with
    | nil =>
      dsimp only
      rw [if_neg (by simp), qF, R.zero_add]
    | cons d ds =>
      dsimp only
      rcases Decidable.em (c = d) with rfl | hcd
      · rw [if_pos rfl]
        simp only [Lin.coeff]
        rcases Decidable.em (w = ds) with rfl | hne
        · simp only [ite_true, qc]
        · have hne' : (c :: w) ≠ (c :: ds) := fun hh => hne (List.cons.inj hh).2
          rw [if_neg hne', if_neg hne, qF, R.zero_add]; simp only [ite_true]
      · have hne' : (c :: w) ≠ (d :: ds) := fun hh => hcd (List.cons.inj hh).1
        rw [if_neg hne', if_neg hcd, qF, R.zero_add, if_neg hcd]

private lemma qz {R : QAlg.{u}} {A : GradedBasis.{v}}
    (u v l : List A.Idx) (h : l.length ≠ u.length + v.length) :
    Lin.coeff (shList R A u v) l = R.zero := by
  induction u generalizing v l with
  | nil =>
    rw [shList, qM]
    have hne : v ≠ l := fun heq => h (by rw [← heq]; simp)
    rw [if_neg hne]
  | cons a us ihu =>
    induction v generalizing l with
    | nil =>
      rw [qf, qM]
      have hne : a :: us ≠ l := fun heq => h (by rw [← heq]; simp)
      rw [if_neg hne]
    | cons b vs ihv =>
      rw [shList, qQ, qJ, zK, zK]
      cases l with
      | nil => dsimp only; rw [qF, R.zero_add]
      | cons d ds =>
        dsimp only
        have hlen1 : ds.length ≠ us.length + (b :: vs).length := by
          simp only [List.length_cons] at h ⊢; omega
        have hlen2 : ds.length ≠ (a :: us).length + vs.length := by
          simp only [List.length_cons] at h ⊢; omega
        have h1 : Lin.coeff (shList R A us (b :: vs)) ds = R.zero := ihu (b :: vs) ds hlen1
        have h2 : Lin.coeff (shList R A (a :: us) vs) ds = R.zero := ihv ds hlen2
        rw [h1, h2]
        split <;> split <;> simp [qF, R.zero_add]

private lemma shList_deg_zero {R : QAlg.{u}} {A : GradedBasis.{v}}
    (u v l : List A.Idx) (h : wordDeg A l ≠ wordDeg A u + wordDeg A v) :
    Lin.coeff (shList R A u v) l = R.zero := by
  induction u generalizing v l with
  | nil =>
    rw [shList, qM]
    have hne : v ≠ l := fun heq => h (by rw [← heq]; simp [wordDeg])
    rw [if_neg hne]
  | cons a us ihu =>
    induction v generalizing l with
    | nil =>
      rw [qf, qM]
      have hne : a :: us ≠ l := fun heq => h (by rw [← heq]; simp [wordDeg])
      rw [if_neg hne]
    | cons b vs ihv =>
      rw [shList, qQ, qJ, zK, zK]
      cases l with
      | nil => dsimp only; rw [qF, R.zero_add]
      | cons d ds =>
        dsimp only
        have ht1 : (if a = d then Lin.coeff (shList R A us (b :: vs)) ds else R.zero) = R.zero := by
          rcases Decidable.em (a = d) with rfl | had
          · rw [if_pos rfl]
            exact ihu (b :: vs) ds (by simp only [wordDeg] at h ⊢; omega)
          · rw [if_neg had]
        have ht2 : (if b = d then Lin.coeff (shList R A (a :: us) vs) ds else R.zero) = R.zero := by
          rcases Decidable.em (b = d) with rfl | hbd
          · rw [if_pos rfl]
            exact ihv ds (by simp only [wordDeg] at h ⊢; omega)
          · rw [if_neg hbd]
        rw [ht1, ht2, qF, R.zero_add]

/-- Deconcatenation on raw lists at split index p: takes words of length >= p and splits into (take p, drop p). -/
private def splitList (R : QAlg.{u}) {X : Type v} (p : Nat) (l : List X) :
    Lin R (List X × List X) :=
  Lin.single (l.take p, l.drop p)

/-- Key bialgebra sum: sum_{i=0}^{min(p, |u|)} (-1)^{|u.drop i| * |v.take (p-i)|}
    * shList (u.take i) (v.take (p-i)) (x) shList (u.drop i) (v.drop (p-i))
    for all i with i <= p, i <= |u|, p - i <= |v|. -/
private def qW (R : QAlg.{u}) (A : GradedBasis.{v}) (p : Nat)
    (u v : List A.Idx) : Lin R (List A.Idx × List A.Idx) :=
  let rec go : Nat → Lin R (List A.Idx × List A.Idx)
    | 0 =>
      if p ≤ v.length then
        Lin.smul (R.ofInt (koszulSign (wordDeg A u) (wordDeg A (v.take p))))
          (Lin.tprod (shList R A [] (v.take p)) (shList R A u (v.drop p)))
      else Lin.zero
    | i + 1 =>
      let prev := go i
      if i + 1 ≤ p ∧ i + 1 ≤ u.length ∧ p - (i + 1) ≤ v.length then
        Lin.add prev
          (Lin.smul (R.ofInt (koszulSign (wordDeg A (u.drop (i + 1))) (wordDeg A (v.take (p - (i + 1))))))
            (Lin.tprod (shList R A (u.take (i + 1)) (v.take (p - (i + 1))))
                       (shList R A (u.drop (i + 1)) (v.drop (p - (i + 1))))))
      else prev
  go p

private lemma qR {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y]
    (u : Lin R X) (v : Lin R Y) (x : X) (y : Y) :
    Lin.coeff (Lin.tprod u v) (x, y) = R.mul (Lin.coeff u x) (Lin.coeff v y) := by
  induction u with
  | nil => simp [Lin.tprod, Lin.lift, Lin.coeff, qT]
  | cons hd tl ih =>
    rcases hd with ⟨r, a⟩
    show Lin.coeff (Lin.lift (fun x' => Lin.lift (fun y' => Lin.single (x', y')) v) ((r, a) :: tl)) (x, y) = _
    rw [qY]; rw [show Lin.lift (fun x' => Lin.lift (fun y' => Lin.single (x', y')) v) tl = Lin.tprod tl v from rfl, ih]
    have hinner : Lin.coeff (Lin.lift (fun y' => Lin.single (a, y')) v) (x, y) =
        if a = x then Lin.coeff v y else R.zero := by
      clear ih
      induction v with
      | nil => split <;> rfl
      | cons hd2 tl2 ih2 =>
        rcases hd2 with ⟨s, b⟩
        rw [qY, qM, ih2]
        rcases Decidable.em (a = x) with rfl | hne
        · simp only [ite_true, Lin.coeff]
          rcases Decidable.em (b = y) with rfl | hne2
          · simp [qc]
          · have hne3 : (a, b) ≠ (a, y) := fun hh => hne2 (Prod.mk.inj hh).2
            rw [if_neg hne3, if_neg hne2, qF, R.zero_add]
        · have hne3 : (a, b) ≠ (x, y) := fun hh => hne (Prod.mk.inj hh).1
          rw [if_neg hne3, if_neg hne, qF, R.zero_add, if_neg hne]
    rw [hinner]
    simp only [Lin.coeff]
    split
    · rw [zA]
    · rw [qF, R.zero_add]

private lemma za {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (p : Nat) (t : Lin R (List X)) (l₁ l₂ : List X) :
    Lin.coeff (Lin.lift (splitList R p) t) (l₁, l₂) =
    if l₁.length = p then Lin.coeff t (l₁ ++ l₂) else
      if l₁.length < p ∧ l₂ = [] then Lin.coeff t l₁ else R.zero := by
  induction t with
  | nil =>
    split
    · rfl
    · split <;> rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, w⟩
    rw [qY, ih]
    simp only [splitList, qM]
    rcases Decidable.em (l₁.length = p) with hlp | hlp
    · rw [if_pos hlp, if_pos hlp]
      have hiff : (w.take p, w.drop p) = (l₁, l₂) ↔ w = l₁ ++ l₂ := by
        constructor
        · intro h
          have h1 := (Prod.mk.inj h).1
          have h2 := (Prod.mk.inj h).2
          rw [← h1, ← h2, List.take_append_drop]
        · intro h; subst h
          simp [List.take_left', List.drop_left', hlp]
      change R.add (R.mul r (if (w.take p, w.drop p) = (l₁, l₂) then R.one else R.zero)) (Lin.coeff tl (l₁ ++ l₂)) =
             if w = l₁ ++ l₂ then R.add r (Lin.coeff tl (l₁ ++ l₂)) else Lin.coeff tl (l₁ ++ l₂)
      rcases Decidable.em (w = l₁ ++ l₂) with hw | hw
      · rw [if_pos (hiff.mpr hw), if_pos hw, qc]
      · rw [if_neg (fun h => hw (hiff.mp h)), if_neg hw, qF, R.zero_add]
    · rw [if_neg hlp, if_neg hlp]
      rcases Decidable.em (l₁.length < p ∧ l₂ = []) with hcond | hnot
      · rcases hcond with ⟨hlt, hl2⟩
        subst hl2
        have hcond2 : l₁.length < p ∧ ([] : List X) = [] := ⟨hlt, rfl⟩
        rw [if_pos hcond2, if_pos hcond2]
        have hiff : (w.take p, w.drop p) = (l₁, []) ↔ w = l₁ := by
          constructor
          · intro h
            have h1 := (Prod.mk.inj h).1
            have h2 := (Prod.mk.inj h).2
            rw [← List.take_append_drop p w, h1, h2, List.append_nil]
          · intro h
            rw [h]
            have hle : l₁.length ≤ p := Nat.le_of_lt hlt
            simp [List.take_of_length_le hle, List.drop_of_length_le hle]
        change R.add (R.mul r (if (w.take p, w.drop p) = (l₁, []) then R.one else R.zero)) (Lin.coeff tl l₁) =
               if w = l₁ then R.add r (Lin.coeff tl l₁) else Lin.coeff tl l₁
        rcases Decidable.em (w = l₁) with hw | hw
        · rw [if_pos (hiff.mpr hw), if_pos hw, qc]
        · rw [if_neg (fun h => hw (hiff.mp h)), if_neg hw, qF, R.zero_add]
      · rw [if_neg hnot, if_neg hnot]
        have hne : (w.take p, w.drop p) ≠ (l₁, l₂) := by
          intro h
          have h1 := (Prod.mk.inj h).1
          have h2 := (Prod.mk.inj h).2
          rcases Decidable.em (p ≤ w.length) with hle | hgt
          · apply hlp; rw [← h1, List.length_take]; omega
          · apply hnot; refine ⟨?_, ?_⟩
            · rw [← h1, List.length_take]; omega
            · rw [← h2, List.drop_of_length_le (by omega)]
        rw [if_neg hne, qF, R.zero_add]

/-- Exact shuffle-deconcatenation bialgebra identity on lists:
    splitting shList u v at p equals shSplitSum p u v. -/
private lemma deconcat_shList {R : QAlg.{u}} {A : GradedBasis.{v}}
    (u v : List A.Idx) (p : Nat) (hp : p ≤ u.length + v.length) :
    LinEq (Lin.lift (splitList R p) (shList R A u v)) (qW R A p u v) := by
  induction p generalizing u v with
  | zero =>
    intro pair; rcases pair with ⟨l₁, l₂⟩
    rw [za]
    simp only [qW, qW.go, Nat.zero_le, ite_true, List.take_zero, List.drop_zero,
               wordDeg, zO, qu, qJ, R.one_mul,
               qR, shList, qM]
    rcases Decidable.em (l₁.length = 0) with hl1 | hl1
    · have hl1_nil : l₁ = [] := List.eq_nil_of_length_eq_zero hl1
      subst hl1_nil
      simp [R.one_mul]
    · have hl1_ne : [] ≠ l₁ := fun h => hl1 (by rw [← h]; rfl)
      have hnot : ¬ (l₁.length < 0 ∧ l₂ = []) := by omega
      rw [if_neg hl1, if_neg hnot, if_neg hl1_ne, qT]
  | succ p ihp =>
    intro pair; rcases pair with ⟨l₁, l₂⟩
    cases l₁ with
    | nil =>
      rw [za]
      simp only [List.length_nil]
      have hne0 : (0 : Nat) ≠ p + 1 := by omega
      rw [if_neg hne0]
      have hzero_lhs : (if 0 < p + 1 ∧ l₂ = [] then Lin.coeff (shList R A u v) [] else R.zero) = R.zero := by
        split
        · rename_i hcond
          exact qz u v [] (by simp; omega)
        · rfl
      rw [hzero_lhs]
      -- RHS also vanishes because every shList (u.take i) (v.take (p+1-i)) has length p+1 != 0
      symm
      have hgo : ∀ k, k ≤ p + 1 → Lin.coeff (qW.go R A (p + 1) u v k) ([], l₂) = R.zero := by
        intro k hk
        induction k with
        | zero =>
          simp only [qW.go]
          split
          · rename_i hvlen
            rw [qJ, qR]
            have h0 : Lin.coeff (shList R A [] (v.take (p + 1))) [] = R.zero := by
              rw [shList, qM]
              have hne : v.take (p + 1) ≠ [] := by
                intro heq
                have := congrArg List.length heq
                rw [List.length_take, List.length_nil] at this; omega
              rw [if_neg hne]
            rw [h0, qT, qF]
          · rfl
        | succ i ihi =>
          simp only [qW.go]
          split
          · rename_i hcond
            rw [qQ, ihi (by omega), R.zero_add, qJ, qR]
            have h0 : Lin.coeff (shList R A (u.take (i + 1)) (v.take (p + 1 - (i + 1)))) [] = R.zero :=
              qz _ _ [] (by rw [List.length_nil, List.length_take, List.length_take]; omega)
            rw [h0, qT, qF]
          · exact ihi (by omega)
      exact hgo (p + 1) (Nat.le_refl _)
    | cons d ds =>
      -- Check if (d :: ds).length = p + 1; if not, both sides are 0!
      rcases Decidable.em (ds.length = p) with hds | hds
      · -- Main case: (d :: ds).length = p + 1
        have hlen_eq : (d :: ds).length = p + 1 := by simp [hds]
        rw [za, if_pos hlen_eq]
        -- Case split on u and v!
        cases u with
        | nil =>
          cases v with
          | nil => simp at hp
          | cons b vs =>
            simp only [shList, qM, List.cons_append]
            -- On RHS, only i = 0 survives since u = []
            have hgo : ∀ k, k ≤ p + 1 →
                Lin.coeff (qW.go R A (p + 1) [] (b :: vs) k) (d :: ds, l₂) =
                Lin.coeff (qW.go R A (p + 1) [] (b :: vs) 0) (d :: ds, l₂) := by
              intro k hk
              induction k with
              | zero => rfl
              | succ i ihi =>
                simp only [qW.go, List.length_nil]
                have hfalse : ¬ (i + 1 ≤ p + 1 ∧ i + 1 ≤ 0 ∧ p + 1 - (i + 1) ≤ (b :: vs).length) := by omega
                rw [if_neg hfalse]
                exact ihi (by omega)
            rw [qW, hgo (p + 1) (Nat.le_refl _)]
            simp only [qW.go]
            have hpv : p + 1 ≤ (b :: vs).length := by simpa using hp
            rw [if_pos hpv, wordDeg, koszulSign_zero_left, qu, qJ, R.one_mul,
                qR, shList, shList, qM, qM]
            have hiff : (b :: vs) = d :: (ds ++ l₂) ↔
                (b :: vs).take (p + 1) = d :: ds ∧ (b :: vs).drop (p + 1) = l₂ := by
              constructor
              · intro heq; rw [heq]
                refine ⟨?_, ?_⟩
                · rw [show d :: (ds ++ l₂) = (d :: ds) ++ l₂ from rfl, List.take_left' hlen_eq]
                · rw [show d :: (ds ++ l₂) = (d :: ds) ++ l₂ from rfl, List.drop_left' hlen_eq]
              · rintro ⟨h1, h2⟩
                rw [← List.take_append_drop (p + 1) (b :: vs), h1, h2]; rfl
            rcases Decidable.em ((b :: vs) = d :: (ds ++ l₂)) with heq | heq
            · rcases hiff.mp heq with ⟨h1, h2⟩
              rw [if_pos heq, if_pos h1, if_pos h2, R.one_mul]
            · rw [if_neg heq]
              rcases Decidable.em ((b :: vs).take (p + 1) = d :: ds) with h1 | h1
              · have h2 : (b :: vs).drop (p + 1) ≠ l₂ := fun h2 => heq (hiff.mpr ⟨h1, h2⟩)
                rw [if_pos h1, if_neg h2, qF]
              · rw [if_neg h1, qT]
        | cons a us =>
          cases v with
          | nil =>
            simp only [qf, qM, List.cons_append]
            -- On RHS, only i = p + 1 survives since v = []
            have hgo : ∀ k, k ≤ p →
                Lin.coeff (qW.go R A (p + 1) (a :: us) [] k) (d :: ds, l₂) = R.zero := by
              intro k hk
              induction k with
              | zero =>
                simp only [qW.go, List.length_nil]
                have hf : ¬ (p + 1 ≤ 0) := by omega
                rw [if_neg hf]; rfl
              | succ i ihi =>
                simp only [qW.go, List.length_nil]
                have hf : ¬ (i + 1 ≤ p + 1 ∧ i + 1 ≤ (a :: us).length ∧ p + 1 - (i + 1) ≤ 0) := by omega
                rw [if_neg hf]
                exact ihi (by omega)
            rw [qW, qW.go]
            have hcond : p + 1 ≤ p + 1 ∧ p + 1 ≤ (a :: us).length ∧ p + 1 - (p + 1) ≤ ([] : List A.Idx).length := by
              simp at hp ⊢; omega
            rw [if_pos hcond, qQ, hgo p (Nat.le_refl _), R.zero_add]
            simp only [Nat.sub_self, List.take_zero, List.drop_zero, wordDeg, zO,
                       qu, qJ, R.one_mul, qR, qf, qM]
            have hiff : (a :: us) = d :: (ds ++ l₂) ↔
                (a :: us).take (p + 1) = d :: ds ∧ (a :: us).drop (p + 1) = l₂ := by
              constructor
              · intro heq; rw [heq]
                refine ⟨?_, ?_⟩
                · rw [show d :: (ds ++ l₂) = (d :: ds) ++ l₂ from rfl, List.take_left' hlen_eq]
                · rw [show d :: (ds ++ l₂) = (d :: ds) ++ l₂ from rfl, List.drop_left' hlen_eq]
              · rintro ⟨h1, h2⟩
                rw [← List.take_append_drop (p + 1) (a :: us), h1, h2]; rfl
            rcases Decidable.em ((a :: us) = d :: (ds ++ l₂)) with heq | heq
            · rcases hiff.mp heq with ⟨h1, h2⟩
              rw [if_pos heq, if_pos h1, if_pos h2, R.one_mul]
            · rw [if_neg heq]
              rcases Decidable.em ((a :: us).take (p + 1) = d :: ds) with h1 | h1
              · have h2 : (a :: us).drop (p + 1) ≠ l₂ := fun h2 => heq (hiff.mpr ⟨h1, h2⟩)
                rw [if_pos h1, if_neg h2, qF]
              · rw [if_neg h1, qT]
          | cons b vs =>
            -- Both u = a :: us and v = b :: vs are nonempty!
            -- LHS = coeff (shList (a :: us) (b :: vs)) (d :: (ds ++ l₂))
            --     = (if a = d then coeff (shList us (b :: vs)) (ds ++ l₂) else 0)
            --     + sgn(|b|, |a :: us|) * (if b = d then coeff (shList (a :: us) vs) (ds ++ l₂) else 0)
            rw [List.cons_append, shList, qQ, qJ,
                zK, zK]
            -- Rewrite the two terms using ihp!
            have hhp1 : p ≤ us.length + (b :: vs).length := by simp at hp ⊢; omega
            have hhp2 : p ≤ (a :: us).length + vs.length := by simp at hp ⊢; omega
            have h1 := ihp us (b :: vs) hhp1 (ds, l₂)
            have h2 := ihp (a :: us) vs hhp2 (ds, l₂)
            dsimp only
            rw [za, if_pos hds] at h1 h2
            rw [h1, h2]
            -- Now show RHS = (if a = d then shSplitSum p us (b :: vs) else 0)
            --              + sgn(|b|, |a :: us|) * (if b = d then shSplitSum p (a :: us) vs else 0)
            -- by induction on k <= p + 1 comparing shSplitSum.go (p+1) (a::us) (b::vs) k
            -- with (if a=d then go p us (b::vs) (k-1) else 0) + sgn * (if b=d then go p (a::us) vs k else 0)!
            have hsum_step : ∀ k, k ≤ p + 1 →
                Lin.coeff (qW.go R A (p + 1) (a :: us) (b :: vs) k) (d :: ds, l₂) =
                R.add
                  (match k with
                   | 0 => R.zero
                   | j + 1 => if a = d then Lin.coeff (qW.go R A p us (b :: vs) j) (ds, l₂) else R.zero)
                  (R.mul (R.ofInt (koszulSign (A.deg b) (wordDeg A (a :: us))))
                    (if b = d then Lin.coeff (qW.go R A p (a :: us) vs (min k p)) (ds, l₂) else R.zero)) := by
              intro k hk
              induction k with
              | zero =>
                simp only [Nat.min_eq_left (Nat.zero_le p), R.zero_add]
                simp only [qW.go, List.length_cons]
                have hiff : p + 1 ≤ vs.length + 1 ↔ p ≤ vs.length := by omega
                rcases Decidable.em (p ≤ vs.length) with hle | hgt
                · rw [if_pos (hiff.mpr hle), if_pos hle]
                  simp only [List.take_succ_cons, List.drop_succ_cons, qJ, qR, shList, qM]
                  rcases Decidable.em (b = d) with rfl | hbd
                  · simp only [ite_true]
                    have hiff2 : (b :: vs.take p) = (b :: ds) ↔ vs.take p = ds := by simp
                    rcases Decidable.em (vs.take p = ds) with hvs | hvs
                    · rw [if_pos (hiff2.mpr hvs), if_pos hvs, R.one_mul]
                      rw [← R.mul_assoc, ql R _ _ (qL _ _) (qL _ _)]
                      have hsign : koszulSign (wordDeg A (a :: us)) (wordDeg A (b :: vs.take p)) =
                          koszulSign (A.deg b) (wordDeg A (a :: us)) * koszulSign (wordDeg A (a :: us)) (wordDeg A (vs.take p)) := by
                        rw [wordDeg, wordDeg, qU, qk (A.deg a + wordDeg A us) (A.deg b), qU]
                      rw [hsign]
                    · rw [if_neg (fun hh => hvs (hiff2.mp hh)), if_neg hvs,
                          qT, qF, qF, qF]
                  · simp only [if_neg hbd, qF]
                    have hne : (b :: vs.take p) ≠ (d :: ds) := fun hh => hbd (List.cons.inj hh).1
                    rw [if_neg hne, qT, qF]
                · rw [if_neg (fun hh => hgt (hiff.mp hh)), if_neg hgt]
                  split <;> simp [qb, qF]
              | succ j ihj =>
                have hjle : j ≤ p := by omega
                rw [qW.go]
                -- Evaluate the (j+1)-th summand of go (p+1) (a::us) (b::vs)
                have hmin_j : min j p = j := Nat.min_eq_left hjle
                rw [hmin_j] at ihj
                -- Compare two cases: j < p vs j = p
                rcases Nat.lt_or_eq_of_le hjle with hjlt | hjp
                · -- j < p, so j + 1 <= p and min (j + 1) p = j + 1
                  have hmin_s : min (j + 1) p = j + 1 := Nat.min_eq_left (by omega)
                  rw [hmin_s]
                  have hcond_iff : (j + 1 ≤ p + 1 ∧ j + 1 ≤ (a :: us).length ∧ p + 1 - (j + 1) ≤ (b :: vs).length) ↔
                      (j ≤ us.length ∧ p - j ≤ vs.length + 1) := by
                    simp only [List.length_cons]; omega
                  have hcondA_iff : (j ≤ p ∧ j ≤ us.length ∧ p - j ≤ (b :: vs).length) ↔
                      (j ≤ us.length ∧ p - j ≤ vs.length + 1) := by
                    simp only [List.length_cons]; omega
                  have hcondB_iff : (j + 1 ≤ p ∧ j + 1 ≤ (a :: us).length ∧ p - (j + 1) ≤ vs.length) ↔
                      (j ≤ us.length ∧ p - j ≤ vs.length + 1) := by
                    simp only [List.length_cons]; omega
                  -- Notice p + 1 - (j + 1) = p - j >= 1!
                  have hpj_pos : p - j = (p - (j + 1)) + 1 := by omega
                  have hp1j : p + 1 - (j + 1) = (p - (j + 1)) + 1 := by omega
                  -- Simplify go p us (b::vs) j and go p (a::us) vs (j+1)
                  rcases Decidable.em (j ≤ us.length ∧ p - j ≤ vs.length + 1) with hok | hnok
                  · rw [if_pos (hcond_iff.mpr hok), qQ, ihj (by omega)]
                    -- Term j+1 of LHS:
                    -- take (j+1) (a::us) = a :: us.take j
                    -- take (p+1-(j+1)) (b::vs) = b :: vs.take (p-(j+1))
                    simp only [hp1j, List.take_succ_cons, List.drop_succ_cons, qJ, qR]
                    rw [shList, qQ, qJ, zK, zK,
                        zA, R.left_distrib]
                    -- First piece (a = d): matches the j-th term of go p us (b::vs)
                    -- Second piece (b = d): matches the (j+1)-th term of go p (a::us) vs
                    have hstepA : (if a = d then Lin.coeff (qW.go R A p us (b :: vs) j) (ds, l₂) else R.zero) =
                        R.add
                          (match j with
                           | 0 => R.zero
                           | m + 1 => if a = d then Lin.coeff (qW.go R A p us (b :: vs) m) (ds, l₂) else R.zero)
                          (R.mul (R.ofInt (koszulSign (wordDeg A (us.drop j)) (wordDeg A (b :: vs.take (p - (j + 1))))))
                            (R.mul (if a = d then Lin.coeff (shList R A (us.take j) (b :: vs.take (p - (j + 1)))) ds else R.zero)
                                   (Lin.coeff (shList R A (us.drop j) (vs.drop (p - (j + 1)))) l₂))) := by
                      cases j with
                      | zero =>
                        rw [R.zero_add]
                        simp only [qW.go, List.take_zero, List.drop_zero]
                        have hle_bvs : p ≤ (b :: vs).length := by simp only [List.length_cons]; omega
                        rw [if_pos hle_bvs]
                        have hp1 : p = (p - 1) + 1 := by omega
                        have htake : (b :: vs).take p = b :: vs.take (p - 1) := by
                          conv => lhs; rw [hp1]
                          rfl
                        have hdrop : (b :: vs).drop p = vs.drop (p - 1) := by
                          conv => lhs; rw [hp1]
                          rfl
                        rw [htake, hdrop]
                        rcases Decidable.em (a = d) with rfl | had
                        · simp only [ite_true, qJ, qR]
                        · simp only [if_neg had, qT, qF]
                      | succ m =>
                        simp only [qW.go]
                        have hcm : m + 1 ≤ p ∧ m + 1 ≤ us.length ∧ p - (m + 1) ≤ (b :: vs).length := by
                          simp only [List.length_cons]; omega
                        rw [if_pos hcm]
                        have hpm : p - (m + 1) = (p - (m + 1 + 1)) + 1 := by omega
                        rw [hpm, List.take_succ_cons, List.drop_succ_cons]
                        rcases Decidable.em (a = d) with rfl | had
                        · simp only [ite_true, qQ, qJ, qR]
                        · simp only [if_neg had, qT, qF, qh]
                    have hstepB :
                        R.mul (R.ofInt (koszulSign (A.deg b) (wordDeg A (a :: us))))
                          (if b = d then Lin.coeff (qW.go R A p (a :: us) vs (j + 1)) (ds, l₂) else R.zero) =
                        R.add
                          (R.mul (R.ofInt (koszulSign (A.deg b) (wordDeg A (a :: us))))
                            (if b = d then Lin.coeff (qW.go R A p (a :: us) vs j) (ds, l₂) else R.zero))
                          (R.mul (R.ofInt (koszulSign (wordDeg A (us.drop j)) (wordDeg A (b :: vs.take (p - (j + 1))))))
                            (R.mul (R.mul (R.ofInt (koszulSign (A.deg b) (wordDeg A (a :: us.take j))))
                              (if b = d then Lin.coeff (shList R A (a :: us.take j) (vs.take (p - (j + 1)))) ds else R.zero))
                              (Lin.coeff (shList R A (us.drop j) (vs.drop (p - (j + 1)))) l₂))) := by
                      simp only [qW.go]
                      rw [if_pos (hcondB_iff.mpr hok), List.take_succ_cons, List.drop_succ_cons]
                      rcases Decidable.em (b = d) with rfl | hbd
                      · simp only [ite_true, qQ, qJ, qR, R.left_distrib]
                        apply congrArg (R.add _)
                        -- Compare the Koszul signs!
                        -- LHS sign: sgn(|b|, |a::us|) * sgn(|us.drop j|, |vs.take (p-(j+1))|)
                        -- RHS sign: sgn(|us.drop j|, |b :: vs.take (p-(j+1))|) * sgn(|b|, |a :: us.take j|)
                        have hsign :
                            R.mul (R.ofInt (koszulSign (A.deg b) (wordDeg A (a :: us))))
                                  (R.ofInt (koszulSign (wordDeg A (us.drop j)) (wordDeg A (vs.take (p - (j + 1)))))) =
                            R.mul (R.ofInt (koszulSign (wordDeg A (us.drop j)) (wordDeg A (b :: vs.take (p - (j + 1))))))
                                  (R.ofInt (koszulSign (A.deg b) (wordDeg A (a :: us.take j)))) := by
                          rw [ql R _ _ (qL _ _) (qL _ _),
                              ql R _ _ (qL _ _) (qL _ _)]
                          apply congrArg R.ofInt
                          have hsplit_u : wordDeg A (a :: us) = wordDeg A (a :: us.take j) + wordDeg A (us.drop j) := by
                            have := congrArg (wordDeg A) (List.take_append_drop j us)
                            rw [zV] at this
                            simp [wordDeg, ← this, Int.add_assoc]
                          have h1 : koszulSign (A.deg b) (wordDeg A (a :: us)) =
                              koszulSign (A.deg b) (wordDeg A (a :: us.take j)) *
                              koszulSign (A.deg b) (wordDeg A (us.drop j)) := by
                            rw [hsplit_u, qU]
                          have h2 : koszulSign (wordDeg A (us.drop j)) (wordDeg A (b :: vs.take (p - (j + 1)))) =
                              koszulSign (A.deg b) (wordDeg A (us.drop j)) *
                              koszulSign (wordDeg A (us.drop j)) (wordDeg A (vs.take (p - (j + 1)))) := by
                            rw [wordDeg, qU, qk (wordDeg A (us.drop j)) (A.deg b)]
                          rw [h1, h2]
                          generalize koszulSign (A.deg b) (wordDeg A (a :: us.take j)) = x1
                          generalize koszulSign (A.deg b) (wordDeg A (us.drop j)) = x2
                          generalize koszulSign (wordDeg A (us.drop j)) (wordDeg A (vs.take (p - (j + 1)))) = x3
                          rw [Int.mul_assoc x1 x2 x3, Int.mul_comm x1 (x2 * x3)]
                        rw [← R.mul_assoc, ← R.mul_assoc]
                        conv => rhs; rw [← R.mul_assoc, ← R.mul_assoc]
                        rw [hsign]
                      · simp only [if_neg hbd, qF, qT, qh]
                    rw [hstepA, hstepB]
                    have hrearr : ∀ x1 y1 x2 y2 : R.Carrier,
                        R.add (R.add x1 y1) (R.add x2 y2) = R.add (R.add x1 x2) (R.add y1 y2) := by
                      intro x1 y1 x2 y2
                      rw [R.add_assoc, ← R.add_assoc y1 x2 y2, R.add_comm y1 x2, R.add_assoc x2 y1 y2, ← R.add_assoc]
                    dsimp only; cases j <;> exact hrearr _ _ _ _
                  · -- hnok: neither the (j+1)-th term of LHS nor the new terms of A, B exist
                    rw [if_neg (fun hh => hnok (hcond_iff.mp hh)), ihj (by omega)]
                    have hA : (if a = d then Lin.coeff (qW.go R A p us (b :: vs) j) (ds, l₂) else R.zero) =
                        match j with
                        | 0 => R.zero
                        | m + 1 => if a = d then Lin.coeff (qW.go R A p us (b :: vs) m) (ds, l₂) else R.zero := by
                      cases j with
                      | zero =>
                        simp only [qW.go]
                        have hf : ¬ (p ≤ (b :: vs).length) := by
                          intro hle; apply hnok; exact ⟨Nat.zero_le _, by simp at hle; omega⟩
                        rw [if_neg hf]; split <;> rfl
                      | succ m =>
                        simp only [qW.go]
                        have hf : ¬ (m + 1 ≤ p ∧ m + 1 ≤ us.length ∧ p - (m + 1) ≤ (b :: vs).length) := by
                          intro hh; apply hnok; exact hcondA_iff.mp hh
                        rw [if_neg hf]
                    have hB : Lin.coeff (qW.go R A p (a :: us) vs (j + 1)) (ds, l₂) =
                        Lin.coeff (qW.go R A p (a :: us) vs j) (ds, l₂) := by
                      simp only [qW.go]
                      rw [if_neg (fun hh => hnok (hcondB_iff.mp hh))]
                    simp only [hB]; rw [hA]; cases j <;> rfl
                · -- j = p: min (p + 1) p = p, so B doesn't add a new term, only A adds its j=p term!
                  subst j
                  have hmin_s : min (p + 1) p = p := Nat.min_eq_right (by omega)
                  rw [hmin_s]
                  have hcond_iff : (p + 1 ≤ p + 1 ∧ p + 1 ≤ (a :: us).length ∧ p + 1 - (p + 1) ≤ (b :: vs).length) ↔
                      p ≤ us.length := by
                    simp only [List.length_cons, Nat.sub_self]; omega
                  rcases Decidable.em (p ≤ us.length) with hle | hgt
                  · rw [if_pos (hcond_iff.mpr hle), qQ, ihj (by omega)]
                    simp only [Nat.sub_self, List.take_zero, List.drop_zero, List.take_succ_cons,
                               List.drop_succ_cons, wordDeg, zO, qu,
                               qJ, R.one_mul, qR, shList, qM]
                    have hstepA : (if a = d then Lin.coeff (qW.go R A p us (b :: vs) p) (ds, l₂) else R.zero) =
                        R.add
                          (match p with
                           | 0 => R.zero
                           | m + 1 => if a = d then Lin.coeff (qW.go R A p us (b :: vs) m) (ds, l₂) else R.zero)
                          (R.mul (if (a :: us.take p) = (d :: ds) then R.one else R.zero)
                                 (Lin.coeff (shList R A (us.drop p) (b :: vs)) l₂)) := by
                      cases p with
                      | zero =>
                        rw [R.zero_add]
                        simp only [qW.go, Nat.zero_le, ite_true, List.take_zero, List.drop_zero,
                                   wordDeg, zO, qu, qJ, R.one_mul,
                                   qR, shList, qM]
                        have hds_nil : ds = [] := List.eq_nil_of_length_eq_zero hds
                        subst hds_nil
                        rcases Decidable.em (a = d) with rfl | had
                        · simp [R.one_mul]
                        · simp [had, qT]
                      | succ m =>
                        simp only [qW.go]
                        have hcm : m + 1 ≤ m + 1 ∧ m + 1 ≤ us.length ∧ m + 1 - (m + 1) ≤ (b :: vs).length := by omega
                        rw [if_pos hcm, Nat.sub_self, List.take_zero, List.drop_zero, wordDeg,
                            zO, qu]
                        rcases Decidable.em (a = d) with rfl | had
                        · simp only [ite_true, qQ, qJ, R.one_mul, qR, qf, qM]
                          simp
                        · simp [had, qT, qh]
                    have hrearr3 : ∀ x y z : R.Carrier, R.add (R.add x y) z = R.add (R.add x z) y :=
                      fun x y z => by rw [R.add_assoc, R.add_comm y z, ← R.add_assoc]
                    rw [hstepA]
                    cases p <;> exact hrearr3 _ _ _
                  · rw [if_neg (fun hh => hgt (hcond_iff.mp hh)), ihj (by omega)]
                    dsimp only
                    cases p with
                    | zero => exact absurd (Nat.zero_le _) hgt
                    | succ m =>
                      congr 1
                      symm
                      simp only [qW.go]
                      have hf : ¬ (m + 1 ≤ m + 1 ∧ m + 1 ≤ us.length ∧ m + 1 - (m + 1) ≤ (b :: vs).length) := by omega
                      rw [if_neg hf]
            have hfinal := hsum_step (p + 1) (Nat.le_refl _)
            rw [Nat.min_eq_right (by omega)] at hfinal
            change _ = Lin.coeff (qW.go R A (p + 1) (a :: us) (b :: vs) (p + 1)) (d :: ds, l₂)
            rw [hfinal]
            rfl
      · -- (d :: ds).length != p + 1: both sides are 0!
        have hlen_ne : (d :: ds).length ≠ p + 1 := by simp; exact hds
        rw [za, if_neg hlen_ne]
        have hzero_lhs : (if (d :: ds).length < p + 1 ∧ l₂ = [] then Lin.coeff (shList R A u v) (d :: ds) else R.zero) = R.zero := by
          split
          · rename_i hcond
            exact qz u v (d :: ds) (by omega)
          · rfl
        rw [hzero_lhs]
        symm
        have hgo : ∀ k, k ≤ p + 1 → Lin.coeff (qW.go R A (p + 1) u v k) (d :: ds, l₂) = R.zero := by
          intro k hk
          induction k with
          | zero =>
            simp only [qW.go]
            split
            · rename_i hvlen
              rw [qJ, qR]
              have h0 : Lin.coeff (shList R A [] (v.take (p + 1))) (d :: ds) = R.zero :=
                qz _ _ (d :: ds) (by rw [List.length_nil, List.length_take]; omega)
              rw [h0, qT, qF]
            · rfl
          | succ i ihi =>
            simp only [qW.go]
            split
            · rename_i hcond
              rw [qQ, ihi (by omega), R.zero_add, qJ, qR]
              have h0 : Lin.coeff (shList R A (u.take (i + 1)) (v.take (p + 1 - (i + 1)))) (d :: ds) = R.zero :=
                qz _ _ (d :: ds) (by rw [List.length_take, List.length_take]; omega)
              rw [h0, qT, qF]
            · exact ihi (by omega)
        exact hgo (p + 1) (Nat.le_refl _)

/-! ## Section 2B: Pillar 1 Completion (Shuffle Ideal Preservation, Anti-Symmetry, Co-Jacobi) -/

private lemma zn {R : QAlg.{u}} {X : Type v} [DecidableEq X] (x : Lin R X) :
    LinEq (Lin.add x Lin.zero) x := fun z => by
  rw [qQ, qb, qh]

private lemma linEq_zero_add {R : QAlg.{u}} {X : Type v} [DecidableEq X] (x : Lin R X) :
    LinEq (Lin.add Lin.zero x) x := fun z => by
  rw [qQ, qb, R.zero_add]

private lemma linEq_add_comm {R : QAlg.{u}} {X : Type v} [DecidableEq X] (x y : Lin R X) :
    LinEq (Lin.add x y) (Lin.add y x) := fun z => by
  rw [qQ, qQ, R.add_comm]

private lemma qx {R : QAlg.{u}} {X : Type v} [DecidableEq X] (x y z : Lin R X) :
    LinEq (Lin.add (Lin.add x y) z) (Lin.add x (Lin.add y z)) := fun w => by
  simp only [qQ, R.add_assoc]

private lemma linEq_sub_self {R : QAlg.{u}} {X : Type v} [DecidableEq X] (x : Lin R X) :
    LinEq (Lin.sub x x) Lin.zero := fun z => by
  rw [qi, qb, R.add_neg]

private lemma zr {R : QAlg.{u}} {X : Type v} [DecidableEq X] (r : R.Carrier) :
    LinEq (Lin.smul r (Lin.zero : Lin R X)) Lin.zero := fun z => by
  rw [qJ, qb, qF]

private lemma linEq_zero_smul {R : QAlg.{u}} {X : Type v} [DecidableEq X] (x : Lin R X) :
    LinEq (Lin.smul R.zero x) Lin.zero := fun z => by
  rw [qJ, qb, qT]

private lemma zQ {R : QAlg.{u}} {X : Type v} [DecidableEq X] (x : Lin R X) :
    LinEq (Lin.smul R.one x) x := fun z => by
  rw [qJ, R.one_mul]

private lemma qp {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (r s : R.Carrier) (x : Lin R X) :
    LinEq (Lin.smul r (Lin.smul s x)) (Lin.smul (R.mul r s) x) := fun z => by
  rw [qJ, qJ, qJ, R.mul_assoc]

private lemma zW {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (r : R.Carrier) (x y : Lin R X) :
    LinEq (Lin.smul r (Lin.add x y)) (Lin.add (Lin.smul r x) (Lin.smul r y)) := fun z => by
  rw [qJ, qQ, qQ, qJ, qJ, R.left_distrib]

private lemma linEq_neg_neg {R : QAlg.{u}} {X : Type v} [DecidableEq X] (x : Lin R X) :
    LinEq (Lin.neg (Lin.neg x)) x := fun z => by
  rw [zU, zU, zk]

private lemma linEq_neg_smul {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (r : R.Carrier) (x : Lin R X) :
    LinEq (Lin.neg (Lin.smul r x)) (Lin.smul (R.neg r) x) := fun z => by
  rw [zU, qJ, qJ, zu]

private lemma linEq_smul_neg {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (r : R.Carrier) (x : Lin R X) :
    LinEq (Lin.smul r (Lin.neg x)) (Lin.neg (Lin.smul r x)) := fun z => by
  rw [qJ, zU, zU, qJ, zC]

private lemma linEq_neg_add {R : QAlg.{u}} {X : Type v} [DecidableEq X] (x y : Lin R X) :
    LinEq (Lin.neg (Lin.add x y)) (Lin.add (Lin.neg x) (Lin.neg y)) := fun z => by
  rw [zU, qQ, qQ, zU, zU, qv]

private lemma linEq_neg_sub {R : QAlg.{u}} {X : Type v} [DecidableEq X] (x y : Lin R X) :
    LinEq (Lin.neg (Lin.sub x y)) (Lin.sub y x) := fun z => by
  rw [zU, qi, qi, qv, zk, R.add_comm]

private lemma zD {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y]
    {x₁ x₂ : Lin R X} {y₁ y₂ : Lin R Y}
    (hx : LinEq x₁ x₂) (hy : LinEq y₁ y₂) :
    LinEq (Lin.tprod x₁ y₁) (Lin.tprod x₂ y₂) := fun p => by
  rw [qR, qR, hx p.1, hy p.2]

private lemma linEq_tprod_single {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y] (x : X) (y : Y) :
    LinEq (Lin.tprod (Lin.single (R := R) x) (Lin.single y)) (Lin.single (x, y)) := fun p => by
  rw [qR, qM, qM, qM]
  rcases p with ⟨a, b⟩
  rcases Decidable.em (x = a) with rfl | hxa <;> rcases Decidable.em (y = b) with rfl | hyb
  · simp [R.one_mul]
  · simp [hyb, qF]
  · simp [hxa, qT]
  · simp [hxa, hyb, qT]

private lemma linEq_tprod_zero_left {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y] (y : Lin R Y) :
    LinEq (Lin.tprod (Lin.zero : Lin R X) y) Lin.zero := fun p => by
  rw [qR, qb, qb, qT]

private lemma linEq_tprod_zero_right {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y] (x : Lin R X) :
    LinEq (Lin.tprod x (Lin.zero : Lin R Y)) Lin.zero := fun p => by
  rw [qR, qb, qb, qF]

private lemma linEq_tprod_add_left {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y] (x₁ x₂ : Lin R X) (y : Lin R Y) :
    LinEq (Lin.tprod (Lin.add x₁ x₂) y) (Lin.add (Lin.tprod x₁ y) (Lin.tprod x₂ y)) := fun p => by
  rw [qR, qQ, qQ, qR, qR, zA]

private lemma linEq_tprod_add_right {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y] (x : Lin R X) (y₁ y₂ : Lin R Y) :
    LinEq (Lin.tprod x (Lin.add y₁ y₂)) (Lin.add (Lin.tprod x y₁) (Lin.tprod x y₂)) := fun p => by
  rw [qR, qQ, qQ, qR, qR, R.left_distrib]

private lemma linEq_tprod_smul_left {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y] (r : R.Carrier) (x : Lin R X) (y : Lin R Y) :
    LinEq (Lin.tprod (Lin.smul r x) y) (Lin.smul r (Lin.tprod x y)) := fun p => by
  rw [qR, qJ, qJ, qR, R.mul_assoc]

private lemma linEq_tprod_smul_right {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y] (r : R.Carrier) (x : Lin R X) (y : Lin R Y) :
    LinEq (Lin.tprod x (Lin.smul r y)) (Lin.smul r (Lin.tprod x y)) := fun p => by
  rw [qR, qJ, qJ, qR, ← R.mul_assoc, R.mul_comm (Lin.coeff x p.1) r, R.mul_assoc]

private lemma zT {R : QAlg.{u}} {A : GradedBasis.{v}} {n : Nat}
    {x y : Lin R (Word A n)} (h : InShuffleIdeal R A n (Lin.sub x y)) :
    qLie x = qLie y :=
  Quot.sound h

private lemma zB {R : QAlg.{u}} {A : GradedBasis.{v}} {n : Nat}
    {x y : Lin R (Word A n)} (h : LinEq x y) :
    qLie x = qLie y :=
  zT (InShuffleIdeal.of_linEq
    (qD (qA (qy h (qP y)) (linEq_sub_self y)))
    InShuffleIdeal.zero)

private lemma qLie2_eq_of_sub_inIdeal2 {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    {x y : Lin R (Word A p × Word A q)} (h : InShuffleIdeal2 R A p q (Lin.sub x y)) :
    qLie2 x = qLie2 y :=
  Quot.sound h

private lemma qLie2_eq_of_linEq {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    {x y : Lin R (Word A p × Word A q)} (h : LinEq x y) :
    qLie2 x = qLie2 y :=
  qLie2_eq_of_sub_inIdeal2 (InShuffleIdeal2.of_linEq
    (qD (qA (qy h (qP y)) (linEq_sub_self y)))
    InShuffleIdeal2.zero)

private lemma qLie3_eq_of_linEq {R : QAlg.{u}} {A : GradedBasis.{v}} {p q r : Nat}
    {x y : Lin R (Word A p × Word A q × Word A r)} (h : LinEq x y) :
    qLie3 x = qLie3 y :=
  Quot.sound (InShuffleIdeal3.of_linEq
    (qD (qA (qy h (qP y)) (linEq_sub_self y)))
    InShuffleIdeal3.zero)

private lemma zd {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (r : R.Carrier) (x y : X) (xs : Lin R X) :
    Lin.coeff ((r, x) :: xs) y = R.add (if x = y then r else R.zero) (Lin.coeff xs y) := by
  simp only [Lin.coeff]
  rcases Decidable.em (x = y) with rfl | hne
  · simp
  · simp [hne, R.zero_add]

/-- Lift from List A.Idx to Word A n. -/
private def qa (R : QAlg.{u}) (A : GradedBasis.{v}) (n : Nat) :
    Lin R (List A.Idx) → Lin R (Word A n) :=
  Lin.lift (fun l => if h : l.length = n then Lin.single ⟨l, h⟩ else Lin.zero)

/-- Lift from List A.Idx x List A.Idx to Word A p x Word A q. -/
private def zN (R : QAlg.{u}) (A : GradedBasis.{v}) (p q : Nat) :
    Lin R (List A.Idx × List A.Idx) → Lin R (Word A p × Word A q) :=
  Lin.lift (fun pr =>
    if h : pr.1.length = p ∧ pr.2.length = q then
      Lin.single (⟨pr.1, h.1⟩, ⟨pr.2, h.2⟩)
    else Lin.zero)

private lemma qZ {R : QAlg.{u}} {A : GradedBasis.{v}} (n : Nat)
    (v : Lin R (List A.Idx)) (w : Word A n) :
    Lin.coeff (qa R A n v) w = Lin.coeff v w.1 := by
  induction v with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨r, l⟩
    unfold qa at ih ⊢
    rw [qY, zd, ih]
    congr 1
    by_cases hl : l.length = n
    · rw [dif_pos hl, qM]
      rcases Decidable.em (l = w.1) with hlw | hlw
      · have hweq : (⟨l, hl⟩ : Word A n) = w := Subtype.ext hlw
        rw [if_pos hweq, if_pos hlw, qc]
      · have hwne : (⟨l, hl⟩ : Word A n) ≠ w := fun h => hlw (congrArg Subtype.val h)
        rw [if_neg hwne, if_neg hlw, qF]
    · rw [dif_neg hl, qb, qF]
      have hlw : l ≠ w.1 := fun h => hl (by rw [h, w.2])
      rw [if_neg hlw]

private lemma zJ {R : QAlg.{u}} {A : GradedBasis.{v}} (p q : Nat)
    (v : Lin R (List A.Idx × List A.Idx)) (w : Word A p × Word A q) :
    Lin.coeff (zN R A p q v) w = Lin.coeff v (w.1.1, w.2.1) := by
  induction v with
  | nil => rfl
  | cons pr xs ih =>
    rcases pr with ⟨r, ⟨l₁, l₂⟩⟩
    unfold zN at ih ⊢
    rw [qY, zd, ih]
    congr 1
    by_cases hl : l₁.length = p ∧ l₂.length = q
    · rw [dif_pos hl, qM]
      rcases Decidable.em ((l₁, l₂) = (w.1.1, w.2.1)) with hlw | hlw
      · have h1 : l₁ = w.1.1 := congrArg Prod.fst hlw
        have h2 : l₂ = w.2.1 := congrArg Prod.snd hlw
        have hweq : ((⟨l₁, hl.1⟩, ⟨l₂, hl.2⟩) : Word A p × Word A q) = w :=
          Prod.ext (Subtype.ext h1) (Subtype.ext h2)
        rw [if_pos hweq, if_pos hlw, qc]
      · have hwne : ((⟨l₁, hl.1⟩, ⟨l₂, hl.2⟩) : Word A p × Word A q) ≠ w := by
          intro h
          apply hlw
          exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h)
        rw [if_neg hwne, if_neg hlw, qF]
    · rw [dif_neg hl, qb, qF]
      have hlw : (l₁, l₂) ≠ (w.1.1, w.2.1) := by
        intro h
        apply hl
        have h1 : l₁ = w.1.1 := congrArg Prod.fst h
        have h2 : l₂ = w.2.1 := congrArg Prod.snd h
        exact ⟨by rw [h1, w.1.2], by rw [h2, w.2.2]⟩
      rw [if_neg hlw]

private lemma zj {R : QAlg.{u}} {A : GradedBasis.{v}} {n : Nat}
    (u v : List A.Idx) (hu : 1 ≤ u.length) (hv : 1 ≤ v.length) (huv : u.length + v.length = n) :
    InShuffleIdeal R A n (qa R A n (shList R A u v)) := by
  have hgen := InShuffleIdeal.gen_sh (R := R) (A := A) u.length v.length hu hv huv ⟨u, rfl⟩ ⟨v, rfl⟩
  refine InShuffleIdeal.of_linEq ?_ hgen
  intro w
  subst huv
  rfl

private lemma deconcatLin_cast_shWord {R : QAlg.{u}} {A : GradedBasis.{v}}
    {a b p q : Nat} (hpq : a + b = p + q) (u : Word A a) (v : Word A b) :
    LinEq (deconcatLin R A p q (hpq ▸ shWord R A u v))
          (zN R A p q (qW R A p u.1 v.1)) := by
  have hdecon : LinEq (deconcatLin R A p q (hpq ▸ shWord R A u v))
      (zN R A p q (Lin.lift (splitList R p) (shList R A u.1 v.1))) := by
    intro w
    rw [zJ]
    have hsplit : Lin.coeff (Lin.lift (splitList R p) (shList R A u.1 v.1)) (w.1.1, w.2.1) =
        Lin.coeff (shList R A u.1 v.1) (w.1.1 ++ w.2.1) := by
      rw [za, if_pos w.1.2]
    rw [hsplit]
    have hcast : ∀ (m : Nat) (hm : m = p + q) (x : Lin R (Word A m)),
        Lin.coeff (deconcatLin R A p q (hm ▸ x)) w =
        Lin.coeff x ⟨w.1.1 ++ w.2.1, by rw [List.length_append, w.1.2, w.2.2, hm]⟩ := by
      intro m hm x
      subst hm
      induction x with
      | nil => rfl
      | cons pr xs ih =>
        rcases pr with ⟨r, z⟩
        unfold deconcatLin at ih ⊢
        rw [qY, zd, ih]
        simp only [deconcatWord, qM]
        congr 1
        have hiff : splitWord p q z = w ↔ z = ⟨w.1.1 ++ w.2.1, by rw [List.length_append, w.1.2, w.2.2]⟩ := by
          constructor
          · intro h
            apply Subtype.ext
            have h1 : z.1.take p = w.1.1 := congrArg (fun t => t.1.1) h
            have h2 : z.1.drop p = w.2.1 := congrArg (fun t => t.2.1) h
            change z.1 = w.1.1 ++ w.2.1
            rw [← h1, ← h2, List.take_append_drop]
          · intro h
            subst h
            apply Prod.ext
            · apply Subtype.ext
              change (w.1.1 ++ w.2.1).take p = w.1.1
              rw [List.take_append_of_le_length (by rw [w.1.2]; exact Nat.le_refl _)]
              exact List.take_of_length_le (by rw [w.1.2]; exact Nat.le_refl _)
            · apply Subtype.ext
              change (w.1.1 ++ w.2.1).drop p = w.2.1
              rw [List.drop_append_of_le_length (by rw [w.1.2]; exact Nat.le_refl _),
                  List.drop_eq_nil_of_le (by rw [w.1.2]; exact Nat.le_refl _), List.nil_append]
        rcases Decidable.em (splitWord p q z = w) with h1 | h1
        · rw [if_pos h1, if_pos (hiff.mp h1), qc]
        · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h)), qF]
    rw [hcast (a + b) hpq (shWord R A u v)]
    exact qZ (a + b) (shList R A u.1 v.1) _
  exact qA hdecon
    (qE _ (deconcat_shList u.1 v.1 p (by rw [u.2, v.2]; omega)))

private lemma zR {A : GradedBasis.{v}} {m n : Nat} (h : m = n) (u : Word A m) :
    (h ▸ u : Word A n).1 = u.1 := by
  subst h; rfl

private def zb (R : QAlg.{u}) (A : GradedBasis.{v})
    {a b : Nat} (p q : Nat) (hpq : a + b = p + q) (u : Word A a) (v : Word A b) :
    Lin R (Word A p × Word A q) :=
  Lin.add
    (if ha : a = p then
      Lin.single (ha ▸ u, (by omega : b = q) ▸ v)
     else Lin.zero)
    (if hb : b = p then
      Lin.smul (R.ofInt (koszulSign (wordDeg A u.1) (wordDeg A v.1)))
        (Lin.single (hb ▸ v, (by omega : a = q) ▸ u))
     else Lin.zero)

private lemma zt {R : QAlg.{u}} {A : GradedBasis.{v}}
    {a b p q : Nat} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq : a + b = p + q) (u : Word A a) (v : Word A b) :
    InShuffleIdeal2 R A p q
      (Lin.sub (deconcatLin R A p q (hpq ▸ shWord R A u v))
               (zb R A p q hpq u v)) := by
  refine InShuffleIdeal2.of_linEq
    (qy (qD (deconcatLin_cast_shWord hpq u v)) (qP _)) ?_
  have hgo : ∀ k, k ≤ p →
      InShuffleIdeal2 R A p q
        (Lin.sub
          (zN R A p q (qW.go R A p u.1 v.1 k))
          (Lin.add
            (if ha : a = p ∧ k = p then
              Lin.single (ha.1 ▸ u, (by omega : b = q) ▸ v)
             else Lin.zero)
            (if hb : b = p then
              Lin.smul (R.ofInt (koszulSign (wordDeg A u.1) (wordDeg A v.1)))
                (Lin.single (hb ▸ v, (by omega : a = q) ▸ u))
             else Lin.zero))) := by
    intro k hk
    induction k with
    | zero =>
      simp only [qW.go]
      have hfalse : ¬ (a = p ∧ 0 = p) := by omega
      rw [dif_neg hfalse]
      by_cases hpb : p ≤ v.1.length
      · rw [if_pos hpb]
        by_cases hbp : b = p
        · rw [dif_pos hbp]
          refine InShuffleIdeal2.of_linEq ?_ InShuffleIdeal2.zero
          intro w
          rw [qb, qi, zJ, qJ, qR,
              qQ, qb, R.zero_add, qJ, qM]
          have htake : v.1.take p = v.1 := by
            exact List.take_of_length_le (by rw [v.2]; omega)
          have hdrop : v.1.drop p = [] := by
            rw [List.drop_eq_nil_iff, v.2]; omega
          rw [htake, hdrop, qf]
          simp only [shList, qM, qk (wordDeg A u.1) (wordDeg A v.1)]
          have hbeq : (v.1 = w.1.1 ∧ u.1 = w.2.1) ↔
              ((hbp ▸ v, (by omega : a = q) ▸ u) : Word A p × Word A q) = w := by
            constructor
            · rintro ⟨h1, h2⟩
              apply Prod.ext
              · apply Subtype.ext; rw [zR]; exact h1
              · apply Subtype.ext; rw [zR]; exact h2
            · intro h
              constructor
              · rw [← zR hbp v]; exact congrArg (fun z => z.1.1) h
              · rw [← zR (by omega : a = q) u]; exact congrArg (fun z => z.2.1) h
          rcases Decidable.em (v.1 = w.1.1) with h1 | h1 <;> rcases Decidable.em (u.1 = w.2.1) with h2 | h2
          · rw [if_pos h1, if_pos h2, if_pos (hbeq.mp ⟨h1, h2⟩), R.one_mul, qc, R.add_neg]
          · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hbeq.mpr h).2),
                qF, qF, zS, R.zero_add]
          · rw [if_neg h1, if_neg (fun h => h1 (hbeq.mpr h).1),
                qT, qF, zS, R.zero_add]
          · rw [if_neg h1, if_neg (fun h => h1 (hbeq.mpr h).1),
                qT, qF, zS, R.zero_add]
        · rw [dif_neg hbp]
          have hlin : LinEq
              (Lin.sub (zN R A p q (Lin.smul (R.ofInt (koszulSign (wordDeg A u.1) (wordDeg A (v.1.take p))))
                (Lin.tprod (shList R A [] (v.1.take p)) (shList R A u.1 (v.1.drop p)))))
                (Lin.add Lin.zero Lin.zero))
              (Lin.smul (R.ofInt (koszulSign (wordDeg A u.1) (wordDeg A (v.1.take p))))
                (Lin.tprod (qa R A p (shList R A [] (v.1.take p)))
                           (qa R A q (shList R A u.1 (v.1.drop p))))) := by
            intro w
            rw [qi, qQ, qb, R.zero_add, zS, qh,
                zJ, qJ, qR, qJ, qR,
                qZ, qZ]
          refine InShuffleIdeal2.of_linEq (qD hlin) ?_
          apply InShuffleIdeal2.smul
          apply zv
          exact zj u.1 (v.1.drop p) (by rw [u.2]; omega)
            (by rw [List.length_drop, v.2]; omega)
            (by rw [u.2, List.length_drop, v.2]; omega)
      · rw [if_neg hpb]
        have hbp : b ≠ p := by intro h; apply hpb; rw [v.2, h]; exact Nat.le_refl _
        rw [dif_neg hbp]
        refine InShuffleIdeal2.of_linEq ?_ InShuffleIdeal2.zero
        intro w
        simp only [qb, qi, zJ, qQ, R.zero_add, zS]
    | succ i ih =>
      simp only [qW.go]
      have hprev_false : ¬ (a = p ∧ i = p) := by omega
      have ih' := ih (by omega)
      rw [dif_neg hprev_false] at ih'
      by_cases hcond : i + 1 ≤ p ∧ i + 1 ≤ u.1.length ∧ p - (i + 1) ≤ v.1.length
      · rw [if_pos hcond]
        by_cases hbi : a = p ∧ i + 1 = p
        · rw [dif_pos hbi]
          have hsub_eq : LinEq
              (Lin.sub
                (zN R A p q (Lin.add (qW.go R A p u.1 v.1 i)
                  (Lin.smul (R.ofInt (koszulSign (wordDeg A (u.1.drop (i + 1))) (wordDeg A (v.1.take (p - (i + 1))))))
                    (Lin.tprod (shList R A (u.1.take (i + 1)) (v.1.take (p - (i + 1))))
                               (shList R A (u.1.drop (i + 1)) (v.1.drop (p - (i + 1))))))))
                (Lin.add (Lin.single (hbi.1 ▸ u, (by omega : b = q) ▸ v))
                  (if hb : b = p then
                    Lin.smul (R.ofInt (koszulSign (wordDeg A u.1) (wordDeg A v.1)))
                      (Lin.single (hb ▸ v, (by omega : a = q) ▸ u))
                   else Lin.zero)))
              (Lin.sub
                (zN R A p q (qW.go R A p u.1 v.1 i))
                (Lin.add Lin.zero
                  (if hb : b = p then
                    Lin.smul (R.ofInt (koszulSign (wordDeg A u.1) (wordDeg A v.1)))
                      (Lin.single (hb ▸ v, (by omega : a = q) ▸ u))
                   else Lin.zero))) := by
            intro w
            rw [qi, qi, zJ, zJ, qQ,
                qQ, qQ, qb, R.zero_add, qv]
            have hterm : Lin.coeff
                (Lin.smul (R.ofInt (koszulSign (wordDeg A (u.1.drop (i + 1))) (wordDeg A (v.1.take (p - (i + 1))))))
                  (Lin.tprod (shList R A (u.1.take (i + 1)) (v.1.take (p - (i + 1))))
                             (shList R A (u.1.drop (i + 1)) (v.1.drop (p - (i + 1))))))
                (w.1.1, w.2.1) =
                Lin.coeff (Lin.single (R := R) (hbi.1 ▸ u, (by omega : b = q) ▸ v)) w := by
              have hsub0 : p - (i + 1) = 0 := by omega
              rw [hsub0, List.take_zero, List.drop_zero]
              have hutake : u.1.take (i + 1) = u.1 :=
                List.take_of_length_le (by rw [u.2]; omega)
              have hudrop : u.1.drop (i + 1) = [] := by
                rw [List.drop_eq_nil_iff, u.2]; omega
              rw [hutake, hudrop, qf]
              simp only [shList, wordDeg, zO, qu, qJ,
                         R.one_mul, qR, qM]
              have haeq : (u.1 = w.1.1 ∧ v.1 = w.2.1) ↔
                  ((hbi.1 ▸ u, (by omega : b = q) ▸ v) : Word A p × Word A q) = w := by
                constructor
                · rintro ⟨h1, h2⟩
                  apply Prod.ext
                  · apply Subtype.ext; rw [zR]; exact h1
                  · apply Subtype.ext; rw [zR]; exact h2
                · intro h
                  constructor
                  · rw [← zR hbi.1 u]; exact congrArg (fun z => z.1.1) h
                  · rw [← zR (by omega : b = q) v]; exact congrArg (fun z => z.2.1) h
              rcases Decidable.em (u.1 = w.1.1) with h1 | h1 <;> rcases Decidable.em (v.1 = w.2.1) with h2 | h2
              · rw [if_pos h1, if_pos h2, if_pos (haeq.mp ⟨h1, h2⟩), R.one_mul]
              · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (haeq.mpr h).2), qF]
              · rw [if_neg h1, if_neg (fun h => h1 (haeq.mpr h).1), qT]
              · rw [if_neg h1, if_neg (fun h => h1 (haeq.mpr h).1), qT]
            rw [hterm]
            rw [R.add_assoc, ← R.add_assoc (Lin.coeff _ w), R.add_neg, R.zero_add]
          exact InShuffleIdeal2.of_linEq (qD hsub_eq) ih'
        · rw [dif_neg hbi]
          have hsplit_eq : LinEq
              (Lin.sub
                (zN R A p q (Lin.add (qW.go R A p u.1 v.1 i)
                  (Lin.smul (R.ofInt (koszulSign (wordDeg A (u.1.drop (i + 1))) (wordDeg A (v.1.take (p - (i + 1))))))
                    (Lin.tprod (shList R A (u.1.take (i + 1)) (v.1.take (p - (i + 1))))
                               (shList R A (u.1.drop (i + 1)) (v.1.drop (p - (i + 1))))))))
                (Lin.add Lin.zero
                  (if hb : b = p then
                    Lin.smul (R.ofInt (koszulSign (wordDeg A u.1) (wordDeg A v.1)))
                      (Lin.single (hb ▸ v, (by omega : a = q) ▸ u))
                   else Lin.zero)))
              (Lin.add
                (Lin.sub
                  (zN R A p q (qW.go R A p u.1 v.1 i))
                  (Lin.add Lin.zero
                    (if hb : b = p then
                      Lin.smul (R.ofInt (koszulSign (wordDeg A u.1) (wordDeg A v.1)))
                        (Lin.single (hb ▸ v, (by omega : a = q) ▸ u))
                     else Lin.zero)))
                (Lin.smul (R.ofInt (koszulSign (wordDeg A (u.1.drop (i + 1))) (wordDeg A (v.1.take (p - (i + 1))))))
                  (Lin.tprod (qa R A p (shList R A (u.1.take (i + 1)) (v.1.take (p - (i + 1)))))
                             (qa R A q (shList R A (u.1.drop (i + 1)) (v.1.drop (p - (i + 1)))))))) := by
            intro w
            simp only [qi, qQ, zJ, qJ, qR]
            rw [qR, qZ, qZ, R.add_assoc, R.add_comm (R.mul _ _), ← R.add_assoc]
          refine InShuffleIdeal2.of_linEq (qD hsplit_eq) (InShuffleIdeal2.add ih' ?_)
          apply InShuffleIdeal2.smul
          by_cases hlt : i + 1 < p
          · apply inShuffleIdeal2_tprod_left
            exact zj (u.1.take (i + 1)) (v.1.take (p - (i + 1)))
              (by rw [List.length_take]; omega)
              (by rw [List.length_take]; omega)
              (by rw [List.length_take, List.length_take]; omega)
          · have hip : i + 1 = p := by omega
            have ha_gt : p < a := by
              have hne : a ≠ p := fun h => hbi ⟨h, hip⟩
              rw [u.2] at hcond; omega
            apply zv
            exact zj (u.1.drop (i + 1)) (v.1.drop (p - (i + 1)))
              (by rw [List.length_drop, u.2]; omega)
              (by rw [List.length_drop, v.2]; omega)
              (by rw [List.length_drop, List.length_drop, u.2, v.2]; omega)
      · rw [if_neg hcond]
        have hbi : ¬ (a = p ∧ i + 1 = p) := by
          rintro ⟨hap, hip⟩
          apply hcond
          refine ⟨by omega, by rw [u.2]; omega, by omega⟩
        rw [dif_neg hbi]
        exact ih'
  have hfinal := hgo p (Nat.le_refl p)
  refine InShuffleIdeal2.of_linEq ?_ hfinal
  intro w
  simp only [zb]
  simp only [and_true]
  by_cases ha : a = p
  · rw [dif_pos ha]; rfl
  · rw [dif_neg ha]; rfl

private lemma zo {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    (t : Lin R (Word A p × Word A q)) (pr : Word A q × Word A p) :
    Lin.coeff (twistLin R A t) pr =
    R.mul (R.ofInt (koszulSign (wordDeg A pr.2.1) (wordDeg A pr.1.1)))
      (Lin.coeff t (pr.2, pr.1)) := by
  induction t with
  | nil => simp [twistLin, Lin.lift, Lin.coeff, qF]
  | cons pair rest ihr =>
    rcases pair with ⟨r, ⟨a₁, b₁⟩⟩
    unfold twistLin at ihr ⊢
    rw [qY, zd, ihr, twistWord, qJ, qM, R.left_distrib]
    congr 1
    rcases Decidable.em ((b₁, a₁) = pr) with h1 | h1
    · have h2 : (a₁, b₁) = (pr.2, pr.1) := by
        cases pr; simp only [Prod.mk.injEq] at h1 ⊢; exact ⟨h1.2, h1.1⟩
      rw [if_pos h1, if_pos h2, qc, R.mul_comm]
      have ha1 : a₁ = pr.2 := congrArg Prod.fst h2
      have hb1 : b₁ = pr.1 := congrArg Prod.snd h2
      rw [ha1, hb1]
    · have h2 : (a₁, b₁) ≠ (pr.2, pr.1) := by
        intro h; apply h1; cases pr; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
      rw [if_neg h1, if_neg h2, qF, qF, qF]

private lemma inShuffleIdeal2_twist {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    {x : Lin R (Word A p × Word A q)} (hx : InShuffleIdeal2 R A p q x) :
    InShuffleIdeal2 R A q p (twistLin R A x) := by
  induction hx with
  | of_linEq h _ ih =>
    exact InShuffleIdeal2.of_linEq (qE _ h) ih
  | zero =>
    exact InShuffleIdeal2.of_linEq (qD (qn _)) InShuffleIdeal2.zero
  | add _ _ ih1 ih2 =>
    exact InShuffleIdeal2.of_linEq (qD (qX _ _ _)) (InShuffleIdeal2.add ih1 ih2)
  | smul r _ ih =>
    exact InShuffleIdeal2.of_linEq (qD (qN _ _ _)) (InShuffleIdeal2.smul r ih)
  | @left_sh u hu v =>
    have htw : ∀ (u' : Lin R (Word A p)), InShuffleIdeal R A p u' →
        InShuffleIdeal2 R A q p (twistLin R A (Lin.tprod u' (Lin.single v))) := by
      intro u' hu'
      induction hu' with
      | of_linEq h _ ih =>
        exact InShuffleIdeal2.of_linEq (qE _ (zD h (qP _))) ih
      | zero =>
        exact InShuffleIdeal2.of_linEq
          (qD (qA (qE _ (linEq_tprod_zero_left _)) (qn _)))
          InShuffleIdeal2.zero
      | add _ _ ih1 ih2 =>
        exact InShuffleIdeal2.of_linEq
          (qD (qA (qE _ (linEq_tprod_add_left _ _ _)) (qX _ _ _)))
          (InShuffleIdeal2.add ih1 ih2)
      | smul r _ ih =>
        exact InShuffleIdeal2.of_linEq
          (qD (qA (qE _ (linEq_tprod_smul_left _ _ _)) (qN _ _ _)))
          (InShuffleIdeal2.smul r ih)
      | gen_sh c d hc hd hcd x y =>
        have hhom : LinEq
            (twistLin R A (Lin.tprod (hcd ▸ shWord R A x y) (Lin.single v)))
            (Lin.smul (R.ofInt (koszulSign (wordDeg A x.1 + wordDeg A y.1) (wordDeg A v.1)))
              (Lin.tprod (Lin.single v) (hcd ▸ shWord R A x y))) := by
          intro pr
          rw [zo, qR, qJ, qR, qM]
          rcases Decidable.em (v = pr.1) with rfl | hvp
          · rw [if_pos rfl, qc, R.one_mul]
            rcases Decidable.em (wordDeg A pr.2.1 = wordDeg A x.1 + wordDeg A y.1) with hdeg | hdeg
            · rw [hdeg]
            · have h0 : Lin.coeff (hcd ▸ shWord R A x y) pr.2 = R.zero := by
                have hcast_sh : ∀ (m : Nat) (hm : c + d = m) (z : Word A m),
                    Lin.coeff (hm ▸ shWord R A x y) z = Lin.coeff (shList R A x.1 y.1) z.1 := by
                  intro m hm z; subst hm; exact qZ (c + d) (shList R A x.1 y.1) z
                rw [hcast_sh p hcd pr.2]
                exact shList_deg_zero x.1 y.1 pr.2.1 hdeg
              rw [h0, qF, qF]
          · rw [if_neg hvp, qF, qF, qT, qF]
        refine InShuffleIdeal2.of_linEq (qD hhom) ?_
        exact InShuffleIdeal2.smul _ (InShuffleIdeal2.right_sh v (InShuffleIdeal.gen_sh c d hc hd hcd x y))
    exact htw u hu
  | @right_sh u v hv =>
    have htw : ∀ (v' : Lin R (Word A q)), InShuffleIdeal R A q v' →
        InShuffleIdeal2 R A q p (twistLin R A (Lin.tprod (Lin.single u) v')) := by
      intro v' hv'
      induction hv' with
      | of_linEq h _ ih =>
        exact InShuffleIdeal2.of_linEq (qE _ (zD (qP _) h)) ih
      | zero =>
        exact InShuffleIdeal2.of_linEq
          (qD (qA (qE _ (linEq_tprod_zero_right _)) (qn _)))
          InShuffleIdeal2.zero
      | add _ _ ih1 ih2 =>
        exact InShuffleIdeal2.of_linEq
          (qD (qA (qE _ (linEq_tprod_add_right _ _ _)) (qX _ _ _)))
          (InShuffleIdeal2.add ih1 ih2)
      | smul r _ ih =>
        exact InShuffleIdeal2.of_linEq
          (qD (qA (qE _ (linEq_tprod_smul_right _ _ _)) (qN _ _ _)))
          (InShuffleIdeal2.smul r ih)
      | gen_sh c d hc hd hcd x y =>
        have hhom : LinEq
            (twistLin R A (Lin.tprod (Lin.single u) (hcd ▸ shWord R A x y)))
            (Lin.smul (R.ofInt (koszulSign (wordDeg A u.1) (wordDeg A x.1 + wordDeg A y.1)))
              (Lin.tprod (hcd ▸ shWord R A x y) (Lin.single u))) := by
          intro pr
          rw [zo, qR, qJ, qR, qM]
          rcases Decidable.em (u = pr.2) with rfl | hup
          · rw [if_pos rfl, R.one_mul, qc]
            rcases Decidable.em (wordDeg A pr.1.1 = wordDeg A x.1 + wordDeg A y.1) with hdeg | hdeg
            · rw [hdeg]
            · have h0 : Lin.coeff (hcd ▸ shWord R A x y) pr.1 = R.zero := by
                have hcast_sh : ∀ (m : Nat) (hm : c + d = m) (z : Word A m),
                    Lin.coeff (hm ▸ shWord R A x y) z = Lin.coeff (shList R A x.1 y.1) z.1 := by
                  intro m hm z; subst hm; exact qZ (c + d) (shList R A x.1 y.1) z
                rw [hcast_sh q hcd pr.1]
                exact shList_deg_zero x.1 y.1 pr.1.1 hdeg
              rw [h0, qF, qF]
          · rw [if_neg hup, qT, qF, qF, qF]
        refine InShuffleIdeal2.of_linEq (qD hhom) ?_
        exact InShuffleIdeal2.smul _ (InShuffleIdeal2.left_sh (InShuffleIdeal.gen_sh c d hc hd hcd x y) u)
    exact htw v hv

private lemma twistLin_boundaryDeconcat {R : QAlg.{u}} {A : GradedBasis.{v}}
    {a b : Nat} (p q : Nat) (hpq : a + b = p + q) (u : Word A a) (v : Word A b) :
    LinEq (twistLin R A (zb R A q p (by omega) u v))
          (zb R A p q hpq u v) := by
  intro pr
  rw [zo]
  simp only [zb, qQ]
  rw [R.left_distrib, R.add_comm]
  congr 1
  · by_cases hap : a = p
    · have hbq : b = q := by omega
      rw [dif_pos hbq, dif_pos hap, qJ, qM, qM]
      rcases Decidable.em ((hbq ▸ v, (by omega : a = p) ▸ u) = (pr.2, pr.1)) with h1 | h1
      · have h2 : ((hap ▸ u, (by omega : b = q) ▸ v) : Word A p × Word A q) = pr := by
          rcases pr with ⟨p1, p2⟩
          exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
        rw [if_pos h1, if_pos h2, qc]
        have hdu : wordDeg A pr.1.1 = wordDeg A u.1 := by
          have := congrArg (fun z => z.1.1) h2; rw [← this, zR]
        have hdv : wordDeg A pr.2.1 = wordDeg A v.1 := by
          have := congrArg (fun z => z.2.1) h2; rw [← this, zR]
        rw [hdu, hdv, qk (wordDeg A v.1) (wordDeg A u.1),
            ql R _ _ (qL _ _) (qL _ _),
            zM, qu]
      · have h2 : ((hap ▸ u, (by omega : b = q) ▸ v) : Word A p × Word A q) ≠ pr := by
          intro h; apply h1
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        rw [if_neg h1, if_neg h2, qF, qF]
    · have hbq : b ≠ q := by omega
      rw [dif_neg hbq, dif_neg hap, qb, qb, qF]
  · by_cases hbp : b = p
    · have haq : a = q := by omega
      rw [dif_pos haq, dif_pos hbp, qJ, qM, qM]
      rcases Decidable.em ((haq ▸ u, (by omega : b = p) ▸ v) = (pr.2, pr.1)) with h1 | h1
      · have h2 : ((hbp ▸ v, (by omega : a = q) ▸ u) : Word A p × Word A q) = pr := by
          rcases pr with ⟨p1, p2⟩
          exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
        rw [if_pos h1, if_pos h2, qc, qc]
        have hdv : wordDeg A pr.1.1 = wordDeg A v.1 := by
          have := congrArg (fun z => z.1.1) h2; rw [← this, zR]
        have hdu : wordDeg A pr.2.1 = wordDeg A u.1 := by
          have := congrArg (fun z => z.2.1) h2; rw [← this, zR]
        rw [hdu, hdv]
      · have h2 : ((hbp ▸ v, (by omega : a = q) ▸ u) : Word A p × Word A q) ≠ pr := by
          intro h; apply h1
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        rw [if_neg h1, if_neg h2, qF, qF]
    · have haq : a ≠ q := by omega
      rw [dif_neg haq, dif_neg hbp, qb, qb, qF]

private lemma zF {R : QAlg.{u}} {A : GradedBasis.{v}}
    (p q : Nat) (v : Lin R (Word A (p + q))) :
    LinEq (lieCobracketLin R A p q v)
          (Lin.sub (deconcatLin R A p q v)
            (twistLin R A (deconcatLin R A q p (Nat.add_comm p q ▸ v)))) := by
  have h1 : LinEq (lieCobracketLin R A p q v)
      (Lin.sub (deconcatLin R A p q v)
        (Lin.lift (fun w => twistLin R A (deconcatWord R A q p (Nat.add_comm p q ▸ w))) v)) :=
    zp _ _ v
  refine qA h1 (qy (qP _) ?_)
  have h2 : LinEq
      (Lin.lift (fun w => twistLin R A (deconcatWord R A q p (Nat.add_comm p q ▸ w))) v)
      (twistLin R A (Lin.lift (fun w => deconcatWord R A q p (Nat.add_comm p q ▸ w)) v)) :=
    qD (qC _ _ v)
  refine qA h2 (qE _ ?_)
  have hcast : ∀ (m : Nat) (h : m = q + p) (x : Lin R (Word A m)),
      LinEq (Lin.lift (fun w => deconcatWord R A q p (h ▸ w)) x)
            (deconcatLin R A q p (h ▸ x)) := by
    intro m h x; subst h; exact qP _
  exact hcast (p + q) (Nat.add_comm p q) v

private lemma lieCobracketLin_preserves_ideal {R : QAlg.{u}} {A : GradedBasis.{v}}
    (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (v : Lin R (Word A (p + q)))
    (hv : InShuffleIdeal R A (p + q) v) :
    InShuffleIdeal2 R A p q (lieCobracketLin R A p q v) := by
  induction hv with
  | of_linEq h _ ih =>
    exact InShuffleIdeal2.of_linEq (qE _ h) ih
  | zero =>
    exact InShuffleIdeal2.of_linEq (qD (qn _)) InShuffleIdeal2.zero
  | add _ _ ih1 ih2 =>
    exact InShuffleIdeal2.of_linEq (qD (qX _ _ _)) (InShuffleIdeal2.add ih1 ih2)
  | smul r _ ih =>
    exact InShuffleIdeal2.of_linEq (qD (qN _ _ _)) (InShuffleIdeal2.smul r ih)
  | gen_sh a b ha hb hab u w =>
    have h1 := zt (R := R) ha hb hp hq hab u w
    have h2 := inShuffleIdeal2_twist
      (zt (R := R) ha hb hq hp (by omega : a + b = q + p) u w)
    have hdiff := inShuffleIdeal2_sub h1 h2
    refine InShuffleIdeal2.of_linEq ?_ hdiff
    have hcast_eq : (Nat.add_comm p q ▸ (hab ▸ shWord R A u w)) =
        ((by omega : a + b = q + p) ▸ shWord R A u w) := by
      have hgen : ∀ (k₁ k₂ k₃ : Nat) (e1 : k₁ = k₂) (e2 : k₂ = k₃) (e3 : k₁ = k₃) (t : Lin R (Word A k₁)),
          (e2 ▸ (e1 ▸ t)) = (e3 ▸ t) := by
        intro k₁ k₂ k₃ e1 e2 e3 t; subst e1; subst e2; rfl
      exact hgen (a + b) (p + q) (q + p) hab (Nat.add_comm p q) (by omega) _
    refine qA ?_ (qD (zF p q (hab ▸ shWord R A u w)))
    rw [hcast_eq]
    intro pr
    have htw_sub : Lin.coeff (twistLin R A (Lin.sub (deconcatLin R A q p ((by omega : a + b = q + p) ▸ shWord R A u w))
        (zb R A q p (by omega) u w))) pr =
      R.add (Lin.coeff (twistLin R A (deconcatLin R A q p ((by omega : a + b = q + p) ▸ shWord R A u w))) pr)
            (R.neg (Lin.coeff (zb R A p q hab u w) pr)) := by
      unfold twistLin
      rw [zH _ _ _ pr, qi]
      congr 2
      exact twistLin_boundaryDeconcat p q hab u w pr
    rw [qi, qi, htw_sub, qi, qv, zk]
    rw [R.add_assoc, R.add_comm (R.neg (Lin.coeff (zb R A p q hab u w) pr)),
        R.add_assoc, R.add_neg, qh]

private lemma twistLin_twistLin {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    (t : Lin R (Word A p × Word A q)) :
    LinEq (twistLin R A (twistLin R A t)) t := fun pr => by
  rw [zo, zo, ← R.mul_assoc]
  dsimp only
  rw [qk (wordDeg A pr.2.1) (wordDeg A pr.1.1),
      ql R _ _ (qL _ _) (qL _ _),
      zM, qu, R.one_mul]

private lemma twistLin_lieCobracketLin {R : QAlg.{u}} {A : GradedBasis.{v}}
    (p q : Nat) (v : Lin R (Word A (p + q))) :
    LinEq (twistLin R A (lieCobracketLin R A q p (Nat.add_comm p q ▸ v)))
          (Lin.neg (lieCobracketLin R A p q v)) := by
  have h1 := qE (twistWord R A)
    (zF q p (Nat.add_comm p q ▸ v))
  have hcast : (Nat.add_comm q p ▸ (Nat.add_comm p q ▸ v)) = v := by
    have hgen : ∀ (m n : Nat) (e1 : m = n) (e2 : n = m) (t : Lin R (Word A m)),
        (e2 ▸ (e1 ▸ t)) = t := by
      intro m n e1 e2 t; subst e1; rfl
    exact hgen (p + q) (q + p) (Nat.add_comm p q) (Nat.add_comm q p) v
  rw [hcast] at h1
  refine qA h1 ?_
  refine qA (zH _ _ _) ?_
  refine qA (qy (qP _) (twistLin_twistLin _)) ?_
  refine qA (qD (linEq_neg_sub _ _)) ?_
  exact linEq_neg_congr (qD (zF p q v))

private lemma coeff_cycleLin {R : QAlg.{u}} {A : GradedBasis.{v}} {p q r : Nat}
    (t : Lin R (Word A p × Word A q × Word A r)) (tr : Word A q × Word A r × Word A p) :
    Lin.coeff (cycleLin R A t) tr =
    R.mul (R.ofInt (koszulSign (wordDeg A tr.2.2.1) (wordDeg A tr.1.1 + wordDeg A tr.2.1.1)))
      (Lin.coeff t (tr.2.2, (tr.1, tr.2.1))) := by
  induction t with
  | nil => simp [cycleLin, Lin.lift, Lin.coeff, qF]
  | cons pair rest ih =>
    rcases pair with ⟨s, ⟨a₁, ⟨b₁, c₁⟩⟩⟩
    unfold cycleLin at ih ⊢
    rw [qY, zd, ih, cycleWord, qJ, qM, R.left_distrib]
    congr 1
    rcases Decidable.em ((b₁, (c₁, a₁)) = tr) with h1 | h1
    · have h2 : (a₁, (b₁, c₁)) = (tr.2.2, (tr.1, tr.2.1)) := by
        rcases tr with ⟨x, ⟨y, z⟩⟩
        simp only [Prod.mk.injEq] at h1 ⊢
        exact ⟨h1.2.2, h1.1, h1.2.1⟩
      rw [if_pos h1, if_pos h2, qc, R.mul_comm]
      have ha : a₁ = tr.2.2 := congrArg Prod.fst h2
      have hb : b₁ = tr.1 := congrArg (fun u => u.2.1) h2
      have hc : c₁ = tr.2.1 := congrArg (fun u => u.2.2) h2
      rw [ha, hb, hc]
    · have h2 : (a₁, (b₁, c₁)) ≠ (tr.2.2, (tr.1, tr.2.1)) := by
        intro h; apply h1
        rcases tr with ⟨x, ⟨y, z⟩⟩
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨h.2.1, h.2.2, h.1⟩
      rw [if_neg h1, if_neg h2, qF, qF, qF]

private lemma cojacobi_lieCobracketLin {R : QAlg.{u}} {A : GradedBasis.{v}}
    (p q r : Nat) (v : Lin R (Word A (p + q + r))) :
    let t1 := Lin.lift (fun pair => Lin.lift (fun ab => Lin.single (ab.1, (ab.2, pair.2)))
      (lieCobracketLin R A p q (Lin.single pair.1)))
      (lieCobracketLin R A (p + q) r v)
    let t2 := cycleLin R A (cycleLin R A (Lin.lift (fun pair => Lin.lift (fun bc => Lin.single (bc.1, (bc.2, pair.2)))
      (lieCobracketLin R A q r (Lin.single pair.1)))
      (lieCobracketLin R A (q + r) p (by
        have h : p + q + r = q + r + p := by omega
        exact h ▸ v))))
    let t3 := cycleLin R A (Lin.lift (fun pair => Lin.lift (fun ca => Lin.single (ca.1, (ca.2, pair.2)))
      (lieCobracketLin R A r p (Lin.single pair.1)))
      (lieCobracketLin R A (r + p) q (by
        have h : p + q + r = r + p + q := by omega
        exact h ▸ v)))
    LinEq (Lin.add t1 (Lin.add t2 t3)) Lin.zero := by
  intro t1 t2 t3
  have hnest : ∀ (a b c : Nat) (u : Lin R (Word A (a + b + c))) (x : Word A a) (y : Word A b) (z : Word A c),
      Lin.coeff
        (Lin.lift (fun pair => Lin.lift (fun ab => Lin.single (ab.1, (ab.2, pair.2)))
          (lieCobracketLin R A a b (Lin.single pair.1)))
          (lieCobracketLin R A (a + b) c u))
        (x, (y, z)) =
      R.add
        (R.add
          (Lin.coeff u ⟨x.1 ++ y.1 ++ z.1, by simp [x.2, y.2, z.2]; omega⟩)
          (R.neg (R.mul (R.ofInt (koszulSign (wordDeg A x.1) (wordDeg A y.1)))
            (Lin.coeff u ⟨y.1 ++ x.1 ++ z.1, by simp [x.2, y.2, z.2]; omega⟩))))
        (R.neg (R.mul (R.ofInt (koszulSign (wordDeg A z.1) (wordDeg A x.1 + wordDeg A y.1)))
          (R.add
            (Lin.coeff u ⟨z.1 ++ x.1 ++ y.1, by simp [x.2, y.2, z.2]; omega⟩)
            (R.neg (R.mul (R.ofInt (koszulSign (wordDeg A x.1) (wordDeg A y.1)))
              (Lin.coeff u ⟨z.1 ++ y.1 ++ x.1, by simp [x.2, y.2, z.2]; omega⟩)))))) := by
    intro a b c u x y z
    have hcoeff_cb : ∀ (d e : Nat) (s : Lin R (Word A (d + e))) (w1 : Word A d) (w2 : Word A e),
        Lin.coeff (lieCobracketLin R A d e s) (w1, w2) =
        R.add
          (Lin.coeff s ⟨w1.1 ++ w2.1, by simp [w1.2, w2.2]⟩)
          (R.neg (R.mul (R.ofInt (koszulSign (wordDeg A w2.1) (wordDeg A w1.1)))
            (Lin.coeff s ⟨w2.1 ++ w1.1, by simp [w1.2, w2.2]; omega⟩))) := by
      intro d e s w1 w2
      rw [zF d e s (w1, w2), qi, zo]
      have hdec : ∀ (m n : Nat) (t : Lin R (Word A (m + n))) (u1 : Word A m) (u2 : Word A n),
          Lin.coeff (deconcatLin R A m n t) (u1, u2) =
          Lin.coeff t ⟨u1.1 ++ u2.1, by simp [u1.2, u2.2]⟩ := by
        intro m n t u1 u2
        induction t with
        | nil => rfl
        | cons pr rest ih =>
          rcases pr with ⟨r, w⟩
          unfold deconcatLin at ih ⊢
          rw [qY, zd, ih]
          simp only [deconcatWord, qM]
          congr 1
          have hiff : splitWord m n w = (u1, u2) ↔ w = ⟨u1.1 ++ u2.1, by simp [u1.2, u2.2]⟩ := by
            constructor
            · intro h
              apply Subtype.ext
              have h1 := congrArg (fun z => z.1.1) h
              have h2 := congrArg (fun z => z.2.1) h
              change w.1.take m = u1.1 at h1
              change w.1.drop m = u2.1 at h2
              change w.1 = u1.1 ++ u2.1
              rw [← h1, ← h2, List.take_append_drop]
            · intro h; subst h
              apply Prod.ext
              · apply Subtype.ext; change (u1.1 ++ u2.1).take m = u1.1
                rw [List.take_append_of_le_length (by rw [u1.2]; exact Nat.le_refl _)]
                exact List.take_of_length_le (by rw [u1.2]; exact Nat.le_refl _)
              · apply Subtype.ext; change (u1.1 ++ u2.1).drop m = u2.1
                rw [List.drop_append_of_le_length (by rw [u1.2]; exact Nat.le_refl _),
                    List.drop_eq_nil_of_le (by rw [u1.2]; exact Nat.le_refl _), List.nil_append]
          rcases Decidable.em (splitWord m n w = (u1, u2)) with h1 | h1
          · rw [if_pos h1, if_pos (hiff.mp h1), qc]
          · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h)), qF]
      rw [hdec d e s w1 w2, hdec e d (Nat.add_comm d e ▸ s) w2 w1]
      dsimp only
      have hcast_coeff : ∀ (k₁ k₂ : Nat) (hk : k₁ = k₂) (t : Lin R (Word A k₁)) (l : List A.Idx) (hl : l.length = k₂),
          Lin.coeff (hk ▸ t) ⟨l, hl⟩ = Lin.coeff t ⟨l, by omega⟩ := by
        intro k₁ k₂ hk t l hl; subst hk; rfl
      rw [hcast_coeff (d + e) (e + d) (Nat.add_comm d e) s (w2.1 ++ w1.1) _]
    have houter : ∀ (t : Lin R (Word A (a + b) × Word A c)),
        Lin.coeff
          (Lin.lift (fun pair => Lin.lift (fun ab => Lin.single (ab.1, (ab.2, pair.2)))
            (lieCobracketLin R A a b (Lin.single pair.1))) t)
          (x, (y, z)) =
        R.add
          (Lin.coeff t (⟨x.1 ++ y.1, by simp [x.2, y.2]⟩, z))
          (R.neg (R.mul (R.ofInt (koszulSign (wordDeg A y.1) (wordDeg A x.1)))
            (Lin.coeff t (⟨y.1 ++ x.1, by simp [x.2, y.2]; omega⟩, z)))) := by
      intro t
      induction t with
      | nil => simp [Lin.lift, Lin.coeff, qF, zS, R.zero_add]
      | cons pr rest ih =>
        rcases pr with ⟨s, ⟨w12, w3⟩⟩
        rw [qY, zd, zd, ih]
        have hinner : ∀ (m : Lin R (Word A a × Word A b)),
            Lin.coeff (Lin.lift (fun ab => Lin.single (ab.1, (ab.2, w3))) m) (x, (y, z)) =
            if w3 = z then Lin.coeff m (x, y) else R.zero := by
          intro m
          induction m with
          | nil => simp [Lin.lift, Lin.coeff]
          | cons q1 qr iqm =>
            rcases q1 with ⟨r1, ⟨u1, u2⟩⟩
            rw [qY, zd, iqm, qM]
            rcases Decidable.em (w3 = z) with rfl | hw3
            · simp only [ite_true]
              congr 1
              rcases Decidable.em ((u1, u2) = (x, y)) with h1 | h1
              · rcases h1 with ⟨rfl, rfl⟩; simp [qc]
              · have hne : (u1, (u2, w3)) ≠ (x, (y, w3)) := by
                  intro h; apply h1
                  have hfst : u1 = x := congrArg Prod.fst h
                  have hsnd : u2 = y := congrArg (fun q => q.2.1) h
                  exact Prod.ext hfst hsnd
                rw [if_neg hne, if_neg h1, qF]
            · have hne : (u1, (u2, w3)) ≠ (x, (y, z)) := fun h => hw3 (congrArg (fun q => q.2.2) h)
              rw [if_neg hne, if_neg hw3, if_neg hw3, qF, R.zero_add]
        rw [hinner, hcoeff_cb a b (Lin.single w12) x y, qM, qM]
        rw [R.left_distrib, qv]
        have hrearr : ∀ A1 B1 A2 B2 : R.Carrier,
            R.add (R.add A1 A2) (R.add B1 B2) = R.add (R.add A1 B1) (R.add A2 B2) := by
          intro A1 B1 A2 B2
          rw [R.add_assoc, ← R.add_assoc A2 B1 B2, R.add_comm A2 B1, R.add_assoc B1 A2 B2, ← R.add_assoc]
        rw [← hrearr]
        congr 1
        rcases Decidable.em (w3 = z) with rfl | hw3
        · rw [if_pos rfl, R.left_distrib, zC]
          congr 1
          · rcases Decidable.em (w12 = ⟨x.1 ++ y.1, by simp [x.2, y.2]⟩) with rfl | h1
            · simp [qc]
            · have hne : (w12, w3) ≠ (⟨x.1 ++ y.1, by simp [x.2, y.2]⟩, w3) :=
                fun h => h1 (congrArg Prod.fst h)
              rw [if_neg h1, if_neg hne, qF]
          · congr 1
            rcases Decidable.em (w12 = ⟨y.1 ++ x.1, by simp [x.2, y.2]; omega⟩) with h1 | h1
            · rw [h1]; simp [R.one_mul, R.mul_comm]
            · have hne : (w12, w3) ≠ (⟨y.1 ++ x.1, by simp [x.2, y.2]; omega⟩, w3) :=
                fun h => h1 (congrArg Prod.fst h)
              rw [if_neg h1, if_neg hne, qF, qF]
        · have hne1 : (w12, w3) ≠ (⟨x.1 ++ y.1, by simp [x.2, y.2]⟩, z) :=
            fun h => hw3 (congrArg Prod.snd h)
          have hne2 : (w12, w3) ≠ (⟨y.1 ++ x.1, by simp [x.2, y.2]; omega⟩, z) :=
            fun h => hw3 (congrArg Prod.snd h)
          rw [if_neg hw3, if_neg hne1, if_neg hne2, qF, qF, zS, R.zero_add]
    rw [houter, hcoeff_cb (a + b) c u ⟨x.1 ++ y.1, by simp [x.2, y.2]⟩ z,
        hcoeff_cb (a + b) c u ⟨y.1 ++ x.1, by simp [x.2, y.2]; omega⟩ z]
    simp only [zV]
    rw [qk (wordDeg A y.1) (wordDeg A x.1)]
    have hdeg_comm : wordDeg A y.1 + wordDeg A x.1 = wordDeg A x.1 + wordDeg A y.1 := Int.add_comm _ _
    rw [hdeg_comm, R.left_distrib, qv, zC, zk,
        R.left_distrib, qv, zC, zk]
    have h4 : ∀ A1 B1 C1 D1 : R.Carrier,
        R.add (R.add A1 B1) (R.add C1 D1) = R.add (R.add A1 C1) (R.add B1 D1) := by
      intro A1 B1 C1 D1
      rw [R.add_assoc, ← R.add_assoc B1 C1 D1, R.add_comm B1 C1, R.add_assoc C1 B1 D1, ← R.add_assoc]
    rw [h4]
    have hw_zxy : (⟨z.1 ++ (x.1 ++ y.1), by simp [x.2, y.2, z.2]; omega⟩ : Word A (a + b + c)) =
        ⟨z.1 ++ x.1 ++ y.1, by simp [x.2, y.2, z.2]; omega⟩ := Subtype.ext (List.append_assoc _ _ _).symm
    have hw_zyx : (⟨z.1 ++ (y.1 ++ x.1), by simp [x.2, y.2, z.2]; omega⟩ : Word A (a + b + c)) =
        ⟨z.1 ++ y.1 ++ x.1, by simp [x.2, y.2, z.2]; omega⟩ := Subtype.ext (List.append_assoc _ _ _).symm
    rw [hw_zxy, hw_zyx]
    congr 1
    congr 1
    rw [← R.mul_assoc, R.mul_comm (R.ofInt (koszulSign (wordDeg A x.1) (wordDeg A y.1))) _,
        R.mul_assoc]
  intro tr
  rcases tr with ⟨x, ⟨y, z⟩⟩
  rw [qb, qQ, qQ]
  dsimp only [t1, t2, t3]
  rw [coeff_cycleLin, coeff_cycleLin, coeff_cycleLin]
  rw [hnest p q r v x y z, hnest q r p _ y z x, hnest r p q _ z x y]
  have hcast_c : ∀ (m : Nat) (hm : p + q + r = m) (l : List A.Idx) (hl : l.length = m),
      Lin.coeff (hm ▸ v) ⟨l, hl⟩ = Lin.coeff v ⟨l, by omega⟩ := by
    intro m hm l hl; subst hm; rfl
  simp only [hcast_c]
  let dx := wordDeg A x.1
  let dy := wordDeg A y.1
  let dz := wordDeg A z.1
  have hsmul : ∀ (a b c d : Int),
      R.mul (R.ofInt (koszulSign a b)) (R.ofInt (koszulSign c d)) =
      R.ofInt (koszulSign a b * koszulSign c d) := fun a b c d =>
    ql R _ _ (qL a b) (qL c d)
  have hs_t2_outer : R.mul (R.ofInt (koszulSign dz (dx + dy))) (R.ofInt (koszulSign dy (dz + dx))) =
      R.ofInt (koszulSign dx (dy + dz)) := by
    rw [hsmul, qU dz dx dy, qU dy dz dx,
        qk dy dz, Int.mul_assoc, ← Int.mul_assoc (koszulSign dz dy),
        zM, Int.one_mul, qk dz dx, qk dy dx,
        ← qU dx dz dy, Int.add_comm dz dy]
  rw [← R.mul_assoc (R.ofInt (koszulSign dz (dx + dy))) (R.ofInt (koszulSign dy (dz + dx))), hs_t2_outer]
  have hexp : ∀ (s1 s2 a1 a2 a3 a4 : R.Carrier),
      R.add (R.add a1 (R.neg (R.mul s1 a2)))
            (R.neg (R.mul s2 (R.add a3 (R.neg (R.mul s1 a4))))) =
      R.add (R.add a1 (R.neg (R.mul s1 a2)))
            (R.add (R.neg (R.mul s2 a3)) (R.mul (R.mul s2 s1) a4)) := by
    intro s1 s2 a1 a2 a3 a4
    rw [R.left_distrib, qv, zC, zk, R.mul_assoc]
  have hexp_outer : ∀ (s0 s1 s2 a1 a2 a3 a4 : R.Carrier),
      R.mul s0 (R.add (R.add a1 (R.neg (R.mul s1 a2)))
                      (R.neg (R.mul s2 (R.add a3 (R.neg (R.mul s1 a4)))))) =
      R.add (R.add (R.mul s0 a1) (R.neg (R.mul (R.mul s0 s1) a2)))
            (R.add (R.neg (R.mul (R.mul s0 s2) a3)) (R.mul (R.mul (R.mul s0 s2) s1) a4)) := by
    intro s0 s1 s2 a1 a2 a3 a4
    rw [hexp, R.left_distrib, R.left_distrib, R.left_distrib, zC, zC,
        ← R.mul_assoc, ← R.mul_assoc, ← R.mul_assoc, ← R.mul_assoc]
  rw [hexp, hexp_outer, hexp_outer]
  have hp1 : R.mul (R.ofInt (koszulSign dx (dy + dz))) (R.ofInt (koszulSign dx (dy + dz))) = R.one := by
    rw [hsmul, zM, qu]
  have hp4 : R.mul (R.ofInt (koszulSign dx (dy + dz))) (R.ofInt (koszulSign dy dz)) =
      R.mul (R.ofInt (koszulSign dz (dx + dy))) (R.ofInt (koszulSign dx dy)) := by
    rw [hsmul, hsmul, qU dx dy dz, qU dz dx dy,
        qk dz dx, qk dz dy]
    rw [Int.mul_comm (koszulSign dx dz) (koszulSign dy dz),
        Int.mul_comm (koszulSign dx dy) (koszulSign dx dz),
        Int.mul_assoc, Int.mul_comm (koszulSign dx dy) (koszulSign dy dz), ← Int.mul_assoc]
    rw [Int.mul_comm (koszulSign dy dz) (koszulSign dx dz), Int.mul_assoc]
  have hp6 : R.mul (R.ofInt (koszulSign dz (dx + dy))) (R.ofInt (koszulSign dz dx)) =
      R.ofInt (koszulSign dy dz) := by
    rw [hsmul, qU dz dx dy, Int.mul_comm (koszulSign dz dx) (koszulSign dz dy),
        Int.mul_assoc, zM, Int.mul_one, qk dz dy]
  have hp5 : R.mul (R.ofInt (koszulSign dz (dx + dy))) (R.ofInt (koszulSign dy (dz + dx))) =
      R.ofInt (koszulSign dx (dy + dz)) := hs_t2_outer
  have hp2 : R.mul (R.ofInt (koszulSign dx (dy + dz))) (R.ofInt (koszulSign dz dx)) =
      R.ofInt (koszulSign dx dy) := by
    rw [hsmul, qU dx dy dz, qk dz dx,
        Int.mul_assoc, zM, Int.mul_one]
  rw [hp1, R.one_mul, R.one_mul, hp4, hp6, hp5, hp2]
  have hcancel12 : ∀ a b c d e f : R.Carrier,
      R.add
        (R.add (R.add a (R.neg b)) (R.add (R.neg c) d))
        (R.add
          (R.add (R.add e (R.neg d)) (R.add (R.neg a) f))
          (R.add (R.add c (R.neg f)) (R.add (R.neg e) b))) = R.zero := by
    intro a b c d e f
    have hpair : ∀ x y : R.Carrier, R.add (R.add x y) (R.add (R.neg x) (R.neg y)) = R.zero := by
      intro x y
      rw [R.add_assoc, ← R.add_assoc y (R.neg x), R.add_comm y (R.neg x),
          R.add_assoc (R.neg x) y (R.neg y), R.add_neg, qh, R.add_neg]
    have hstep1 : R.add (R.add (R.add e (R.neg d)) (R.add (R.neg a) f))
                        (R.add (R.add c (R.neg f)) (R.add (R.neg e) b)) =
                  R.add (R.add (R.neg d) (R.neg a)) (R.add c b) := by
      have hmid1 : R.add (R.add e (R.neg d)) (R.add (R.neg a) f) =
                   R.add (R.add e f) (R.add (R.neg d) (R.neg a)) := by
        rw [R.add_comm (R.neg a) f, R.add_assoc e (R.neg d), ← R.add_assoc (R.neg d) f,
            R.add_comm (R.neg d) f, R.add_assoc f (R.neg d), ← R.add_assoc e f]
      have hmid2 : R.add (R.add c (R.neg f)) (R.add (R.neg e) b) =
                   R.add (R.add (R.neg e) (R.neg f)) (R.add c b) := by
        rw [R.add_comm c (R.neg f), R.add_assoc (R.neg f) c, ← R.add_assoc c (R.neg e),
            R.add_comm c (R.neg e), R.add_assoc (R.neg e) c, ← R.add_assoc (R.neg f) (R.neg e),
            R.add_comm (R.neg f) (R.neg e)]
      rw [hmid1, hmid2, R.add_assoc (R.add e f), ← R.add_assoc (R.add (R.neg d) (R.neg a)),
          R.add_comm (R.add (R.neg d) (R.neg a)) (R.add (R.neg e) (R.neg f)),
          R.add_assoc (R.add (R.neg e) (R.neg f)), ← R.add_assoc (R.add e f),
          hpair e f, R.zero_add]
    rw [hstep1]
    have hmid3 : R.add (R.add a (R.neg b)) (R.add (R.neg c) d) =
                 R.add (R.add d a) (R.add (R.neg c) (R.neg b)) := by
      rw [R.add_comm (R.neg c) d, R.add_assoc a (R.neg b), ← R.add_assoc (R.neg b) d,
          R.add_comm (R.neg b) d, R.add_assoc d (R.neg b), ← R.add_assoc a d,
          R.add_comm a d, R.add_comm (R.neg b) (R.neg c)]
    rw [hmid3, R.add_assoc (R.add d a), ← R.add_assoc (R.add (R.neg c) (R.neg b)),
        R.add_comm (R.add (R.neg c) (R.neg b)) (R.add (R.neg d) (R.neg a)),
        R.add_assoc (R.add (R.neg d) (R.neg a)), ← R.add_assoc (R.add d a),
        hpair d a, R.zero_add, R.add_comm (R.add (R.neg c) (R.neg b)) (R.add c b), hpair c b]
  exact hcancel12 _ _ _ _ _ _

private theorem pillar1 : ShuffleHopfAndLieCobracketTheorem.{u, v} := by
  intro R A
  refine ⟨fun p q hp hq v hv => lieCobracketLin_preserves_ideal p q hp hq v hv, ?_⟩
  let δbar : ∀ (p q : Nat), 1 ≤ p → 1 ≤ q → LieCoalgDeg R A (p + q) → LieCoalgDeg2 R A p q :=
    fun p q hp hq =>
      Quot.lift (fun v => qLie2 (lieCobracketLin R A p q v)) (by
        intro u v huv
        apply qLie2_eq_of_sub_inIdeal2
        refine InShuffleIdeal2.of_linEq (zH _ u v) ?_
        exact lieCobracketLin_preserves_ideal p q hp hq (Lin.sub u v) huv)
  refine ⟨δbar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq v
    rfl
  · intro p q hp hq δ' hδ' x
    refine Quot.inductionOn x (fun v => ?_)
    exact hδ' v
  · intro p q _hp _hq v
    exact qLie2_eq_of_linEq (twistLin_lieCobracketLin p q v)
  · intro p q r _hp _hq _hr v
    exact qLie3_eq_of_linEq (cojacobi_lieCobracketLin p q r v)
  · intro a b
    apply qLie2_eq_of_linEq
    intro pr
    change Lin.coeff (lieCobracketLin R A 1 1 (Lin.single ⟨[a, b], rfl⟩)) pr = _
    unfold lieCobracketLin
    rw [qB _ _ pr]
    simp only [lieCobracketWord, deconcatWord, splitWord, List.take, List.drop, qi]
    congr 1
    congr 1
    rw [zo, qM]
    simp only [qJ, qM]
    rcases Decidable.em ((⟨[a], rfl⟩, ⟨[b], rfl⟩) = (pr.2, pr.1)) with h1 | h1
    · have h2 : ((⟨[b], rfl⟩, ⟨[a], rfl⟩) : Word A 1 × Word A 1) = pr := by
        rcases pr with ⟨p1, p2⟩; exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
      rw [if_pos h1, if_pos h2, qc, qc]
      have ha : pr.2 = ⟨[a], rfl⟩ := (congrArg Prod.fst h1).symm
      have hb : pr.1 = ⟨[b], rfl⟩ := (congrArg Prod.snd h1).symm
      rw [ha, hb]; simp [wordDeg]
    · have h2 : ((⟨[b], rfl⟩, ⟨[a], rfl⟩) : Word A 1 × Word A 1) ≠ pr := by
        intro h; apply h1; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      rw [if_neg h1, if_neg h2, qF, qF]
  · intro a b c
    apply qLie2_eq_of_linEq
    intro pr
    change Lin.coeff (lieCobracketLin R A 1 2 (Lin.single ⟨[a, b, c], rfl⟩)) pr = _
    unfold lieCobracketLin
    rw [qB _ _ pr]
    simp only [lieCobracketWord, deconcatWord, splitWord, List.take, List.drop, qi]
    congr 1
    congr 1
    rw [zo, qM]
    simp only [qJ, qM]
    rcases Decidable.em ((⟨[a, b], rfl⟩, ⟨[c], rfl⟩) = (pr.2, pr.1)) with h1 | h1
    · have h2 : ((⟨[c], rfl⟩, ⟨[a, b], rfl⟩) : Word A 1 × Word A 2) = pr := by
        rcases pr with ⟨p1, p2⟩; exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
      rw [if_pos h1, if_pos h2, qc, qc]
      have hab : pr.2 = ⟨[a, b], rfl⟩ := (congrArg Prod.fst h1).symm
      have hc : pr.1 = ⟨[c], rfl⟩ := (congrArg Prod.snd h1).symm
      rw [hab, hc]; simp [wordDeg]
    · have h2 : ((⟨[c], rfl⟩, ⟨[a, b], rfl⟩) : Word A 1 × Word A 2) ≠ pr := by
        intro h; apply h1; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      rw [if_neg h1, if_neg h2, qF, qF]


/-! ## Section 3: Pillar 2 (Dynkin-Hopf Convolution & Dual Friedrichs Theorem) -/
private lemma qs {α : Type v} :
    ∀ {l : List α} (hl : l ≠ []), l.dropLast ++ [l.getLast hl] = l
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: rest, _ => by
    have ih := qs (l := b :: rest) (by simp)
    simp only [List.dropLast, List.getLast_cons (by simp : b :: rest ≠ []), List.cons_append]
    exact congrArg (a :: ·) ih

private lemma mkFree_exact {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    {u v : Lin R X} (h : mkFree u = mkFree v) : LinEq u v := by
  intro x
  let f : FreeMod R X → R.Carrier := Quot.lift (fun t => Lin.coeff t x) (fun _ _ hxy => hxy x)
  exact congrArg f h


private lemma qq {R : QAlg.{u}} {A : GradedBasis.{v}} (w : List A.Idx) :
    shList R A [] w = Lin.single w := by
  cases w <;> simp [shList]

private lemma zL {R : QAlg.{u}} {A : GradedBasis.{v}}
    (a : A.Idx) (us : List A.Idx) (b : A.Idx) (vs : List A.Idx) :
    shList R A (a :: us) (b :: vs) =
    Lin.add
      (Lin.lift (fun w => Lin.single (a :: w)) (shList R A us (b :: vs)))
      (Lin.smul (R.ofInt (koszulSign (A.deg b) (wordDeg A (a :: us))))
        (Lin.lift (fun w => Lin.single (b :: w)) (shList R A (a :: us) vs))) := by
  simp [shList]

private lemma zE {R : QAlg.{u}} {X : Type v} [DecidableEq X]
    (c d : X) (u : Lin R (List X)) :
    LinEq (Lin.lift (fun w => Lin.single (c :: w)) (Lin.lift (fun w => Lin.single (w ++ [d])) u))
          (Lin.lift (fun w => Lin.single (w ++ [d])) (Lin.lift (fun w => Lin.single (c :: w)) u)) := by
  refine qA (qC _ _ u) ?_
  refine qA ?_ (qD (qC _ _ u))
  apply qH
  intro w
  refine qA (qB _ _) ?_
  refine qA ?_ (qD (qB _ _))
  exact qP _

/-- Right-recursive formula for the graded shuffle product. -/
private lemma shList_append_right {R : QAlg.{u}} {A : GradedBasis.{v}}
    (u v : List A.Idx) (a b : A.Idx) :
    LinEq (shList R A (u ++ [a]) (v ++ [b]))
      (Lin.add
        (Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A (v ++ [b]))))
          (Lin.lift (fun w => Lin.single (w ++ [a])) (shList R A u (v ++ [b]))))
        (Lin.lift (fun w => Lin.single (w ++ [b])) (shList R A (u ++ [a]) v))) := by
  have hmain : ∀ n (u v : List A.Idx), u.length + v.length = n →
      LinEq (shList R A (u ++ [a]) (v ++ [b]))
        (Lin.add
          (Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A (v ++ [b]))))
            (Lin.lift (fun w => Lin.single (w ++ [a])) (shList R A u (v ++ [b]))))
          (Lin.lift (fun w => Lin.single (w ++ [b])) (shList R A (u ++ [a]) v))) := by
    intro n
    induction n with
    | zero =>
      intro u v hlen
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu; subst hv
      simp only [List.nil_append, zL, qq, qf]
      intro l
      simp only [qQ, qJ]
      rw [qB _ _ l, qB _ _ l,
          qB _ _ l, qB _ _ l]
      simp only [wordDeg, Int.add_zero, qM, qk (A.deg b) (A.deg a), List.cons_append, List.nil_append]
      rw [R.add_comm]
    | succ k ih =>
      intro u v hlen
      cases u with
      | nil =>
        cases v with
        | nil => simp at hlen
        | cons b' vs =>
          simp only [List.nil_append, List.cons_append]
          rw [zL, qq]
          have hih := ih [] vs (by simp [List.length_nil] at hlen ⊢; omega)
          simp only [List.nil_append] at hih
          refine qA (qO (qB _ _)
            (qG _ (qE _ hih))) ?_
          refine qA (qO (qP _)
            (qA (qG _ (qX _ _ _))
              (zW _ _ _))) ?_
          have hterm1 : LinEq
              (Lin.smul (R.ofInt (koszulSign (A.deg b') (wordDeg A [a])))
                (Lin.lift (fun w => Lin.single (b' :: w))
                  (Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A (vs ++ [b]))))
                    (Lin.lift (fun w => Lin.single (w ++ [a])) (shList R A [] (vs ++ [b]))))))
              (Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A (b' :: (vs ++ [b])))))
                (Lin.lift (fun w => Lin.single (w ++ [a])) (shList R A [] (b' :: (vs ++ [b]))))) := by
            rw [qq, qq]
            refine qA (qG _ (qN _ _ _)) ?_
            refine qA (qp _ _ _) ?_
            have hsign : R.mul (R.ofInt (koszulSign (A.deg b') (wordDeg A [a])))
                (R.ofInt (koszulSign (A.deg a) (wordDeg A (vs ++ [b])))) =
                R.ofInt (koszulSign (A.deg a) (wordDeg A (b' :: (vs ++ [b])))) := by
              rw [ql R _ _ (qL _ _) (qL _ _)]
              simp only [wordDeg, Int.add_zero]
              rw [qk (A.deg b') (A.deg a), ← qU]
            rw [hsign]
            apply qG
            refine qA (qE _ (qB _ _)) ?_
            refine qA (qB _ _) ?_
            exact qD (qB _ _)
          have hterm2 : LinEq
              (Lin.add (Lin.single (a :: b' :: (vs ++ [b])))
                (Lin.smul (R.ofInt (koszulSign (A.deg b') (wordDeg A [a])))
                  (Lin.lift (fun w => Lin.single (b' :: w))
                    (Lin.lift (fun w => Lin.single (w ++ [b])) (shList R A [a] vs)))))
              (Lin.lift (fun w => Lin.single (w ++ [b])) (shList R A [a] (b' :: vs))) := by
            rw [zL, qq]
            refine qA ?_ (qD (qX _ _ _))
            apply qO
            · refine qA ?_ (qD (qE _ (qB _ _)))
              exact qD (qB _ _)
            · refine qA ?_ (qD (qN _ _ _))
              apply qG
              exact zE b' b _
          refine qA (qO (qP _) (qO hterm1 (qP _))) ?_
          refine qA (qD (qx _ _ _)) ?_
          refine qA (qO (linEq_add_comm _ _) (qP _)) ?_
          refine qA (qx _ _ _) ?_
          rw [qq] at hterm1 ⊢
          exact qO (qP _) hterm2
      | cons a' us =>
        cases v with
        | nil =>
          simp only [List.nil_append, List.cons_append]
          rw [zL, qf]
          have hih := ih us [] (by simp [List.length_nil] at hlen ⊢; omega)
          simp only [List.nil_append] at hih
          refine qA (qO (qE _ hih)
            (qG _ (qB _ _))) ?_
          refine qA (qO (qX _ _ _) (qP _)) ?_
          have hterm1 : LinEq
              (Lin.add
                (Lin.lift (fun w => Lin.single (a' :: w))
                  (Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A [b])))
                    (Lin.lift (fun w => Lin.single (w ++ [a])) (shList R A us [b]))))
                (Lin.smul (R.ofInt (koszulSign (A.deg b) (wordDeg A (a' :: (us ++ [a])))))
                  (Lin.single (b :: a' :: (us ++ [a])))))
              (Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A [b])))
                (Lin.lift (fun w => Lin.single (w ++ [a])) (shList R A (a' :: us) [b]))) := by
            rw [zL, qf]
            refine qA ?_ (qD (qG _ (qX _ _ _)))
            refine qA ?_ (qD (zW _ _ _))
            apply qO
            · refine qA (qN _ _ _) ?_
              apply qG
              exact zE a' a _
            · refine qA ?_ (qD (qG _ (qN _ _ _)))
              refine qA ?_ (qD (qp _ _ _))
              have hsign : R.ofInt (koszulSign (A.deg b) (wordDeg A (a' :: (us ++ [a])))) =
                  R.mul (R.ofInt (koszulSign (A.deg a) (wordDeg A [b])))
                        (R.ofInt (koszulSign (A.deg b) (wordDeg A (a' :: us)))) := by
                rw [ql R _ _ (qL _ _) (qL _ _)]
                simp only [wordDeg, zV, Int.add_zero]
                rw [qU (A.deg b) (A.deg a') (wordDeg A us + A.deg a),
                    qU (A.deg b) (wordDeg A us) (A.deg a),
                    qU (A.deg b) (A.deg a') (wordDeg A us),
                    qk (A.deg a) (A.deg b), Int.mul_comm (koszulSign (A.deg b) (A.deg a)),
                    Int.mul_assoc]
              rw [hsign]
              apply qG
              refine qA ?_ (qD (qE _ (qB _ _)))
              exact qD (qB _ _)
          have hterm2 : LinEq
              (Lin.lift (fun w => Lin.single (a' :: w))
                (Lin.lift (fun w => Lin.single (w ++ [b])) (shList R A (us ++ [a]) [])))
              (Lin.lift (fun w => Lin.single (w ++ [b])) (shList R A (a' :: (us ++ [a])) [])) := by
            rw [qf, qf]
            refine qA (qE _ (qB _ _)) ?_
            refine qA (qB _ _) ?_
            exact qD (qB _ _)
          refine qA (qx _ _ _) ?_
          refine qA (qO (qP _) (linEq_add_comm _ _)) ?_
          refine qA (qD (qx _ _ _)) ?_
          have hterm2' : LinEq (R := R)
              (Lin.lift (fun w => Lin.single (a' :: w))
                (Lin.lift (fun w => Lin.single (w ++ [b])) (Lin.single (us ++ [a]))))
              (Lin.lift (fun w => Lin.single (w ++ [b])) (Lin.single (a' :: (us ++ [a])))) := by
            rw [qf, qf] at hterm2
            exact hterm2
          rw [qf]
          exact qO hterm1 hterm2'
        | cons b' vs =>
          simp only [List.cons_append]
          rw [zL]
          have hih1 := ih us (b' :: vs) (by simp [List.length_cons] at hlen ⊢; omega)
          have hih2 := ih (a' :: us) vs (by simp [List.length_cons] at hlen ⊢; omega)
          simp only [List.cons_append] at hih1 hih2
          refine qA (qO
            (qA (qE _ hih1) (qX _ _ _))
            (qA (qG _ (qA (qE _ hih2) (qX _ _ _)))
              (zW _ _ _))) ?_
          have hrearr4 : ∀ (X1 X2 Y1 Y2 : Lin R (List A.Idx)),
              LinEq (Lin.add (Lin.add X1 X2) (Lin.add Y1 Y2))
                    (Lin.add (Lin.add X1 Y1) (Lin.add X2 Y2)) := fun X1 X2 Y1 Y2 l => by
            simp only [qQ]
            rw [R.add_assoc, ← R.add_assoc (Lin.coeff X2 l), R.add_comm (Lin.coeff X2 l),
                R.add_assoc (Lin.coeff Y1 l), ← R.add_assoc]
          refine qA (hrearr4 _ _ _ _) ?_
          apply qO
          · rw [zL]
            refine qA ?_ (qD (qG _ (qX _ _ _)))
            refine qA ?_ (qD (zW _ _ _))
            apply qO
            · refine qA (qN _ _ _) ?_
              apply qG
              exact zE a' a _
            · refine qA (qG _ (qN _ _ _)) ?_
              refine qA (qp _ _ _) ?_
              refine qA ?_ (qD (qG _ (qN _ _ _)))
              refine qA ?_ (qD (qp _ _ _))
              have hsign :
                  R.mul (R.ofInt (koszulSign (A.deg b') (wordDeg A (a' :: (us ++ [a])))))
                        (R.ofInt (koszulSign (A.deg a) (wordDeg A (vs ++ [b])))) =
                  R.mul (R.ofInt (koszulSign (A.deg a) (wordDeg A (b' :: (vs ++ [b])))))
                        (R.ofInt (koszulSign (A.deg b') (wordDeg A (a' :: us)))) := by
                rw [ql R _ _ (qL _ _) (qL _ _),
                    ql R _ _ (qL _ _) (qL _ _)]
                simp only [wordDeg, zV, Int.add_zero]
                rw [qU (A.deg b') (A.deg a') (wordDeg A us + A.deg a),
                    qU (A.deg b') (wordDeg A us) (A.deg a),
                    qU (A.deg a) (A.deg b') (wordDeg A vs + A.deg b),
                    qU (A.deg b') (A.deg a') (wordDeg A us),
                    qk (A.deg b') (A.deg a)]
                -- Both sides are products of 4 signs; use Int.mul_comm / Int.mul_assoc
                have h4 : ∀ p1 p2 p3 p4 : Int,
                    (p1 * (p2 * p3)) * p4 = (p3 * p4) * (p1 * p2) := by
                  intro p1 p2 p3 p4
                  rw [← Int.mul_assoc p1 p2 p3, Int.mul_comm (p1 * p2) p3, Int.mul_assoc p3 (p1 * p2) p4,
                      Int.mul_comm (p1 * p2) p4, ← Int.mul_assoc p3 p4 (p1 * p2)]
                exact congrArg R.ofInt (h4 _ _ _ _)
              rw [hsign]
              apply qG
              exact zE b' a _
          · rw [zL]
            refine qA ?_ (qD (qX _ _ _))
            apply qO
            · exact zE a' b _
            · refine qA ?_ (qD (qN _ _ _))
              apply qG
              exact zE b' b _
  exact hmain (u.length + v.length) u v rfl

/-- Right-recursive step for antipodeConvId.go. -/
private lemma antipodeConvId_go_append {R : QAlg.{u}} {A : GradedBasis.{v}}
    (a : A.Idx) (mid : List A.Idx) (c : A.Idx) :
    ∀ k, k ≤ (a :: mid).length →
      LinEq (antipodeConvId.go R A ((a :: mid) ++ [c]) k)
        (Lin.add
          (Lin.lift (fun w => Lin.single (w ++ [c])) (antipodeConvId.go R A (a :: mid) k))
          (match k with
           | 0 => Lin.zero
           | m + 1 =>
             Lin.smul (R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid ++ [c])))))
               (Lin.lift (fun w => Lin.single (w ++ [a]))
                 (antipodeConvId.go R A (mid ++ [c]) m)))) := by
  intro k hk
  induction k with
  | zero =>
    simp only [antipodeConvId.go, antipodeList]
    refine qA (qB _ _) ?_
    rw [qq]
    refine qA ?_ (qD (zn _))
    refine qA ?_ (qD (qE _ (qB _ _)))
    rw [qq]
    exact qD (qB _ _)
  | succ m ih =>
    simp only [antipodeConvId.go]
    have hm : m ≤ mid.length := by simp at hk; omega
    have htake : ((a :: mid) ++ [c]).take (m + 1) = a :: mid.take m := by
      simp [List.take_append_of_le_length hm]
    have hdrop : ((a :: mid) ++ [c]).drop (m + 1) = mid.drop m ++ [c] := by
      simp [List.drop_append_of_le_length hm]
    have htake_u : (a :: mid).take (m + 1) = a :: mid.take m := rfl
    have hdrop_u : (a :: mid).drop (m + 1) = mid.drop m := rfl
    rw [htake, hdrop, htake_u, hdrop_u]
    have hnew : LinEq
        (Lin.lift (fun u => shList R A u (mid.drop m ++ [c])) (antipodeList R A (a :: mid.take m)))
        (Lin.add
          (Lin.lift (fun w => Lin.single (w ++ [c]))
            (Lin.lift (fun u => shList R A u (mid.drop m)) (antipodeList R A (a :: mid.take m))))
          (Lin.smul (R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid ++ [c])))))
            (Lin.lift (fun w => Lin.single (w ++ [a]))
              (Lin.lift (fun u => shList R A u ((mid ++ [c]).drop m))
                (antipodeList R A ((mid ++ [c]).take m)))))) := by
      have hmtake : (mid ++ [c]).take m = mid.take m := List.take_append_of_le_length hm
      have hmdrop : (mid ++ [c]).drop m = mid.drop m ++ [c] := List.drop_append_of_le_length hm
      rw [hmtake, hmdrop]
      simp only [antipodeList]
      refine qA (qN _ _ _) ?_
      refine qA (qG _ (qC _ _ _)) ?_
      refine qA (qG _ (qH (fun u => by
        refine qA (qB _ _) ?_
        exact shList_append_right u (mid.drop m) a c) _)) ?_
      refine qA (qG _ (linEq_lift_add_fn _ _ _)) ?_
      refine qA (zW _ _ _) ?_
      refine qA (linEq_add_comm _ _) ?_
      apply qO
      · refine qA ?_ (qD (qE _ (qN _ _ _)))
        refine qA ?_ (qD (qN _ _ _))
        apply qG
        refine qA ?_ (qD (qE _ (qC _ _ _)))
        refine qA ?_ (qD (qC _ _ _))
        apply qH
        intro u
        refine qA ?_ (qD (qE _ (qB _ _)))
        exact qP _
      · refine qA (qG _ (qj _ _ _)) ?_
        refine qA (qp _ _ _) ?_
        have hsign :
            R.mul (R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid.take m)))))
                  (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid.drop m ++ [c])))) =
            R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid ++ [c])))) := by
          rw [zu, ql R _ _ (qL _ _) (qL _ _)]
          rw [← qU, ← zV, ← List.append_assoc, List.take_append_drop]
        rw [hsign]
        apply qG
        exact qD (qC _ _ _)
    refine qA (qO (ih (by omega)) hnew) ?_
    cases m with
    | zero =>
      simp only [antipodeConvId.go, antipodeList, List.take_zero, List.drop_zero]
      refine qA (qO (zn _) (qP _)) ?_
      refine qA (qD (qx _ _ _)) ?_
      exact qO (qD (qX _ _ _)) (qP _)
    | succ m' =>
      refine qA (qx _ _ _) ?_
      refine qA (qO (qP _)
        (qA (qD (qx _ _ _))
          (qA (qO (linEq_add_comm _ _) (qP _))
            (qx _ _ _)))) ?_
      refine qA (qD (qx _ _ _)) ?_
      apply qO
      · exact qD (qX _ _ _)
      · refine qA (qD (zW _ _ _)) ?_
        apply qG
        exact qD (qX _ _ _)

private lemma antipodeConvId_eq_zero {R : QAlg.{u}} {A : GradedBasis.{v}} :
    ∀ w : List A.Idx, w ≠ [] → LinEq (antipodeConvId R A w) Lin.zero := by
  have hmain : ∀ n (w : List A.Idx), w.length = n → w ≠ [] →
      LinEq (antipodeConvId R A w) Lin.zero := by
    intro n
    induction n with
    | zero =>
      intro w hlen hne
      exact absurd (List.eq_nil_of_length_eq_zero hlen) hne
    | succ k ih =>
      intro w hlen hne
      cases k with
      | zero =>
        rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · exact absurd rfl hne
        · unfold antipodeConvId
          simp only [List.length_singleton, antipodeConvId.go, antipodeList,
                     List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
                     wordDeg, zO, qu]
          intro l
          rw [qQ, qb, qB _ _ l, qq,
              qN _ _ _ l, qJ, qC _ _ _ l,
              qB _ _ l, qB _ _ l, qf,
              List.nil_append, zu, R.one_mul, R.add_neg]
        · simp at hlen
      | succ m =>
        rcases w with _ | ⟨a, tail⟩
        · exact absurd rfl hne
        have htail_ne : tail ≠ [] := by intro h; subst h; simp at hlen
        let mid := tail.dropLast
        let c := tail.getLast htail_ne
        have htail_eq : tail = mid ++ [c] := (qs htail_ne).symm
        have hw_eq : a :: tail = (a :: mid) ++ [c] := by rw [htail_eq]; rfl
        have hmid_len : mid.length = m := by
          have : tail.length = m + 1 := by simp at hlen; omega
          simp [mid, this]
        rw [hw_eq]
        unfold antipodeConvId
        have hlen_w : ((a :: mid) ++ [c]).length = (a :: mid).length + 1 := by simp
        rw [hlen_w]
        simp only [antipodeConvId.go]
        have hgo := antipodeConvId_go_append (R := R) (A := A) a mid c (a :: mid).length (Nat.le_refl _)
        have htake_all : ((a :: mid) ++ [c]).take ((a :: mid).length + 1) = a :: (mid ++ [c]) := by
          rw [← hlen_w, List.take_length]; rfl
        have hdrop_all : ((a :: mid) ++ [c]).drop ((a :: mid).length + 1) = [] := by
          rw [← hlen_w, List.drop_length]
        rw [htake_all, hdrop_all]
        have hlast : LinEq
            (Lin.lift (fun u => shList R A u []) (antipodeList R A (a :: (mid ++ [c]))))
            (Lin.smul (R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid ++ [c])))))
              (Lin.lift (fun w => Lin.single (w ++ [a]))
                (Lin.lift (fun u => shList R A u ((mid ++ [c]).drop (mid.length + 1)))
                  (antipodeList R A ((mid ++ [c]).take (mid.length + 1)))))) := by
          have hlen_v : (mid ++ [c]).length = mid.length + 1 := by simp
          rw [← hlen_v, List.take_length, List.drop_length]
          simp only [antipodeList]
          refine qA (qN _ _ _) ?_
          apply qG
          refine qA (qC _ _ _) ?_
          refine qA ?_ (qD (qC _ _ _))
          apply qH
          intro u
          refine qA (qB _ _) ?_
          rw [qf, qf]
          exact qD (qB _ _)
        refine qA (qO hgo hlast) ?_
        have hulen : (a :: mid).length = mid.length + 1 := rfl
        rw [hulen]
        refine qA (qx _ _ _) ?_
        have hih_u : LinEq (antipodeConvId.go R A (a :: mid) (mid.length + 1)) Lin.zero :=
          ih (a :: mid) (by simp [hmid_len]) (by simp)
        have hih_v : LinEq (antipodeConvId.go R A (mid ++ [c]) (mid.length + 1)) Lin.zero := by
          have h := ih (mid ++ [c]) (by simp [hmid_len]) (by simp)
          unfold antipodeConvId at h
          have hl : (mid ++ [c]).length = mid.length + 1 := by simp
          rw [hl] at h
          exact h
        have h1 : LinEq (Lin.lift (fun w => Lin.single (w ++ [c]))
            (antipodeConvId.go R A (a :: mid) (mid.length + 1))) Lin.zero :=
          qA (qE _ hih_u) (qn _)
        have h2 : LinEq
            (Lin.add
              (Lin.smul (R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid ++ [c])))))
                (Lin.lift (fun w => Lin.single (w ++ [a])) (antipodeConvId.go R A (mid ++ [c]) mid.length)))
              (Lin.smul (R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid ++ [c])))))
                (Lin.lift (fun w => Lin.single (w ++ [a]))
                  (Lin.lift (fun u => shList R A u ((mid ++ [c]).drop (mid.length + 1)))
                    (antipodeList R A ((mid ++ [c]).take (mid.length + 1)))))))
            Lin.zero := by
          refine qA (qD (zW _ _ _)) ?_
          refine qA (qG _ (qD (qX _ _ _))) ?_
          refine qA (qG _ (qE _ hih_v)) ?_
          exact qA (qG _ (qn _)) (zr _)
        exact qA (qO h1 h2) (linEq_zero_add _)
  intro w hne
  exact hmain w.length w rfl hne

/-- Right-recursive step for antipodeConvEuler.go. -/
private lemma antipodeConvEuler_go_append {R : QAlg.{u}} {A : GradedBasis.{v}}
    (a : A.Idx) (mid : List A.Idx) (c : A.Idx) :
    ∀ k, k ≤ (a :: mid).length →
      LinEq (antipodeConvEuler.go R A ((a :: mid) ++ [c]) ((a :: mid) ++ [c]).length k)
        (Lin.add
          (Lin.lift (fun w => Lin.single (w ++ [c]))
            (Lin.add (antipodeConvEuler.go R A (a :: mid) (a :: mid).length k)
                     (antipodeConvId.go R A (a :: mid) k)))
          (match k with
           | 0 => Lin.zero
           | m + 1 =>
             Lin.smul (R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid ++ [c])))))
               (Lin.lift (fun w => Lin.single (w ++ [a]))
                 (antipodeConvEuler.go R A (mid ++ [c]) (mid ++ [c]).length m)))) := by
  intro k hk
  have hlen_w : ((a :: mid) ++ [c]).length = (a :: mid).length + 1 := by simp
  induction k with
  | zero =>
    simp only [antipodeConvEuler.go, antipodeConvId.go, antipodeList]
    refine qA (qG _ (qB _ _)) ?_
    rw [qq]
    refine qA ?_ (qD (zn _))
    refine qA ?_ (qD (qX _ _ _))
    refine qA ?_ (qD (qO
      (qA (qN _ _ _) (qG _ (qA (qE _ (qB _ _))
        (by rw [qq]; exact qB _ _))))
      (qA (qE _ (qB _ _))
        (by rw [qq]; exact qB _ _))))
    intro l
    rw [hlen_w, qQ, qJ, qJ, qalg_ofNat_add, zA]
    simp only [QAlg.ofNat, R.zero_add, R.one_mul]
  | succ m ih =>
    simp only [antipodeConvEuler.go, antipodeConvId.go]
    have hm : m ≤ mid.length := by simp at hk; omega
    have htake : ((a :: mid) ++ [c]).take (m + 1) = a :: mid.take m := by
      simp [List.take_append_of_le_length hm]
    have hdrop : ((a :: mid) ++ [c]).drop (m + 1) = mid.drop m ++ [c] := by
      simp [List.drop_append_of_le_length hm]
    have htake_u : (a :: mid).take (m + 1) = a :: mid.take m := rfl
    have hdrop_u : (a :: mid).drop (m + 1) = mid.drop m := rfl
    have hsub_eq : ((a :: mid) ++ [c]).length - (m + 1) = ((a :: mid).length - (m + 1)) + 1 := by
      simp at hk ⊢; omega
    have hsub_v : (mid ++ [c]).length - m = ((a :: mid) ++ [c]).length - (m + 1) := by
      simp
    rw [htake, hdrop, htake_u, hdrop_u]
    have hnew : LinEq
        (Lin.lift (fun u => shList R A u (mid.drop m ++ [c])) (antipodeList R A (a :: mid.take m)))
        (Lin.add
          (Lin.lift (fun w => Lin.single (w ++ [c]))
            (Lin.lift (fun u => shList R A u (mid.drop m)) (antipodeList R A (a :: mid.take m))))
          (Lin.smul (R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid ++ [c])))))
            (Lin.lift (fun w => Lin.single (w ++ [a]))
              (Lin.lift (fun u => shList R A u ((mid ++ [c]).drop m))
                (antipodeList R A ((mid ++ [c]).take m)))))) := by
      have hmtake : (mid ++ [c]).take m = mid.take m := List.take_append_of_le_length hm
      have hmdrop : (mid ++ [c]).drop m = mid.drop m ++ [c] := List.drop_append_of_le_length hm
      rw [hmtake, hmdrop]
      simp only [antipodeList]
      refine qA (qN _ _ _) ?_
      refine qA (qG _ (qC _ _ _)) ?_
      refine qA (qG _ (qH (fun u => by
        refine qA (qB _ _) ?_
        exact shList_append_right u (mid.drop m) a c) _)) ?_
      refine qA (qG _ (linEq_lift_add_fn _ _ _)) ?_
      refine qA (zW _ _ _) ?_
      refine qA (linEq_add_comm _ _) ?_
      apply qO
      · refine qA ?_ (qD (qE _ (qN _ _ _)))
        refine qA ?_ (qD (qN _ _ _))
        apply qG
        refine qA ?_ (qD (qE _ (qC _ _ _)))
        refine qA ?_ (qD (qC _ _ _))
        apply qH
        intro u
        refine qA ?_ (qD (qE _ (qB _ _)))
        exact qP _
      · refine qA (qG _ (qj _ _ _)) ?_
        refine qA (qp _ _ _) ?_
        have hsign :
            R.mul (R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid.take m)))))
                  (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid.drop m ++ [c])))) =
            R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid ++ [c])))) := by
          rw [zu, ql R _ _ (qL _ _) (qL _ _)]
          rw [← qU, ← zV, ← List.append_assoc, List.take_append_drop]
        rw [hsign]
        apply qG
        exact qD (qC _ _ _)
    refine qA (qO (ih (by omega))
      (qA (qG _ hnew) (zW _ _ _))) ?_
    have hcoeff_split : ∀ (X : Lin R (List A.Idx)),
        LinEq (Lin.smul (R.ofNat (((a :: mid) ++ [c]).length - (m + 1))) (Lin.lift (fun w => Lin.single (w ++ [c])) X))
              (Lin.lift (fun w => Lin.single (w ++ [c]))
                (Lin.add (Lin.smul (R.ofNat ((a :: mid).length - (m + 1))) X) X)) := by
      intro X l
      rw [hsub_eq, qalg_ofNat_add, qX _ _ _ l, qQ,
          qN _ _ _ l, qJ, qJ, zA]
      simp only [QAlg.ofNat, R.zero_add, R.one_mul]
    have hcoeff_a : ∀ (Y : Lin R (List A.Idx)),
        LinEq (Lin.smul (R.ofNat (((a :: mid) ++ [c]).length - (m + 1)))
                (Lin.smul (R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid ++ [c])))))
                  (Lin.lift (fun w => Lin.single (w ++ [a])) Y)))
              (Lin.smul (R.neg (R.ofInt (koszulSign (A.deg a) (wordDeg A (mid ++ [c])))))
                (Lin.lift (fun w => Lin.single (w ++ [a]))
                  (Lin.smul (R.ofNat ((mid ++ [c]).length - m)) Y))) := by
      intro Y l
      rw [hsub_v, qJ, qJ, qJ, qN _ _ _ l, qJ,
          ← R.mul_assoc, ← R.mul_assoc, R.mul_comm (R.ofNat _)]
    refine qA (qO (qP _) (qO (hcoeff_split _) (hcoeff_a _))) ?_
    cases m with
    | zero =>
      simp only [antipodeConvEuler.go, antipodeList, List.take_zero, List.drop_zero, Nat.sub_zero]
      refine qA (qO (zn _) (qP _)) ?_
      refine qA (qD (qx _ _ _)) ?_
      apply qO
      · refine qA (qD (qX _ _ _)) ?_
        apply qE
        intro l
        simp only [qQ]
        rw [R.add_assoc, ← R.add_assoc (Lin.coeff (antipodeConvId.go R A (a :: mid) 0) l),
            R.add_comm (Lin.coeff (antipodeConvId.go R A (a :: mid) 0) l),
            R.add_assoc, ← R.add_assoc]
      · exact qP _
    | succ m' =>
      refine qA (qx _ _ _) ?_
      refine qA (qO (qP _)
        (qA (qD (qx _ _ _))
          (qA (qO (linEq_add_comm _ _) (qP _))
            (qx _ _ _)))) ?_
      refine qA (qD (qx _ _ _)) ?_
      apply qO
      · refine qA (qD (qX _ _ _)) ?_
        apply qE
        intro l
        simp only [qQ]
        rw [R.add_assoc, ← R.add_assoc (Lin.coeff (antipodeConvId.go R A (a :: mid) (m' + 1)) l),
            R.add_comm (Lin.coeff (antipodeConvId.go R A (a :: mid) (m' + 1)) l),
            R.add_assoc, ← R.add_assoc]
      · refine qA (qD (zW _ _ _)) ?_
        apply qG
        exact qD (qX _ _ _)

private lemma dynkinList_eq_antipodeConvEuler {R : QAlg.{u}} {A : GradedBasis.{v}} :
    ∀ w : List A.Idx, w ≠ [] → LinEq (dynkinList R A w) (antipodeConvEuler R A w) := by
  have hmain : ∀ n (w : List A.Idx), w.length = n → w ≠ [] →
      LinEq (dynkinList R A w) (antipodeConvEuler R A w) := by
    intro n
    induction n with
    | zero =>
      intro w hlen hne
      exact absurd (List.eq_nil_of_length_eq_zero hlen) hne
    | succ k ih =>
      intro w hlen hne
      cases k with
      | zero =>
        rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · exact absurd rfl hne
        · unfold antipodeConvEuler
          simp only [dynkinList, List.length_singleton, antipodeConvEuler.go, antipodeList,
                     Nat.sub_self, QAlg.ofNat, R.zero_add]
          intro l
          rw [qQ, qJ, qJ, R.one_mul, qT, qh,
              qB _ _ l, qq]
        · simp at hlen
      | succ m =>
        rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · exact absurd rfl hne
        · simp at hlen
        · let tail := b :: rest
          let init := (a :: tail).dropLast
          let last := tail.getLast (by simp)
          have htail_eq : tail = tail.dropLast ++ [last] :=
            (qs (by simp : tail ≠ [])).symm
          have hinit_eq : init = a :: tail.dropLast := by
            simp [init, List.dropLast]
          have hw_eq : a :: tail = (a :: tail.dropLast) ++ [last] := by
            show a :: tail = a :: (tail.dropLast ++ [last])
            rw [← htail_eq]
          have htail_len : tail.length = m + 1 := by
            simp [tail] at hlen ⊢; omega
          have hlen_init : (a :: tail.dropLast).length = m + 1 := by
            simp [htail_len]
          have hlen_tail : (tail.dropLast ++ [last]).length = m + 1 := by
            rw [← htail_eq]; exact htail_len
          have hdyn : dynkinList R A (a :: b :: rest) =
              Lin.sub
                (Lin.lift (fun u => Lin.single (u ++ [last])) (dynkinList R A (a :: tail.dropLast)))
                (Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A (tail.dropLast ++ [last]))))
                  (Lin.lift (fun u => Lin.single (u ++ [a])) (dynkinList R A (tail.dropLast ++ [last])))) := by
            rw [dynkinList]
            rw [← htail_eq, ← hinit_eq]
          rw [hdyn]
          have heul : LinEq (antipodeConvEuler R A (a :: b :: rest))
              (antipodeConvEuler.go R A ((a :: tail.dropLast) ++ [last])
                ((a :: tail.dropLast) ++ [last]).length (a :: tail.dropLast).length) := by
            change LinEq (antipodeConvEuler R A (a :: tail)) _
            rw [hw_eq]
            unfold antipodeConvEuler
            have hl : ((a :: tail.dropLast) ++ [last]).length = (a :: tail.dropLast).length + 1 := by simp
            have hstep : antipodeConvEuler.go R A ((a :: tail.dropLast) ++ [last])
                ((a :: tail.dropLast) ++ [last]).length ((a :: tail.dropLast) ++ [last]).length =
                antipodeConvEuler.go R A ((a :: tail.dropLast) ++ [last])
                ((a :: tail.dropLast) ++ [last]).length ((a :: tail.dropLast).length + 1) :=
              congrArg (antipodeConvEuler.go R A ((a :: tail.dropLast) ++ [last]) ((a :: tail.dropLast) ++ [last]).length) hl
            dsimp only
            rw [hstep]
            simp only [antipodeConvEuler.go]
            rw [← hl, Nat.sub_self]
            exact qA (qO (qP _) (linEq_zero_smul _)) (zn _)
          refine qA ?_ (qD heul)
          refine qA ?_ (qD (antipodeConvEuler_go_append a tail.dropLast last
            (a :: tail.dropLast).length (Nat.le_refl _)))
          have hulen : (a :: tail.dropLast).length = tail.dropLast.length + 1 := rfl
          rw [hulen]
          have hih1 : LinEq (dynkinList R A (a :: tail.dropLast))
              (antipodeConvEuler R A (a :: tail.dropLast)) :=
            ih (a :: tail.dropLast) hlen_init (by simp)
          have hih2 : LinEq (dynkinList R A (tail.dropLast ++ [last]))
              (antipodeConvEuler R A (tail.dropLast ++ [last])) :=
            ih (tail.dropLast ++ [last]) hlen_tail (by simp)
          have hconv0 : LinEq (antipodeConvId.go R A (a :: tail.dropLast) (tail.dropLast.length + 1)) Lin.zero :=
            antipodeConvId_eq_zero (a :: tail.dropLast) (by simp)
          have heul_tail : LinEq (antipodeConvEuler R A (tail.dropLast ++ [last]))
              (antipodeConvEuler.go R A (tail.dropLast ++ [last]) (tail.dropLast ++ [last]).length tail.dropLast.length) := by
            unfold antipodeConvEuler
            have hl : (tail.dropLast ++ [last]).length = tail.dropLast.length + 1 := by simp
            have hstep : antipodeConvEuler.go R A (tail.dropLast ++ [last])
                (tail.dropLast ++ [last]).length (tail.dropLast ++ [last]).length =
                antipodeConvEuler.go R A (tail.dropLast ++ [last])
                (tail.dropLast ++ [last]).length (tail.dropLast.length + 1) :=
              congrArg (antipodeConvEuler.go R A (tail.dropLast ++ [last]) (tail.dropLast ++ [last]).length) hl
            dsimp only
            rw [hstep]
            simp only [antipodeConvEuler.go]
            rw [← hl, Nat.sub_self]
            exact qA (qO (qP _) (linEq_zero_smul _)) (zn _)
          refine qA ?_ (qO
            (qE _ (qD (qA (qO (qP _) hconv0) (zn _))))
            (qP _))
          intro l
          rw [qi, qQ, qJ, qJ, zu]
          congr 1
          · exact qE _ hih1 l
          · congr 1
            congr 1
            exact qE _ (qA hih2 heul_tail) l
  intro w hne
  exact hmain w.length w rfl hne

private lemma qK {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y]
    (P : X → Prop) [DecidablePred P]
    {f g : X → Lin R Y} (u : Lin R X)
    (hzero : ∀ x, P x → Lin.coeff u x = R.zero)
    (heq : ∀ x, ¬ P x → LinEq (f x) (g x)) :
    LinEq (Lin.lift f u) (Lin.lift g u) := by
  intro y
  let ks := zi (u.map Prod.snd)
  have hnd : ks.Nodup := zf _
  have hcu : ∀ p ∈ u, p.2 ∈ ks := fun p hp =>
    (zc _ _).mpr (List.mem_map_of_mem hp)
  rw [← qm f y u ks hnd hcu,
      ← qm g y u ks hnd hcu]
  clear hnd hcu
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [zh, ih]
    congr 1
    by_cases hk : P k
    · rw [hzero k hk, qT, qT]
    · rw [heq k hk y]

private def zP (R : QAlg.{u}) (A : GradedBasis.{v}) : List A.Idx → Lin R (List A.Idx)
  | [] => Lin.zero
  | [_] => Lin.zero
  | a :: b :: rest =>
    Lin.lift (fun u => Lin.single (u ++ [(b :: rest).getLast (by simp)]))
      (dynkinList R A (a :: b :: rest).dropLast)

private def dynLeft (R : QAlg.{u}) (A : GradedBasis.{v}) : List A.Idx → Lin R (List A.Idx)
  | [] => Lin.zero
  | [_] => Lin.zero
  | a :: b :: rest =>
    Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A (b :: rest))))
      (Lin.lift (fun u => Lin.single (u ++ [a])) (dynkinList R A (b :: rest)))

private lemma dynRight_append {R : QAlg.{u}} {A : GradedBasis.{v}}
    (w : List A.Idx) (hw : w ≠ []) (c : A.Idx) :
    zP R A (w ++ [c]) = Lin.lift (fun u => Lin.single (u ++ [c])) (dynkinList R A w) := by
  rcases w with _ | ⟨a, tl⟩
  · exact absurd rfl hw
  · cases tl with
    | nil => simp [zP, List.dropLast]
    | cons b rest =>
      simp only [List.cons_append, zP]
      have hlast : (b :: (rest ++ [c])).getLast (by simp) = c := by
        show ((b :: rest) ++ [c]).getLast (by simp) = c
        exact List.getLast_concat
      have hdrop : (a :: b :: (rest ++ [c])).dropLast = a :: b :: rest := by
        show ((a :: b :: rest) ++ [c]).dropLast = a :: b :: rest
        exact List.dropLast_concat
      rw [hlast, hdrop]

private lemma dynLeft_cons {R : QAlg.{u}} {A : GradedBasis.{v}}
    (a : A.Idx) (w : List A.Idx) (hw : w ≠ []) :
    dynLeft R A (a :: w) =
    Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A w)))
      (Lin.lift (fun u => Lin.single (u ++ [a])) (dynkinList R A w)) := by
  rcases w with _ | ⟨b, rest⟩
  · exact absurd rfl hw
  · rfl

/-- The graded Dynkin operator annihilates all nontrivial shuffles: D_n(u sh v) = 0. -/
private lemma dynkinList_shList_eq_zero {R : QAlg.{u}} {A : GradedBasis.{v}} :
    ∀ u v : List A.Idx, u ≠ [] → v ≠ [] →
      LinEq (Lin.lift (dynkinList R A) (shList R A u v)) Lin.zero := by
  have hmain : ∀ n (u v : List A.Idx), u.length + v.length = n → u ≠ [] → v ≠ [] →
      LinEq (Lin.lift (dynkinList R A) (shList R A u v)) Lin.zero := by
    intro n
    induction n with
    | zero =>
      intro u v hlen hu _
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hu
    | succ k ih =>
      intro u v hlen hu hv
      have hu_len : 1 ≤ u.length := by cases u <;> simp_all
      have hv_len : 1 ≤ v.length := by cases v <;> simp_all
      -- Split dynkinList = dynRight - dynLeft on support of shList u v (all words have length >= 2)
      have hsplit : LinEq (Lin.lift (dynkinList R A) (shList R A u v))
          (Lin.sub (Lin.lift (zP R A) (shList R A u v))
                   (Lin.lift (dynLeft R A) (shList R A u v))) := by
        refine qA ?_ (zp (zP R A) (dynLeft R A) (shList R A u v))
        refine qK (fun l => l.length < 2) (shList R A u v) ?_ ?_
        · intro l hl
          exact qz u v l (by omega)
        · intro l hl
          rcases l with _ | ⟨x, _ | ⟨y, rest⟩⟩
          · simp at hl
          · simp at hl
          · simp only [dynkinList, zP, dynLeft]; exact qP _
      refine qA hsplit ?_
      -- Evaluate dynRight part via shList_append_right:
      let u' := u.dropLast
      let x := u.getLast hu
      let v' := v.dropLast
      let y := v.getLast hv
      have hu_eq : u = u' ++ [x] := (qs hu).symm
      have hv_eq : v = v' ++ [y] := (qs hv).symm
      have hright_eval : LinEq (Lin.lift (zP R A) (shList R A u v))
          (Lin.add
            (if hu' : u' = [] then
              Lin.smul (R.ofInt (koszulSign (A.deg x) (wordDeg A v)))
                (Lin.lift (fun w => Lin.single (w ++ [x])) (dynkinList R A v))
             else Lin.zero)
            (if hv' : v' = [] then
              Lin.lift (fun w => Lin.single (w ++ [y])) (dynkinList R A u)
             else Lin.zero)) := by
        have hsh : LinEq (shList R A u v)
            (Lin.add
              (Lin.smul (R.ofInt (koszulSign (A.deg x) (wordDeg A v)))
                (Lin.lift (fun w => Lin.single (w ++ [x])) (shList R A u' v)))
              (Lin.lift (fun w => Lin.single (w ++ [y])) (shList R A u v'))) := by
          have h := shList_append_right (R := R) (A := A) u' v' x y
          rw [← hu_eq, ← hv_eq] at h
          exact h
        refine qA (qE _ hsh) ?_
        refine qA (qX _ _ _) ?_
        apply qO
        · refine qA (qN _ _ _) ?_
          refine qA (qG _ (qC _ _ _)) ?_
          have hinner : LinEq
              (Lin.lift (fun w => Lin.lift (zP R A) (Lin.single (w ++ [x]))) (shList R A u' v))
              (Lin.lift (fun w => Lin.single (w ++ [x])) (Lin.lift (dynkinList R A) (shList R A u' v))) := by
            refine qA ?_ (qD (qC _ _ _))
            refine qK (fun w => w = []) (shList R A u' v) ?_ ?_
            · intro w hw; subst hw
              exact qz u' v [] (by simp; omega)
            · intro w hw
              refine qA (qB _ _) ?_
              rw [dynRight_append w hw x]
              exact qP _
          refine qA (qG _ hinner) ?_
          by_cases hu'0 : u' = []
          · rw [dif_pos hu'0, hu'0, qq]
            exact qG _ (qE _ (qB _ _))
          · rw [dif_neg hu'0]
            have hih := ih u' v (by have hu'l : u'.length = u.length - 1 := List.length_dropLast; omega) hu'0 hv
            exact qA (qG _ (qA (qE _ hih) (qn _)))
              (zr _)
        · refine qA (qC _ _ _) ?_
          have hinner : LinEq
              (Lin.lift (fun w => Lin.lift (zP R A) (Lin.single (w ++ [y]))) (shList R A u v'))
              (Lin.lift (fun w => Lin.single (w ++ [y])) (Lin.lift (dynkinList R A) (shList R A u v'))) := by
            refine qA ?_ (qD (qC _ _ _))
            refine qK (fun w => w = []) (shList R A u v') ?_ ?_
            · intro w hw; subst hw
              exact qz u v' [] (by simp; omega)
            · intro w hw
              refine qA (qB _ _) ?_
              rw [dynRight_append w hw y]
              exact qP _
          refine qA hinner ?_
          by_cases hv'0 : v' = []
          · rw [dif_pos hv'0, hv'0, qf]
            exact qE _ (qB _ _)
          · rw [dif_neg hv'0]
            have hih := ih u v' (by have hv'l : v'.length = v.length - 1 := List.length_dropLast; omega) hu hv'0
            exact qA (qE _ hih) (qn _)
      -- Evaluate dynLeft part via shList_cons_cons:
      rcases u with _ | ⟨a, us⟩
      · exact absurd rfl hu
      rcases v with _ | ⟨b, vs⟩
      · exact absurd rfl hv
      have hleft_eval : LinEq (Lin.lift (dynLeft R A) (shList R A (a :: us) (b :: vs)))
          (Lin.add
            (if hus : us = [] then
              Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A (b :: vs))))
                (Lin.lift (fun w => Lin.single (w ++ [a])) (dynkinList R A (b :: vs)))
             else Lin.zero)
            (if hvs : vs = [] then
              Lin.lift (fun w => Lin.single (w ++ [b])) (dynkinList R A (a :: us))
             else Lin.zero)) := by
        rw [zL]
        refine qA (qX _ _ _) ?_
        apply qO
        · refine qA (qC _ _ _) ?_
          have hinner : LinEq
              (Lin.lift (fun w => Lin.lift (dynLeft R A) (Lin.single (a :: w))) (shList R A us (b :: vs)))
              (Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A us + wordDeg A (b :: vs))))
                (Lin.lift (fun w => Lin.single (w ++ [a])) (Lin.lift (dynkinList R A) (shList R A us (b :: vs))))) := by
            refine qA ?_ (qG _ (qD (qC _ _ _)))
            refine qA ?_ (qj _ _ _)
            refine qK
              (fun w => w = [] ∨ wordDeg A w ≠ wordDeg A us + wordDeg A (b :: vs))
              (shList R A us (b :: vs)) ?_ ?_
            · intro w hw
              rcases hw with rfl | hdeg
              · exact qz us (b :: vs) [] (by simp)
              · exact shList_deg_zero us (b :: vs) w hdeg
            · intro w hw
              have hw_ne : w ≠ [] := fun h => hw (Or.inl h)
              have hw_deg : wordDeg A w = wordDeg A us + wordDeg A (b :: vs) :=
                Classical.byContradiction (fun h => hw (Or.inr h))
              refine qA (qB _ _) ?_
              rw [dynLeft_cons a w hw_ne, hw_deg]
              exact qP _
          refine qA hinner ?_
          by_cases hus0 : us = []
          · rw [dif_pos hus0, hus0, qq]
            simp only [wordDeg, Int.zero_add]
            exact qG _ (qE _ (qB _ _))
          · rw [dif_neg hus0]
            have hih := ih us (b :: vs) (by simp [List.length_cons] at hlen ⊢; omega) hus0 (by simp)
            exact qA (qG _ (qA (qE _ hih) (qn _)))
              (zr _)
        · refine qA (qN _ _ _) ?_
          refine qA (qG _ (qC _ _ _)) ?_
          have hinner : LinEq
              (Lin.lift (fun w => Lin.lift (dynLeft R A) (Lin.single (b :: w))) (shList R A (a :: us) vs))
              (Lin.smul (R.ofInt (koszulSign (A.deg b) (wordDeg A (a :: us) + wordDeg A vs)))
                (Lin.lift (fun w => Lin.single (w ++ [b])) (Lin.lift (dynkinList R A) (shList R A (a :: us) vs)))) := by
            refine qA ?_ (qG _ (qD (qC _ _ _)))
            refine qA ?_ (qj _ _ _)
            refine qK
              (fun w => w = [] ∨ wordDeg A w ≠ wordDeg A (a :: us) + wordDeg A vs)
              (shList R A (a :: us) vs) ?_ ?_
            · intro w hw
              rcases hw with rfl | hdeg
              · exact qz (a :: us) vs [] (by simp; omega)
              · exact shList_deg_zero (a :: us) vs w hdeg
            · intro w hw
              have hw_ne : w ≠ [] := fun h => hw (Or.inl h)
              have hw_deg : wordDeg A w = wordDeg A (a :: us) + wordDeg A vs :=
                Classical.byContradiction (fun h => hw (Or.inr h))
              refine qA (qB _ _) ?_
              rw [dynLeft_cons b w hw_ne, hw_deg]
              exact qP _
          refine qA (qG _ hinner) ?_
          refine qA (qp _ _ _) ?_
          by_cases hvs0 : vs = []
          · rw [dif_pos hvs0, hvs0, qf]
            simp only [wordDeg, Int.add_zero]
            rw [ql R _ _ (qL _ _) (qL _ _),
                zM, qu]
            exact qA (zQ _) (qE _ (qB _ _))
          · rw [dif_neg hvs0]
            have hih := ih (a :: us) vs (by simp [List.length_cons] at hlen ⊢; omega) (by simp) hvs0
            exact qA (qG _ (qA (qE _ hih) (qn _)))
              (zr _)
      -- Compare hright_eval and hleft_eval: they are IDENTICAL!
      refine qA (qy hright_eval hleft_eval) ?_
      have heq_if1 :
          (if hu' : u' = [] then
            Lin.smul (R.ofInt (koszulSign (A.deg x) (wordDeg A (b :: vs))))
              (Lin.lift (fun w => Lin.single (w ++ [x])) (dynkinList R A (b :: vs)))
           else Lin.zero) =
          (if hus : us = [] then
            Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A (b :: vs))))
              (Lin.lift (fun w => Lin.single (w ++ [a])) (dynkinList R A (b :: vs)))
           else Lin.zero) := by
        cases us with
        | nil => simp [u', x]
        | cons a2 us2 =>
          have h1 : u' ≠ [] := by simp [u']
          rw [dif_neg h1, dif_neg (by simp)]
      have heq_if2 :
          (if hv' : v' = [] then
            Lin.lift (fun w => Lin.single (w ++ [y])) (dynkinList R A (a :: us))
           else Lin.zero) =
          (if hvs : vs = [] then
            Lin.lift (fun w => Lin.single (w ++ [b])) (dynkinList R A (a :: us))
           else Lin.zero) := by
        cases vs with
        | nil => simp [v', y]
        | cons b2 vs2 =>
          have h1 : v' ≠ [] := by simp [v']
          rw [dif_neg h1, dif_neg (by simp)]
      rw [heq_if1, heq_if2]
      exact linEq_sub_self _
  intro u v hu hv
  exact hmain (u.length + v.length) u v rfl hu hv

private lemma dynkinList_length_zero {R : QAlg.{u}} {A : GradedBasis.{v}} :
    ∀ (w l : List A.Idx), l.length ≠ w.length → Lin.coeff (dynkinList R A w) l = R.zero := by
  have hmain : ∀ n (w l : List A.Idx), w.length = n → l.length ≠ w.length →
      Lin.coeff (dynkinList R A w) l = R.zero := by
    intro n
    induction n with
    | zero =>
      intro w l hw _
      have : w = [] := List.eq_nil_of_length_eq_zero hw
      subst this; simp [dynkinList, qb]
    | succ k ih =>
      intro w l hw hne
      cases k with
      | zero =>
        rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · simp at hw
        · simp only [dynkinList, qM]
          have hneq : [a] ≠ l := fun h => hne (by rw [← h])
          rw [if_neg hneq]
        · simp at hw
      | succ m =>
        rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · simp at hw
        · simp at hw
        · rw [dynkinList]
          rw [qi, qJ]
          have hlift_app : ∀ (c : A.Idx) (t : Lin R (List A.Idx)),
              (∀ z, z.length ≠ m + 1 → Lin.coeff t z = R.zero) →
              Lin.coeff (Lin.lift (fun u => Lin.single (u ++ [c])) t) l = R.zero := by
            intro c t ht
            let ks := zi (t.map Prod.snd)
            have hnd : ks.Nodup := zf _
            have hcu : ∀ p ∈ t, p.2 ∈ ks := fun p hp =>
              (zc _ _).mpr (List.mem_map_of_mem hp)
            rw [← qm _ l t ks hnd hcu]
            clear hnd hcu
            induction ks with
            | nil => rfl
            | cons z zs ihz =>
              simp only [zh, ihz, qh]
              rw [qM]
              by_cases hz : z.length = m + 1
              · have hzl : z ++ [c] ≠ l := fun h => hne (by rw [← h, List.length_append, hz, hw]; simp)
                rw [if_neg hzl, qF]
              · rw [ht z hz, qT]
          have h1 := hlift_app ((b :: rest).getLast (by simp)) (dynkinList R A (a :: b :: rest).dropLast)
            (fun z hz => ih _ z (by simp at hw ⊢; omega) (by simp at hw ⊢; omega))
          have h2 := hlift_app a (dynkinList R A (b :: rest))
            (fun z hz => ih _ z (by simp at hw ⊢; omega) (by simp at hw ⊢; omega))
          rw [h1, h2, qF, zS, R.zero_add]
  intro w l hne
  exact hmain w.length w l rfl hne

private lemma zg {R : QAlg.{u}} {A : GradedBasis.{v}} (n : Nat)
    (v : Lin R (List A.Idx)) (hsupp : ∀ l, l.length ≠ n → Lin.coeff v l = R.zero) :
    LinEq (dynkinLin R A n (qa R A n v))
          (qa R A n (Lin.lift (dynkinList R A) v)) := by
  intro w
  rw [qZ]
  -- Both sides are linear lifts of v; evaluate via sumKeysR
  let ks := zi (v.map Prod.snd)
  have hnd : ks.Nodup := zf _
  have hcu : ∀ p ∈ v, p.2 ∈ ks := fun p hp =>
    (zc _ _).mpr (List.mem_map_of_mem hp)
  have hcomp : LinEq (dynkinLin R A n (qa R A n v))
      (Lin.lift (fun l => Lin.lift (dynkinWord R A)
        (if h : l.length = n then Lin.single ⟨l, h⟩ else Lin.zero)) v) :=
    qC _ _ v
  rw [hcomp w, ← qm _ w v ks hnd hcu,
      ← qm _ w.1 v ks hnd hcu]
  clear hnd hcu hcomp
  induction ks with
  | nil => rfl
  | cons l rest ih =>
    simp only [zh, ih]
    congr 1
    by_cases hl : l.length = n
    · rw [dif_pos hl, qB _ _ w]
      unfold dynkinWord
      exact congrArg (R.mul _) (qZ n (dynkinList R A l) w)
    · rw [hsupp l hl, qT, qT]

private lemma qw {R : QAlg.{u}} {A : GradedBasis.{v}}
    (n : Nat) (v : Lin R (Word A n)) (hv : InShuffleIdeal R A n v) :
    LinEq (dynkinLin R A n v) Lin.zero := by
  induction hv with
  | of_linEq h _ ih =>
    exact qA (qE _ (qD h)) ih
  | zero => exact qn _
  | add _ _ ih1 ih2 =>
    exact qA (qX _ _ _) (qA (qO ih1 ih2) (zn _))
  | smul r _ ih =>
    exact qA (qN _ _ _) (qA (qG _ ih) (zr _))
  | gen_sh p q hp hq hpq u w =>
    have hgen : ∀ (m : Nat) (hm : p + q = m), LinEq (dynkinLin R A m (hm ▸ shWord R A u w)) Lin.zero := by
      intro m hm; subst hm
      have hsh_eq : shWord R A u w = qa R A (p + q) (shList R A u.1 w.1) := rfl
      rw [hsh_eq]
      refine qA (zg (p + q) (shList R A u.1 w.1)
        (fun l hl => qz u.1 w.1 l (by rw [u.2, w.2]; exact hl))) ?_
      have hu_ne : u.1 ≠ [] := by intro h; have := u.2; rw [h] at this; simp at this; omega
      have hw_ne : w.1 ≠ [] := by intro h; have := w.2; rw [h] at this; simp at this; omega
      exact qA (qE _ (dynkinList_shList_eq_zero u.1 w.1 hu_ne hw_ne))
        (qn _)
    exact hgen n hpq

private lemma antipodeList_length_zero {R : QAlg.{u}} {A : GradedBasis.{v}} :
    ∀ (w l : List A.Idx), l.length ≠ w.length → Lin.coeff (antipodeList R A w) l = R.zero := by
  intro w
  induction w with
  | nil =>
    intro l hl
    simp only [antipodeList, qM]
    rw [if_neg (fun h => hl (by rw [← h]))]
  | cons a us ih =>
    intro l hl
    simp only [antipodeList, qJ]
    have h0 : Lin.coeff (Lin.lift (fun u => Lin.single (u ++ [a])) (antipodeList R A us)) l = R.zero := by
      let ks := zi ((antipodeList R A us).map Prod.snd)
      have hnd : ks.Nodup := zf _
      have hcu : ∀ p ∈ antipodeList R A us, p.2 ∈ ks := fun p hp =>
        (zc _ _).mpr (List.mem_map_of_mem hp)
      rw [← qm _ l (antipodeList R A us) ks hnd hcu]
      clear hnd hcu
      induction ks with
      | nil => rfl
      | cons z zs ihz =>
        simp only [zh, ihz, qh]
        rw [qM]
        by_cases hz : z.length = us.length
        · have hne : z ++ [a] ≠ l := fun h => hl (by rw [← h, List.length_append, hz]; simp)
          rw [if_neg hne, qF]
        · rw [ih z hz, qT]
    rw [h0, qF]

private lemma toWordLin_lift_shList_inIdeal {R : QAlg.{u}} {A : GradedBasis.{v}} {n : Nat}
    (p : Nat) (hp : 1 ≤ p) (hpn : p < n) (u : Lin R (List A.Idx)) (v : List A.Idx)
    (hu : ∀ l, l.length ≠ p → Lin.coeff u l = R.zero) (hv : v.length = n - p) :
    InShuffleIdeal R A n (qa R A n (Lin.lift (fun x => shList R A x v) u)) := by
  -- Express via sumKeysR / induction on dedupKeys of u
  let ks := zi (u.map Prod.snd)
  have hnd : ks.Nodup := zf _
  have hcu : ∀ pr ∈ u, pr.2 ∈ ks := fun pr hpr =>
    (zc _ _).mpr (List.mem_map_of_mem hpr)
  have hsum : ∀ (ls : List (List A.Idx)),
      InShuffleIdeal R A n
        (ls.foldr (fun k acc =>
          Lin.add (Lin.smul (Lin.coeff u k) (qa R A n (shList R A k v))) acc) Lin.zero) := by
    intro ls
    induction ls with
    | nil => exact InShuffleIdeal.zero
    | cons k rest ih =>
      simp only [List.foldr]
      apply InShuffleIdeal.add _ ih
      by_cases hk : k.length = p
      · apply InShuffleIdeal.smul
        exact zj k v (by omega) (by omega) (by omega)
      · refine InShuffleIdeal.of_linEq (qD ?_) InShuffleIdeal.zero
        rw [hu k hk]
        exact linEq_zero_smul _
  refine InShuffleIdeal.of_linEq ?_ (hsum ks)
  intro w
  rw [qZ, ← qm (fun x => shList R A x v) w.1 u ks hnd hcu]
  clear hnd hcu hsum
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.foldr, zh, qQ, qJ, qZ, ih]

private lemma zw {R : QAlg.{u}} {A : GradedBasis.{v}}
    {n : Nat} (hn : 1 ≤ n) (w : Word A n) :
    InShuffleIdeal R A n (Lin.sub (dynkinWord R A w) (Lin.smul (R.ofNat n) (Lin.single w))) := by
  have hw_ne : w.1 ≠ [] := by intro h; have := w.2; rw [h] at this; simp at this; omega
  have heq : LinEq (dynkinWord R A w) (qa R A n (antipodeConvEuler R A w.1)) :=
    qE _ (dynkinList_eq_antipodeConvEuler w.1 hw_ne)
  refine InShuffleIdeal.of_linEq
    (qy (qD heq) (qP _)) ?_
  unfold antipodeConvEuler
  have hgo : ∀ k, k ≤ n →
      InShuffleIdeal R A n
        (Lin.sub (qa R A n (antipodeConvEuler.go R A w.1 w.1.length k))
                 (Lin.smul (R.ofNat n) (Lin.single w))) := by
    intro k hk
    induction k with
    | zero =>
      simp only [antipodeConvEuler.go, antipodeList, w.2]
      refine InShuffleIdeal.of_linEq ?_ InShuffleIdeal.zero
      intro z
      rw [qb, qi, qZ, qJ, qJ, qM,
          qB _ _ z.1, qq, qM]
      have hiff : w.1 = z.1 ↔ w = z := ⟨Subtype.ext, congrArg Subtype.val⟩
      rcases Decidable.em (w = z) with rfl | hne
      · simp [R.add_neg]
      · rw [if_neg (fun h => hne (hiff.mp h)), if_neg hne, qF, zS, R.zero_add]
    | succ m ih =>
      simp only [antipodeConvEuler.go]
      have hsplit : LinEq
          (Lin.sub
            (qa R A n
              (Lin.add (antipodeConvEuler.go R A w.1 w.1.length m)
                (Lin.smul (R.ofNat (w.1.length - (m + 1)))
                  (Lin.lift (fun u => shList R A u (w.1.drop (m + 1))) (antipodeList R A (w.1.take (m + 1)))))))
            (Lin.smul (R.ofNat n) (Lin.single w)))
          (Lin.add
            (Lin.sub (qa R A n (antipodeConvEuler.go R A w.1 w.1.length m))
                     (Lin.smul (R.ofNat n) (Lin.single w)))
            (Lin.smul (R.ofNat (w.1.length - (m + 1)))
              (qa R A n (Lin.lift (fun u => shList R A u (w.1.drop (m + 1))) (antipodeList R A (w.1.take (m + 1))))))) := by
        intro z
        simp only [qi, qQ, qZ, qJ]
        rw [R.add_assoc, R.add_comm (R.mul (R.ofNat _) _), ← R.add_assoc]
      refine InShuffleIdeal.of_linEq (qD hsplit) (InShuffleIdeal.add (ih (by omega)) ?_)
      by_cases hlt : m + 1 < n
      · apply InShuffleIdeal.smul
        exact toWordLin_lift_shList_inIdeal (m + 1) (by omega) hlt
          (antipodeList R A (w.1.take (m + 1))) (w.1.drop (m + 1))
          (fun l hl => antipodeList_length_zero (w.1.take (m + 1)) l (by rw [List.length_take, w.2]; omega))
          (by rw [List.length_drop, w.2])
      · have hmeq : w.1.length - (m + 1) = 0 := by rw [w.2]; omega
        rw [hmeq]
        exact InShuffleIdeal.of_linEq (qD (linEq_zero_smul _)) InShuffleIdeal.zero
  dsimp only
  exact hgo w.1.length (by rw [w.2]; exact Nat.le_refl _)

private lemma zI {R : QAlg.{u}} {A : GradedBasis.{v}}
    {n : Nat} (hn : 1 ≤ n) (v : Lin R (Word A n)) :
    InShuffleIdeal R A n (Lin.sub (dynkinLin R A n v) (Lin.smul (R.ofNat n) v)) := by
  induction v with
  | nil =>
    exact InShuffleIdeal.of_linEq (qD (by
      intro z
      rw [qi, qJ, qb]
      change R.add R.zero (R.neg (R.mul (R.ofNat n) R.zero)) = R.zero
      rw [qF, zS, R.zero_add]))
      InShuffleIdeal.zero
  | cons pr rest ih =>
    rcases pr with ⟨r, w⟩
    have hsplit : LinEq
        (Lin.sub (dynkinLin R A n ((r, w) :: rest)) (Lin.smul (R.ofNat n) ((r, w) :: rest)))
        (Lin.add
          (Lin.smul r (Lin.sub (dynkinWord R A w) (Lin.smul (R.ofNat n) (Lin.single w))))
          (Lin.sub (dynkinLin R A n rest) (Lin.smul (R.ofNat n) rest))) := by
      intro z
      unfold dynkinLin
      simp only [qi, qQ, qJ, qY, zd, qM]
      rw [R.left_distrib, R.left_distrib, qv, zC]
      have hrearr : ∀ a1 a2 b1 b2 : R.Carrier,
          R.add (R.add a1 a2) (R.add b1 b2) = R.add (R.add a1 b1) (R.add a2 b2) := by
        intro a1 a2 b1 b2
        rw [R.add_assoc, ← R.add_assoc a2 b1 b2, R.add_comm a2 b1, R.add_assoc b1 a2 b2, ← R.add_assoc]
      rw [hrearr]
      congr 1
      congr 1
      congr 1
      rcases Decidable.em (w = z) with rfl | hne
      · simp [R.one_mul, R.mul_comm]
      · simp [hne, qF]
    exact InShuffleIdeal.of_linEq (qD hsplit)
      (InShuffleIdeal.add (InShuffleIdeal.smul r (zw hn w)) ih)

private lemma dynkinLin_idem {R : QAlg.{u}} {A : GradedBasis.{v}}
    {n : Nat} (hn : 1 ≤ n) (v : Lin R (Word A n)) :
    LinEq (dynkinLin R A n (dynkinLin R A n v)) (Lin.smul (R.ofNat n) (dynkinLin R A n v)) := by
  have h0 : LinEq (dynkinLin R A n (Lin.sub (dynkinLin R A n v) (Lin.smul (R.ofNat n) v))) Lin.zero :=
    qw n _ (zI hn v)
  intro w
  have h1 := h0 w
  unfold dynkinLin at h1 ⊢
  rw [zH _ _ _ w, qi, qN _ _ _ w, qb] at h1
  -- h1 : A + -B = 0  ==>  A = B
  have hadd : R.add (R.add (Lin.coeff (Lin.lift (dynkinWord R A) (Lin.lift (dynkinWord R A) v)) w)
                           (R.neg (Lin.coeff (Lin.smul (R.ofNat n) (Lin.lift (dynkinWord R A) v)) w)))
                    (Lin.coeff (Lin.smul (R.ofNat n) (Lin.lift (dynkinWord R A) v)) w) =
              R.add R.zero (Lin.coeff (Lin.smul (R.ofNat n) (Lin.lift (dynkinWord R A) v)) w) :=
    congrArg (fun t => R.add t _) h1
  rw [R.add_assoc, zl, qh, R.zero_add] at hadd
  exact hadd

private lemma qLie_dynkinLin_eq_smul {R : QAlg.{u}} {A : GradedBasis.{v}}
    {n : Nat} (hn : 1 ≤ n) (v : Lin R (Word A n)) :
    qLie (dynkinLin R A n v) = qLie (Lin.smul (R.ofNat n) v) :=
  zT (zI hn v)

private theorem pillar2 : DynkinHopfConvolutionTheorem.{u, v} := by
  intro R A
  refine ⟨fun w hw => antipodeConvId_eq_zero w hw,
          fun w hw => dynkinList_eq_antipodeConvEuler w hw,
          fun n _hn v hv => qw n v hv,
          fun n hn v => qLie_dynkinLin_eq_smul hn v, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  let Eigen := { x : FreeMod R (Word A n) //
    ∀ v : Lin R (Word A n), x = mkFree v →
      LinEq (dynkinLin R A n v) (Lin.smul (R.ofNat n) v) }
  let toFun : LieCoalgDeg R A n → Eigen :=
    Quot.lift
      (fun v =>
        ⟨mkFree (Lin.smul (R.invNat n hn0) (dynkinLin R A n v)), by
          intro u hu
          have hvu : LinEq (Lin.smul (R.invNat n hn0) (dynkinLin R A n v)) u :=
            mkFree_exact hu
          refine qA (qE _ (qD hvu)) ?_
          refine qA (qN _ _ _) ?_
          refine qA (qG _ (dynkinLin_idem hn v)) ?_
          refine qA (qp _ _ _) ?_
          rw [R.mul_comm]
          refine qA (qD (qp _ _ _)) ?_
          exact qG _ hvu⟩)
      (by
        intro u v huv
        apply Subtype.ext
        apply Quot.sound
        have h0 : LinEq (dynkinLin R A n (Lin.sub u v)) Lin.zero :=
          qw n _ huv
        intro w
        rw [qJ, qJ]
        congr 1
        have h1 := h0 w
        unfold dynkinLin at h1 ⊢
        rw [zH _ _ _ w, qi, qb] at h1
        have hadd := congrArg (fun t => R.add t (Lin.coeff (Lin.lift (dynkinWord R A) v) w)) h1
        rw [R.add_assoc, zl, qh, R.zero_add] at hadd
        exact hadd)
  let invFun : Eigen → LieCoalgDeg R A n :=
    fun x => Quot.lift (fun v => qLie v) (fun _ _ huv => zB huv) x.1
  have hleft : ∀ x : LieCoalgDeg R A n, invFun (toFun x) = x := by
    intro x
    refine Quot.inductionOn x (fun v => ?_)
    change qLie (Lin.smul (R.invNat n hn0) (dynkinLin R A n v)) = qLie v
    have hsm : qLie (Lin.smul (R.invNat n hn0) (dynkinLin R A n v)) =
        qLie (Lin.smul (R.invNat n hn0) (Lin.smul (R.ofNat n) v)) := by
      apply zT
      refine InShuffleIdeal.of_linEq (qD ?_)
        (InShuffleIdeal.smul (R.invNat n hn0) (zI hn v))
      intro w
      simp only [qi, qJ]
      rw [R.left_distrib, zC]
    rw [hsm]
    apply zB
    refine qA (qp _ _ _) ?_
    rw [R.mul_comm, zG R n hn0]
    exact zQ v
  have hright : ∀ x : Eigen, toFun (invFun x) = x := by
    intro x
    rcases x with ⟨xf, hxf⟩
    refine Quot.inductionOn xf (fun v hv => ?_) hxf
    apply Subtype.ext
    change mkFree (Lin.smul (R.invNat n hn0) (dynkinLin R A n v)) = mkFree v
    apply Quot.sound
    refine qA (qG _ (hv v rfl)) ?_
    refine qA (qp _ _ _) ?_
    rw [R.mul_comm, zG R n hn0]
    exact zQ v
  exact ⟨⟨toFun, invFun, hleft, hright⟩, fun v => rfl, fun v hv => rfl⟩

/-! ## Section 4A: Dynkin-2 Exactness and Functoriality of Tensor Powers -/

private lemma qS {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y]
    (f : X → Lin R Y) (u : Lin R X) (y : Y)
    (h : ∀ x, Lin.coeff u x ≠ R.zero → Lin.coeff (f x) y = R.zero) :
    Lin.coeff (Lin.lift f u) y = R.zero := by
  let ks := zi (u.map Prod.snd)
  have hnd : ks.Nodup := zf _
  have hcu : ∀ p ∈ u, p.2 ∈ ks := fun p hp =>
    (zc _ _).mpr (List.mem_map_of_mem hp)
  rw [← qm f y u ks hnd hcu]
  clear hnd hcu
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [zh, ih, qh]
    by_cases hk : Lin.coeff u k = R.zero
    · rw [hk, qT]
    · rw [h k hk, qF]

private lemma linEq_lift_swap {R : QAlg.{u}} {X : Type v} {Y : Type w} {Z : Type x}
    [DecidableEq Z]
    (F : X → Y → Lin R Z) (u : Lin R X) (v : Lin R Y) :
    LinEq (Lin.lift (fun y => Lin.lift (fun x => F x y) u) v)
          (Lin.lift (fun x => Lin.lift (fun y => F x y) v) u) := by
  induction v with
  | nil =>
    change LinEq Lin.zero (Lin.lift (fun x => Lin.zero) u)
    exact qD (linEq_lift_zero_fn u)
  | cons p vs ih =>
    rcases p with ⟨c, y⟩
    show LinEq (Lin.add (Lin.smul c (Lin.lift (fun x => F x y) u))
                        (Lin.lift (fun y => Lin.lift (fun x => F x y) u) vs))
               (Lin.lift (fun x => Lin.add (Lin.smul c (F x y)) (Lin.lift (fun y => F x y) vs)) u)
    refine qA (qO (qP _) ih) ?_
    refine qD (qA (linEq_lift_add_fn _ _ u) ?_)
    apply qO
    · exact qj c (fun x => F x y) u
    · exact qP _

private lemma linEq_lift_tprod {R : QAlg.{u}} {X₁ : Type v} {X₂ : Type v} {Y₁ : Type w} {Y₂ : Type w}
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Y₁] [DecidableEq Y₂]
    (f : X₁ → Lin R Y₁) (g : X₂ → Lin R Y₂) (u : Lin R X₁) (v : Lin R X₂) :
    LinEq (Lin.lift (fun pr : X₁ × X₂ => Lin.tprod (f pr.1) (g pr.2)) (Lin.tprod u v))
          (Lin.tprod (Lin.lift f u) (Lin.lift g v)) := by
  change LinEq
    (Lin.lift (fun pr : X₁ × X₂ => Lin.tprod (f pr.1) (g pr.2))
      (Lin.lift (fun x₁ => Lin.lift (fun x₂ => Lin.single (x₁, x₂)) v) u))
    (Lin.lift (fun y₁ => Lin.lift (fun y₂ => Lin.single (y₁, y₂)) (Lin.lift g v)) (Lin.lift f u))
  refine qA (qC _ _ _) ?_
  refine qD (qA (qC _ _ _) ?_)
  apply qH
  intro x₁
  refine qD (qA (qC _ _ _) ?_)
  refine qA (qH (fun x₂ => qB _ _) v) ?_
  refine qA (linEq_lift_swap (fun y₁ x₂ => Lin.lift (fun y₂ => Lin.single (y₁, y₂)) (g x₂)) (f x₁) v) ?_
  apply qH
  intro y₁
  exact qD (qC _ _ _)

private lemma zX {R : QAlg.{u}} {A : GradedBasis.{v}} {n : Nat}
    {u v : Lin R (Word A n)} (h : qLie u = qLie v) :
    LinEq (dynkinLin R A n u) (dynkinLin R A n v) := by
  let f : LieCoalgDeg R A n → FreeMod R (Word A n) :=
    Quot.lift (fun w => mkFree (dynkinLin R A n w)) (by
      intro w₁ w₂ hw
      apply Quot.sound
      have h0 := qw n _ hw
      intro x
      have hx := h0 x
      unfold dynkinLin at hx ⊢
      rw [zH _ _ _ x, qi, qb] at hx
      have hadd := congrArg (fun t => R.add t (Lin.coeff (Lin.lift (dynkinWord R A) w₂) x)) hx
      rw [R.add_assoc, zl, qh, R.zero_add] at hadd
      exact hadd)
  exact mkFree_exact (congrArg f h)

private def qd (R : QAlg.{u}) (A : GradedBasis.{v}) (p q : Nat)
    (u : Lin R (Word A p × Word A q)) : Lin R (Word A p × Word A q) :=
  Lin.lift (fun pr => Lin.tprod (dynkinWord R A pr.1) (dynkinWord R A pr.2)) u

private lemma zx {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    (u : Lin R (Word A p)) (v : Lin R (Word A q)) :
    LinEq (qd R A p q (Lin.tprod u v))
          (Lin.tprod (dynkinLin R A p u) (dynkinLin R A q v)) :=
  linEq_lift_tprod (dynkinWord R A) (dynkinWord R A) u v

private lemma dynkin2Lin_inShuffleIdeal2_eq_zero {R : QAlg.{u}} {A : GradedBasis.{v}}
    (p q : Nat) (u : Lin R (Word A p × Word A q)) (hu : InShuffleIdeal2 R A p q u) :
    LinEq (qd R A p q u) Lin.zero := by
  induction hu with
  | of_linEq h _ ih =>
    exact qA (qE _ (qD h)) ih
  | zero => exact qn _
  | add _ _ ih₁ ih₂ =>
    exact qA (qX _ _ _)
      (qA (qO ih₁ ih₂) (linEq_zero_add _))
  | smul c _ ih =>
    exact qA (qN _ _ _)
      (qA (qG c ih) (zr c))
  | left_sh hu v =>
    refine qA (zx _ (Lin.single v)) ?_
    refine qA (zD (qw p _ hu) (qP _)) ?_
    exact linEq_tprod_zero_left _
  | right_sh u hv =>
    refine qA (zx (Lin.single u) _) ?_
    refine qA (zD (qP _) (qw q _ hv)) ?_
    exact linEq_tprod_zero_right _

private lemma qLie2_imp_dynkin2_eq {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    {u v : Lin R (Word A p × Word A q)} (h : qLie2 u = qLie2 v) :
    LinEq (qd R A p q u) (qd R A p q v) := by
  let f : LieCoalgDeg2 R A p q → FreeMod R (Word A p × Word A q) :=
    Quot.lift (fun w => mkFree (qd R A p q w)) (by
      intro w₁ w₂ hw
      apply Quot.sound
      have h0 := dynkin2Lin_inShuffleIdeal2_eq_zero p q _ hw
      intro x
      have hx := h0 x
      unfold qd at hx ⊢
      rw [zH _ _ _ x, qi, qb] at hx
      have hadd := congrArg (fun t => R.add t (Lin.coeff
        (Lin.lift (fun pr => Lin.tprod (dynkinWord R A pr.1) (dynkinWord R A pr.2)) w₂) x)) hx
      rw [R.add_assoc, zl, qh, R.zero_add] at hadd
      exact hadd)
  exact mkFree_exact (congrArg f h)

private lemma dynkin2Lin_sub_smul_inIdeal2 {R : QAlg.{u}} {A : GradedBasis.{v}}
    {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) (u : Lin R (Word A p × Word A q)) :
    InShuffleIdeal2 R A p q
      (Lin.sub (qd R A p q u) (Lin.smul (R.mul (R.ofNat p) (R.ofNat q)) u)) := by
  induction u with
  | nil =>
    refine InShuffleIdeal2.of_linEq ?_ InShuffleIdeal2.zero
    intro y
    change R.zero = Lin.coeff (Lin.sub (qd R A p q Lin.zero)
      (Lin.smul (R.mul (R.ofNat p) (R.ofNat q)) Lin.zero)) y
    rw [qi, qd, qn _ y, qJ, qb,
        qF, zS, R.zero_add]
  | cons pr rest ih =>
    rcases pr with ⟨c, ⟨w₁, w₂⟩⟩
    have hsingle : InShuffleIdeal2 R A p q
        (Lin.sub (Lin.tprod (dynkinWord R A w₁) (dynkinWord R A w₂))
                 (Lin.smul (R.mul (R.ofNat p) (R.ofNat q)) (Lin.single (w₁, w₂)))) := by
      have h1 : InShuffleIdeal2 R A p q
          (Lin.tprod (Lin.sub (dynkinWord R A w₁) (Lin.smul (R.ofNat p) (Lin.single w₁)))
                     (dynkinWord R A w₂)) :=
        inShuffleIdeal2_tprod_left (zw hp w₁) _
      have h2 : InShuffleIdeal2 R A p q
          (Lin.tprod (Lin.smul (R.ofNat p) (Lin.single w₁))
                     (Lin.sub (dynkinWord R A w₂) (Lin.smul (R.ofNat q) (Lin.single w₂)))) :=
        zv _ (zw hq w₂)
      refine InShuffleIdeal2.of_linEq ?_ (InShuffleIdeal2.add h1 h2)
      intro z
      rcases z with ⟨z₁, z₂⟩
      simp only [qQ, qR, qi, qJ]
      have hts : Lin.coeff (Lin.single (R := R) (w₁, w₂)) (z₁, z₂) =
          R.mul (Lin.coeff (Lin.single (R := R) w₁) z₁) (Lin.coeff (Lin.single (R := R) w₂) z₂) := by
        rw [← qR]
        exact qD (linEq_tprod_single w₁ w₂) (z₁, z₂)
      rw [hts]
      let a := Lin.coeff (dynkinWord R A w₁) z₁
      let b := Lin.coeff (Lin.single (R := R) w₁) z₁
      let d := Lin.coeff (dynkinWord R A w₂) z₂
      let e := Lin.coeff (Lin.single (R := R) w₂) z₂
      change R.add (R.mul (R.add a (R.neg (R.mul (R.ofNat p) b))) d)
                   (R.mul (R.mul (R.ofNat p) b) (R.add d (R.neg (R.mul (R.ofNat q) e)))) =
             R.add (R.mul a d) (R.neg (R.mul (R.mul (R.ofNat p) (R.ofNat q)) (R.mul b e)))
      rw [zA, zu, R.left_distrib, zC,
          ← R.add_assoc, R.add_assoc (R.mul a d), zl, qh]
      congr 1; congr 1
      rw [R.mul_assoc (R.ofNat p), ← R.mul_assoc b (R.ofNat q) e,
          R.mul_comm b (R.ofNat q), R.mul_assoc (R.ofNat q) b e,
          ← R.mul_assoc (R.ofNat p) (R.ofNat q)]
    have hstep := InShuffleIdeal2.add (InShuffleIdeal2.smul c hsingle) ih
    refine InShuffleIdeal2.of_linEq ?_ hstep
    intro z
    have hcons : LinEq ((c, (w₁, w₂)) :: rest) (Lin.add (Lin.smul c (Lin.single (w₁, w₂))) rest) := by
      intro x
      rw [qQ, qJ, qM]
      simp only [Lin.coeff]
      by_cases hx : (w₁, w₂) = x
      · subst hx; simp [qc]
      · simp [hx, qF, R.zero_add]
    have hd2 : LinEq (qd R A p q ((c, (w₁, w₂)) :: rest))
        (Lin.add (Lin.smul c (Lin.tprod (dynkinWord R A w₁) (dynkinWord R A w₂)))
                 (qd R A p q rest)) := by
      refine qA (qE _ hcons) ?_
      refine qA (qX _ _ _) ?_
      apply qO
      · refine qA (qN _ _ _) ?_
        exact qG c (qB _ _)
      · exact qP _
    rw [qi, hd2 z, qJ, hcons z]
    simp only [qQ, qi, qJ]
    rw [R.left_distrib, zC, R.left_distrib, qv]
    rw [← R.mul_assoc c, R.mul_comm c (R.mul (R.ofNat p) (R.ofNat q)), R.mul_assoc]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [← R.add_assoc, R.add_comm (R.neg _), R.add_assoc]

private lemma qLie2_eq_of_dynkin2_eq {R : QAlg.{u}} {A : GradedBasis.{v}} {p q : Nat}
    (hp : 1 ≤ p) (hq : 1 ≤ q) {u v : Lin R (Word A p × Word A q)}
    (h : LinEq (qd R A p q u) (qd R A p q v)) :
    qLie2 u = qLie2 v := by
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hsub : InShuffleIdeal2 R A p q
      (Lin.smul (R.mul (R.ofNat p) (R.ofNat q)) (Lin.sub u v)) := by
    have h1 := dynkin2Lin_sub_smul_inIdeal2 hp hq u
    have h2 := dynkin2Lin_sub_smul_inIdeal2 hp hq v
    refine InShuffleIdeal2.of_linEq ?_ (inShuffleIdeal2_sub h2 h1)
    intro z
    simp only [qi, qJ]
    rw [h z, qv, zk, R.add_assoc,
        R.add_comm (R.neg (R.mul _ _)), R.add_assoc,
        ← R.add_assoc (Lin.coeff (qd R A p q v) z),
        R.add_neg, R.zero_add, R.add_comm, R.left_distrib, zC]
    exact R.add_comm _ _
  have hinv := InShuffleIdeal2.smul (R.mul (R.invNat p hp0) (R.invNat q hq0)) hsub
  apply qLie2_eq_of_sub_inIdeal2
  refine InShuffleIdeal2.of_linEq ?_ hinv
  intro z
  rw [qJ, qJ, ← R.mul_assoc]
  have h1 : R.mul (R.mul (R.invNat p hp0) (R.invNat q hq0))
                  (R.mul (R.ofNat p) (R.ofNat q)) = R.one := by
    rw [R.mul_assoc, ← R.mul_assoc (R.invNat q hq0), R.mul_comm (R.invNat q hq0) (R.ofNat p),
        R.mul_assoc (R.ofNat p), R.mul_comm (R.invNat q hq0) (R.ofNat q),
        zG R q hq0, qc, R.mul_comm, zG R p hp0]
  rw [h1, R.one_mul]

/-! ### List-level tensor power mapListTensor and its naturality -/

private def qI {R : QAlg.{u}} {B : GradedBasis.{v}} {A : GradedBasis.{w}}
    (fRaw : B.Idx → Lin R A.Idx) : List B.Idx → Lin R (List A.Idx)
  | [] => Lin.single []
  | x :: xs =>
    Lin.lift (fun a => Lin.lift (fun w => Lin.single (a :: w)) (qI fRaw xs)) (fRaw x)

private lemma mapListTensor_congr {R : QAlg.{u}} {B : GradedBasis.{v}} {A : GradedBasis.{w}}
    {fRaw gRaw : B.Idx → Lin R A.Idx} (hfg : ∀ x, LinEq (fRaw x) (gRaw x)) :
    ∀ u : List B.Idx, LinEq (qI fRaw u) (qI gRaw u)
  | [] => qP _
  | x :: xs => by
    simp only [qI]
    refine qA (qE _ (hfg x)) ?_
    apply qH
    intro a
    exact qE _ (mapListTensor_congr hfg xs)

private lemma zY {R : QAlg.{u}} {B : GradedBasis.{v}} {A : GradedBasis.{w}}
    (fRaw : B.Idx → Lin R A.Idx) :
    ∀ u v : List B.Idx,
      LinEq (qI fRaw (u ++ v))
            (Lin.lift (fun w₁ => Lin.lift (fun w₂ => Lin.single (w₁ ++ w₂))
              (qI fRaw v)) (qI fRaw u))
  | [], v => by
    simp only [List.nil_append, qI]
    refine qD (qA (qB _ _) ?_)
    exact zZ _
  | x :: us, v => by
    simp only [List.cons_append, qI]
    refine qD (qA (qC _ _ _) ?_)
    apply qH
    intro a
    refine qA (qC _ _ _) ?_
    refine qA ?_ (qE _ (qD (zY fRaw us v)))
    refine qA ?_ (qD (qC _ _ _))
    apply qH
    intro w₁
    refine qA (qB _ _) ?_
    refine qD (qA (qC _ _ _) ?_)
    apply qH
    intro w₂
    exact qB _ _

private lemma qe {R : QAlg.{u}} {B : GradedBasis.{v}} {A : GradedBasis.{w}}
    (fRaw : B.Idx → Lin R A.Idx) :
    ∀ (u : List B.Idx) (w : List A.Idx), w.length ≠ u.length →
      Lin.coeff (qI fRaw u) w = R.zero
  | [], w, hw => by
    simp only [qI, qM]
    have hne : ([] : List A.Idx) ≠ w := fun h => hw (by subst h; rfl)
    simp [hne]
  | x :: us, w, hw => by
    simp only [qI]
    apply qS
    intro a _
    apply qS
    intro w' hw'
    have hlen : w'.length = us.length :=
      Classical.byContradiction (fun h => hw' (qe fRaw us w' h))
    simp only [qM]
    have hne : a :: w' ≠ w := fun h => hw (by subst h; simp [hlen])
    simp [hne]

private lemma ze {R : QAlg.{u}} {B : GradedBasis.{v}} {A : GradedBasis.{w}}
    {fRaw : B.Idx → Lin R A.Idx}
    (hf : ∀ x a, Lin.coeff (fRaw x) a ≠ R.zero → A.deg a = B.deg x) :
    ∀ (u : List B.Idx) (w : List A.Idx), wordDeg A w ≠ wordDeg B u →
      Lin.coeff (qI fRaw u) w = R.zero
  | [], w, hw => by
    simp only [qI, qM]
    have hne : ([] : List A.Idx) ≠ w := fun h => hw (by subst h; rfl)
    simp [hne]
  | x :: us, w, hw => by
    simp only [qI]
    apply qS
    intro a ha
    have hda : A.deg a = B.deg x := hf x a ha
    apply qS
    intro w' hw'
    have hdw' : wordDeg A w' = wordDeg B us :=
      Classical.byContradiction (fun h => hw' (ze hf us w' h))
    simp only [qM]
    have hne : a :: w' ≠ w := fun h => hw (by subst h; simp [wordDeg, hda, hdw'])
    simp [hne]

private lemma zm {R : QAlg.{u}} {B : GradedBasis.{v}} {A : GradedBasis.{w}}
    {fRaw : B.Idx → Lin R A.Idx}
    (hf : ∀ x a, Lin.coeff (fRaw x) a ≠ R.zero → A.deg a = B.deg x) :
    ∀ u : List B.Idx,
      LinEq (Lin.lift (dynkinList R A) (qI fRaw u))
            (Lin.lift (qI fRaw) (dynkinList R B u)) := by
  have hmain : ∀ n (u : List B.Idx), u.length = n →
      LinEq (Lin.lift (dynkinList R A) (qI fRaw u))
            (Lin.lift (qI fRaw) (dynkinList R B u)) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      cases u with
      | nil =>
        simp only [qI]
        refine qA (qB _ _) ?_
        simp only [dynkinList]
        exact qD (qn (qI fRaw))
      | cons _ _ => simp at hu
    | succ k ih =>
      intro u hu
      rcases u with _ | ⟨x, tl⟩
      · simp at hu
      cases tl with
      | nil =>
        simp only [dynkinList]
        refine qA ?_ (qD (qB _ _))
        refine qA ?_ (zZ _)
        refine qK (fun w => w.length ≠ 1) (qI fRaw [x]) ?_ ?_
        · intro w hw; exact qe fRaw [x] w hw
        · intro w hw
          have h1 : w.length = 1 := Classical.byContradiction hw
          rcases w with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at h1
          simp only [dynkinList]; exact qP _
      | cons y rest =>
        let u0 := x :: y :: rest
        have hlen_u0 : u0.length = k + 1 := hu
        have hsplit : LinEq (Lin.lift (dynkinList R A) (qI fRaw u0))
            (Lin.sub (Lin.lift (zP R A) (qI fRaw u0))
                     (Lin.lift (dynLeft R A) (qI fRaw u0))) := by
          refine qA ?_ (zp (zP R A) (dynLeft R A) (qI fRaw u0))
          refine qK (fun w => w.length < 2) (qI fRaw u0) ?_ ?_
          · intro w hw
            exact qe fRaw u0 w (by simp [u0]; omega)
          · intro w hw
            rcases w with _ | ⟨a, _ | ⟨b, r⟩⟩
            · simp at hw
            · simp at hw
            · simp only [dynkinList, zP, dynLeft]; exact qP _
        refine qA hsplit ?_
        have hrhs : LinEq (Lin.lift (qI fRaw) (dynkinList R B u0))
            (Lin.sub
              (Lin.lift (qI fRaw) (zP R B u0))
              (Lin.lift (qI fRaw) (dynLeft R B u0))) := by
          simp only [u0, dynkinList, zP, dynLeft]
          exact zH _ _ _
        refine qA ?_ (qD hrhs)
        apply qy
        · have hne : u0 ≠ [] := by simp [u0]
          let c := u0.getLast hne
          have hu0_eq : u0 = u0.dropLast ++ [c] := (qs hne).symm
          have hdl_len : u0.dropLast.length = k := by
            simp only [List.length_dropLast, hlen_u0]; omega
          have hc_eq : c = (y :: rest).getLast (by simp) := by
            simp [c, u0]
          have hmap : LinEq (qI fRaw u0)
              (Lin.lift (fun w₁ => Lin.lift (fun w₂ => Lin.single (w₁ ++ w₂))
                (qI fRaw [c])) (qI fRaw u0.dropLast)) := by
            have h := zY fRaw u0.dropLast [c]
            rw [← hu0_eq] at h
            exact h
          refine qA (qE _ hmap) ?_
          refine qA (qC _ _ _) ?_
          have hstep1 : LinEq
              (Lin.lift (fun w₁ => Lin.lift (zP R A)
                (Lin.lift (fun w₂ => Lin.single (w₁ ++ w₂)) (qI fRaw [c])))
                (qI fRaw u0.dropLast))
              (Lin.lift (fun w₁ => Lin.lift (fun d => Lin.lift (fun w₂ => Lin.single (d ++ w₂))
                (qI fRaw [c])) (dynkinList R A w₁))
                (qI fRaw u0.dropLast)) := by
            refine qK (fun w₁ => w₁ = [])
              (qI fRaw u0.dropLast) ?_ ?_
            · intro w₁ hw₁; subst hw₁
              exact qe fRaw u0.dropLast [] (by simp [u0])
            · intro w₁ hw₁
              refine qA (qC _ _ _) ?_
              have h2 : LinEq
                  (Lin.lift (fun w₂ => Lin.lift (zP R A) (Lin.single (w₁ ++ w₂)))
                    (qI fRaw [c]))
                  (Lin.lift (fun w₂ => Lin.lift (fun d => Lin.single (d ++ w₂)) (dynkinList R A w₁))
                    (qI fRaw [c])) := by
                refine qK (fun w₂ => w₂.length ≠ 1)
                  (qI fRaw [c]) ?_ ?_
                · intro w₂ hw₂; exact qe fRaw [c] w₂ hw₂
                · intro w₂ hw₂
                  have h1 : w₂.length = 1 := Classical.byContradiction hw₂
                  rcases w₂ with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp at h1
                  refine qA (qB _ _) ?_
                  rw [dynRight_append w₁ hw₁ b]
                  exact qP _
              exact qA h2
                (linEq_lift_swap (fun d w₂ => Lin.single (d ++ w₂)) (dynkinList R A w₁) (qI fRaw [c]))
          refine qA hstep1 ?_
          refine qA (qD (qC _ _ _)) ?_
          refine qA (qE _ (ih u0.dropLast hdl_len)) ?_
          refine qA (qC _ _ _) ?_
          simp only [u0, zP]
          rw [← hc_eq]
          refine qD (qA (qC _ _ _) ?_)
          apply qH
          intro d
          refine qA (qB _ _) ?_
          exact zY fRaw d [c]
        · refine qA (qC _ _ _) ?_
          have hstep1 : LinEq
              (Lin.lift (fun a => Lin.lift (dynLeft R A)
                (Lin.lift (fun w => Lin.single (a :: w)) (qI fRaw (y :: rest)))) (fRaw x))
              (Lin.smul (R.ofInt (koszulSign (B.deg x) (wordDeg B (y :: rest))))
                (Lin.lift (fun d => Lin.lift (fun a => Lin.single (d ++ [a])) (fRaw x))
                  (Lin.lift (dynkinList R A) (qI fRaw (y :: rest))))) := by
            have hswap : LinEq
                (Lin.lift (fun a => Lin.lift (dynLeft R A)
                  (Lin.lift (fun w => Lin.single (a :: w)) (qI fRaw (y :: rest)))) (fRaw x))
                (Lin.lift (fun a => Lin.smul (R.ofInt (koszulSign (B.deg x) (wordDeg B (y :: rest))))
                  (Lin.lift (fun d => Lin.single (d ++ [a]))
                    (Lin.lift (dynkinList R A) (qI fRaw (y :: rest))))) (fRaw x)) := by
              refine qK (fun a => A.deg a ≠ B.deg x) (fRaw x) ?_ ?_
              · intro a ha
                exact Classical.byContradiction (fun hne => ha (hf x a hne))
              · intro a ha
                have hda : A.deg a = B.deg x := Classical.byContradiction ha
                refine qA (qC _ _ _) ?_
                refine qA ?_ (qG _ (qD (qC _ _ _)))
                refine qA ?_ (qj _ _ _)
                refine qK
                  (fun w => w = [] ∨ wordDeg A w ≠ wordDeg B (y :: rest))
                  (qI fRaw (y :: rest)) ?_ ?_
                · intro w hw
                  rcases hw with rfl | hdeg
                  · exact qe fRaw (y :: rest) [] (by simp)
                  · exact ze hf (y :: rest) w hdeg
                · intro w hw
                  have hw_ne : w ≠ [] := fun h => hw (Or.inl h)
                  have hw_deg : wordDeg A w = wordDeg B (y :: rest) :=
                    Classical.byContradiction (fun h => hw (Or.inr h))
                  refine qA (qB _ _) ?_
                  rw [dynLeft_cons a w hw_ne, hda, hw_deg]
                  exact qP _
            refine qA hswap ?_
            refine qA (qj _ _ _) ?_
            apply qG
            exact linEq_lift_swap (fun d a => Lin.single (d ++ [a]))
              (Lin.lift (dynkinList R A) (qI fRaw (y :: rest))) (fRaw x)
          refine qA hstep1 ?_
          have htl_len : (y :: rest).length = k := by simp [List.length_cons] at hu; omega
          refine qA (qG _ (qE _ (ih (y :: rest) htl_len))) ?_
          refine qA (qG _ (qC _ _ _)) ?_
          simp only [u0, dynLeft]
          refine qD (qA (qN _ _ _) ?_)
          apply qG
          refine qA (qC _ _ _) ?_
          apply qH
          intro d
          refine qA (qB _ _) ?_
          refine qA (zY fRaw d [x]) ?_
          apply qH
          intro w₁
          simp only [qI]
          refine qA (qC _ _ _) ?_
          apply qH
          intro a
          refine qA (qC _ _ _) ?_
          refine qA (qB _ _) ?_
          exact qB _ _
  intro u
  exact hmain u.length u rfl

private lemma dynkinList_deg_zero {R : QAlg.{u}} {A : GradedBasis.{v}} :
    ∀ (u w : List A.Idx), wordDeg A w ≠ wordDeg A u →
      Lin.coeff (dynkinList R A u) w = R.zero := by
  have hmain : ∀ n (u w : List A.Idx), u.length = n → wordDeg A w ≠ wordDeg A u →
      Lin.coeff (dynkinList R A u) w = R.zero := by
    intro n
    induction n with
    | zero =>
      intro u w hu _
      cases u with
      | nil => simp [dynkinList, qb]
      | cons _ _ => simp at hu
    | succ k ih =>
      intro u w hu hw
      rcases u with _ | ⟨a, tl⟩
      · simp at hu
      cases tl with
      | nil =>
        simp only [dynkinList, qM]
        have hne : [a] ≠ w := fun h => hw (by subst h; rfl)
        simp [hne]
      | cons b rest =>
        simp only [dynkinList, qi, qJ]
        have h1 : Lin.coeff (Lin.lift (fun v => Lin.single (v ++ [(b :: rest).getLast (by simp)]))
            (dynkinList R A (a :: b :: rest).dropLast)) w = R.zero := by
          apply qS
          intro v hv
          have hdl_len : (a :: b :: rest).dropLast.length = k := by
            simp only [List.length_dropLast, hu]; omega
          have hdv : wordDeg A v = wordDeg A (a :: b :: rest).dropLast :=
            Classical.byContradiction (fun h => hv (ih _ v hdl_len h))
          simp only [qM]
          have hne : v ++ [(b :: rest).getLast (by simp)] ≠ w := fun h => hw (by
            subst h
            have hlast : (a :: b :: rest).getLast (by simp) = (b :: rest).getLast (by simp) := rfl
            have heq : (a :: b :: rest) = (a :: b :: rest).dropLast ++ [(b :: rest).getLast (by simp)] := by
              rw [← hlast]; exact (qs (by simp)).symm
            rw [zV, hdv, ← zV, ← heq])
          simp [hne]
        have h2 : Lin.coeff (Lin.lift (fun v => Lin.single (v ++ [a]))
            (dynkinList R A (b :: rest))) w = R.zero := by
          apply qS
          intro v hv
          have htl_len : (b :: rest).length = k := by simp [List.length_cons] at hu; omega
          have hdv : wordDeg A v = wordDeg A (b :: rest) :=
            Classical.byContradiction (fun h => hv (ih _ v htl_len h))
          simp only [qM]
          have hne : v ++ [a] ≠ w := fun h => hw (by
            subst h; rw [zV, hdv]; simp [wordDeg, Int.add_comm])
          simp [hne]
        rw [h1, h2, qF, zS, R.zero_add]
  intro u w hw
  exact hmain u.length u w rfl hw

/-! ## Section 4B1: Iterated Cobracket Combinatorics (Graded Lemma 2 & Dynkin Eigenvalue) -/

private lemma qg {R : QAlg.{u}} (C : GradedLieCoalg.{u, v} R) :
    ∀ (k : Nat) (x : C.basis.Idx) (w : List C.basis.Idx), w.length ≠ k + 1 →
      Lin.coeff (iterDeltaRaw R C.basis C.cobracket k x) w = R.zero
  | 0, x, w, hw => by
    simp only [iterDeltaRaw, qM]
    have hne : [x] ≠ w := fun h => hw (by subst h; rfl)
    simp [hne]
  | k + 1, x, w, hw => by
    simp only [iterDeltaRaw]
    apply qS
    intro pr _
    apply qS
    intro u hu
    have hlen : u.length = k + 1 :=
      Classical.byContradiction (fun h => hu (qg C k pr.1 u h))
    simp only [qM]
    have hne : u ++ [pr.2] ≠ w := fun h => hw (by subst h; simp [hlen])
    simp [hne]

private lemma iDelta_deg_zero {R : QAlg.{u}} (C : GradedLieCoalg.{u, v} R) :
    ∀ (k : Nat) (x : C.basis.Idx) (w : List C.basis.Idx),
      wordDeg C.basis w ≠ C.basis.deg x →
      Lin.coeff (iterDeltaRaw R C.basis C.cobracket k x) w = R.zero
  | 0, x, w, hw => by
    simp only [iterDeltaRaw, qM]
    have hne : [x] ≠ w := fun h => hw (by subst h; simp [wordDeg])
    simp [hne]
  | k + 1, x, w, hw => by
    simp only [iterDeltaRaw]
    apply qS
    intro pr hpr
    have hdeg_pr : C.basis.deg pr.1 + C.basis.deg pr.2 = C.basis.deg x :=
      C.deg_preserving x pr.1 pr.2 hpr
    apply qS
    intro u hu
    have hdeg_u : wordDeg C.basis u = C.basis.deg pr.1 :=
      Classical.byContradiction (fun h => hu (iDelta_deg_zero C k pr.1 u h))
    simp only [qM]
    have hne : u ++ [pr.2] ≠ w := fun h => hw (by
      subst h; rw [zV, hdeg_u]; simp [wordDeg, hdeg_pr])
    simp [hne]

private lemma iDelta_split {R : QAlg.{u}} (C : GradedLieCoalg.{u, v} R) (p : Nat) :
    ∀ (q : Nat) (x : C.basis.Idx),
      LinEq (iterDeltaRaw R C.basis C.cobracket (p + q) x)
        (Lin.lift (fun w => match w with
          | [] => Lin.zero
          | y :: ys => Lin.lift (fun u => Lin.single (u ++ ys))
              (iterDeltaRaw R C.basis C.cobracket p y))
          (iterDeltaRaw R C.basis C.cobracket q x))
  | 0, x => by
    simp only [Nat.add_zero, iterDeltaRaw]
    refine qD (qA (qB _ _) ?_)
    refine qA ?_ (zZ _)
    apply qH
    intro u
    simp only [List.append_nil]
    exact qP _
  | q + 1, x => by
    have hadd : p + (q + 1) = (p + q) + 1 := by omega
    rw [hadd]
    simp only [iterDeltaRaw]
    refine qD (qA (qC _ _ _) ?_)
    apply qH
    intro pr
    refine qA (qC _ _ _) ?_
    refine qA ?_ (qE _ (qD (iDelta_split C p q pr.1)))
    refine qA ?_ (qD (qC _ _ _))
    refine qK (fun w => w = [])
      (iterDeltaRaw R C.basis C.cobracket q pr.1) ?_ ?_
    · intro w hw; subst hw
      exact qg C q pr.1 [] (by simp)
    · intro w hw
      rcases w with _ | ⟨y, ys⟩
      · exact absurd rfl hw
      · refine qA (qB _ _) ?_
        simp only [List.cons_append]
        refine qD (qA (qC _ _ _) ?_)
        apply qH
        intro u
        refine qA (qB _ _) ?_
        simp only [List.append_assoc]
        exact qP _

/-- Graded co-Jacobi rewritten as (delta (x) id) o delta - tau_23((delta (x) id) o delta) = (id (x) delta) o delta. -/
private lemma cojacobi_id_tensor_delta {R : QAlg.{u}} (C : GradedLieCoalg.{u, v} R)
    (x : C.basis.Idx) :
    LinEq
      (Lin.sub
        (Lin.lift (fun p => Lin.lift (fun r => Lin.single (r.1, (r.2, p.2)))
          (C.cobracket p.1)) (C.cobracket x))
        (Lin.lift (fun p => Lin.lift (fun r =>
          Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (C.basis.deg p.2)))
            (Lin.single (r.1, (p.2, r.2))))
          (C.cobracket p.1)) (C.cobracket x)))
      (Lin.lift (fun p => Lin.lift (fun s => Lin.single (p.1, (s.1, s.2)))
        (C.cobracket p.2)) (C.cobracket x)) := by
  let d2 := Lin.lift (fun p => Lin.lift (fun q => Lin.single (q.1, (q.2, p.2)))
    (C.cobracket p.1)) (C.cobracket x)
  let cyc := Lin.lift (fun t : C.basis.Idx × C.basis.Idx × C.basis.Idx =>
    Lin.smul (R.ofInt (koszulSign (C.basis.deg t.1) (C.basis.deg t.2.1 + C.basis.deg t.2.2)))
      (Lin.single (t.2.1, (t.2.2, t.1))))
  have hjac : LinEq (Lin.add d2 (Lin.add (cyc d2) (cyc (cyc d2)))) Lin.zero := C.cojacobi x
  -- Step 1: cyc d2 = - twist23 d2 (using C.antisym on C.cobracket p.1)
  have hcyc1 : LinEq (cyc d2)
      (Lin.neg (Lin.lift (fun p => Lin.lift (fun r =>
        Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (C.basis.deg p.2)))
          (Lin.single (r.1, (p.2, r.2))))
        (C.cobracket p.1)) (C.cobracket x))) := by
    have h1 : LinEq (cyc d2)
        (Lin.lift (fun p => Lin.lift (fun q =>
          Lin.smul (R.ofInt (koszulSign (C.basis.deg q.1) (C.basis.deg q.2 + C.basis.deg p.2)))
            (Lin.single (q.2, (p.2, q.1))))
          (C.cobracket p.1)) (C.cobracket x)) := by
      refine qA (qC _ _ _) ?_
      apply qH; intro p
      refine qA (qC _ _ _) ?_
      apply qH; intro q
      exact qB _ _
    refine qA h1 ?_
    have hlift_neg_fn : ∀ {X : Type v} {Y : Type v} [DecidableEq Y]
        (f : X → Lin R Y) (u : Lin R X),
        LinEq (Lin.neg (Lin.lift f u)) (Lin.lift (fun a => Lin.neg (f a)) u) := by
      intro X Y _ f u
      have hneg_smul : ∀ (v : Lin R Y), LinEq (Lin.neg v) (Lin.smul (R.neg R.one) v) := by
        intro v y; rw [zU, qJ, zu, R.one_mul]
      refine qA (hneg_smul _) ?_
      refine qA (qD (qj (R.neg R.one) f u)) ?_
      exact qH (fun a => qD (hneg_smul (f a))) u
    have hneg_in : LinEq
        (Lin.neg (Lin.lift (fun p => Lin.lift (fun r =>
          Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (C.basis.deg p.2)))
            (Lin.single (r.1, (p.2, r.2))))
          (C.cobracket p.1)) (C.cobracket x)))
        (Lin.lift (fun p => Lin.lift (fun r =>
          Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (C.basis.deg p.2)))
            (Lin.single (r.1, (p.2, r.2))))
          (Lin.neg (C.cobracket p.1))) (C.cobracket x)) := by
      refine qA (hlift_neg_fn _ _) ?_
      apply qH; intro p
      exact qD (linEq_lift_neg _ _)
    refine qA ?_ (qD hneg_in)
    apply qH; intro p
    refine qA ?_ (qE _ (C.antisym p.1))
    refine qD (qA (qC _ _ _) ?_)
    apply qH; intro q
    refine qA (qN _ _ _) ?_
    refine qA (qG _ (qB _ _)) ?_
    refine qA (qp _ _ _) ?_
    have hsign : R.mul (R.ofInt (koszulSign (C.basis.deg q.1) (C.basis.deg q.2)))
        (R.ofInt (koszulSign (C.basis.deg q.1) (C.basis.deg p.2))) =
        R.ofInt (koszulSign (C.basis.deg q.1) (C.basis.deg q.2 + C.basis.deg p.2)) := by
      rw [ql R _ _ (qL _ _) (qL _ _),
          qU]
    rw [hsign]
    exact qP _
  -- Step 2: cyc (cyc d2) = - (id (x) delta)(delta x) (using C.antisym on C.cobracket x)
  have hcyc2 : LinEq (cyc (cyc d2))
      (Lin.neg (Lin.lift (fun p => Lin.lift (fun s => Lin.single (p.1, (s.1, s.2)))
        (C.cobracket p.2)) (C.cobracket x))) := by
    have h2 : LinEq (cyc (cyc d2))
        (Lin.lift (fun p => Lin.lift (fun q =>
          Lin.smul (R.ofInt (koszulSign (C.basis.deg q.1 + C.basis.deg q.2) (C.basis.deg p.2)))
            (Lin.single (p.2, (q.1, q.2))))
          (C.cobracket p.1)) (C.cobracket x)) := by
      refine qA (qC _ _ _) ?_
      refine qA (qC _ _ _) ?_
      apply qH; intro p
      refine qA (qC _ _ _) ?_
      apply qH; intro q
      refine qA (qB _ _) ?_
      refine qA (qN _ _ _) ?_
      refine qA (qG _ (qB _ _)) ?_
      refine qA (qp _ _ _) ?_
      have hsign : R.mul (R.ofInt (koszulSign (C.basis.deg q.1) (C.basis.deg q.2 + C.basis.deg p.2)))
          (R.ofInt (koszulSign (C.basis.deg q.2) (C.basis.deg p.2 + C.basis.deg q.1))) =
          R.ofInt (koszulSign (C.basis.deg q.1 + C.basis.deg q.2) (C.basis.deg p.2)) := by
        rw [ql R _ _ (qL _ _) (qL _ _)]
        congr 1
        rw [qU, qU, koszulSign_add_left,
            qk (C.basis.deg q.2) (C.basis.deg q.1)]
        have hsq := zM (C.basis.deg q.1) (C.basis.deg q.2)
        -- (s12 * s13) * (s23 * s12) = (s12 * s12) * (s13 * s23) = s13 * s23
        rw [Int.mul_assoc, ← Int.mul_assoc (koszulSign (C.basis.deg q.1) (C.basis.deg p.2)),
            Int.mul_comm (koszulSign (C.basis.deg q.1) (C.basis.deg p.2)) (koszulSign (C.basis.deg q.2) (C.basis.deg p.2)),
            Int.mul_assoc, ← Int.mul_assoc (koszulSign (C.basis.deg q.1) (C.basis.deg q.2)),
            Int.mul_comm (koszulSign (C.basis.deg q.1) (C.basis.deg q.2)) (koszulSign (C.basis.deg q.2) (C.basis.deg p.2)),
            Int.mul_assoc, ← Int.mul_assoc (koszulSign (C.basis.deg q.1) (C.basis.deg q.2)),
            Int.mul_comm (koszulSign (C.basis.deg q.1) (C.basis.deg q.2)) (koszulSign (C.basis.deg q.1) (C.basis.deg p.2)),
            Int.mul_assoc, hsq, Int.mul_one, Int.mul_comm]
      rw [hsign]
      exact qP _
    refine qA h2 ?_
    refine qD (qA (qD (linEq_lift_neg _ _)) ?_)
    refine qA (qE _ (qD (C.antisym x))) ?_
    refine qA (qC _ _ _) ?_
    apply qH; intro p
    refine qA (qN _ _ _) ?_
    refine qA (qG _ (qB _ _)) ?_
    refine qA (qD (qj _ _ _)) ?_
    refine qK
      (fun q => C.basis.deg q.1 + C.basis.deg q.2 ≠ C.basis.deg p.1) (C.cobracket p.1) ?_ ?_
    · intro q hq
      exact Classical.byContradiction (fun hne => hq (C.deg_preserving p.1 q.1 q.2 hne))
    · intro q hq
      have hd : C.basis.deg q.1 + C.basis.deg q.2 = C.basis.deg p.1 := Classical.byContradiction hq
      rw [hd]; exact qP _
  -- Combine: d2 + cyc d2 + cyc(cyc d2) = 0 => d2 - twist23 d2 = (id (x) delta)(delta x)
  intro z
  have hz := hjac z
  rw [qQ, qQ, hcyc1 z, hcyc2 z, zU, zU, qb] at hz
  rw [qi]
  -- hz : a + ((-b) + (-c)) = 0 => a + (-b) = c
  have hadd := congrArg (fun t => R.add t
    (Lin.coeff (Lin.lift (fun p => Lin.lift (fun s => Lin.single (p.1, (s.1, s.2)))
      (C.cobracket p.2)) (C.cobracket x)) z)) hz
  rw [R.zero_add, ← R.add_assoc, R.add_assoc (R.add _ _), zl, qh] at hadd
  exact hadd

/-- Graded Lemma 2: (id (x) D_{q+1})(delta_C^{[q+1]}(x)) = (id (x) delta_C^{[q]})(delta_C(x)). -/
private lemma zq {R : QAlg.{u}} (C : GradedLieCoalg.{u, v} R) :
    ∀ (q : Nat) (x : C.basis.Idx),
      LinEq
        (Lin.lift (fun w => match w with
          | [] => Lin.zero
          | a :: rest => Lin.lift (fun v => Lin.single (a :: v)) (dynkinList R C.basis rest))
          (iterDeltaRaw R C.basis C.cobracket (q + 1) x))
        (Lin.lift (fun pr => Lin.lift (fun v => Lin.single (pr.1 :: v))
          (iterDeltaRaw R C.basis C.cobracket q pr.2)) (C.cobracket x))
  | 0, x => by
    simp only [iterDeltaRaw]
    refine qA (qC _ _ _) ?_
    apply qH; intro pr
    refine qA (qC _ _ _) ?_
    refine qA (qB _ _) ?_
    refine qA (qB _ _) ?_
    simp only [List.singleton_append, dynkinList]
    refine qA (qB _ _) ?_
    exact qD (qB _ _)
  | q + 1, x => by
    -- Split (a :: rest) ↦ a :: dynkinList rest into dynRight - dynLeft on rest (length q + 2 >= 2)
    let fRight : List C.basis.Idx → Lin R (List C.basis.Idx) := fun w =>
      match w with
      | [] => Lin.zero
      | a :: rest => Lin.lift (fun v => Lin.single (a :: v)) (zP R C.basis rest)
    let fLeft : List C.basis.Idx → Lin R (List C.basis.Idx) := fun w =>
      match w with
      | [] => Lin.zero
      | a :: rest => Lin.lift (fun v => Lin.single (a :: v)) (dynLeft R C.basis rest)
    have hsplit : LinEq
        (Lin.lift (fun w => match w with
          | [] => Lin.zero
          | a :: rest => Lin.lift (fun v => Lin.single (a :: v)) (dynkinList R C.basis rest))
          (iterDeltaRaw R C.basis C.cobracket (q + 2) x))
        (Lin.sub
          (Lin.lift fRight (iterDeltaRaw R C.basis C.cobracket (q + 2) x))
          (Lin.lift fLeft (iterDeltaRaw R C.basis C.cobracket (q + 2) x))) := by
      refine qA ?_ (zp fRight fLeft _)
      refine qK (fun w => w.length < 3)
        (iterDeltaRaw R C.basis C.cobracket (q + 2) x) ?_ ?_
      · intro w hw
        exact qg C (q + 2) x w (by omega)
      · intro w hw
        rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
        · simp at hw
        · simp at hw
        · simp at hw
        · simp only [fRight, fLeft, dynkinList, zP, dynLeft]
          exact zH _ _ _
    refine qA hsplit ?_
    let F3 : C.basis.Idx × C.basis.Idx × C.basis.Idx → Lin R (List C.basis.Idx) :=
      fun t => Lin.lift (fun v => Lin.single (t.1 :: (v ++ [t.2.2])))
        (iterDeltaRaw R C.basis C.cobracket q t.2.1)
    -- Part 1: fRight on iterDeltaRaw (q + 2) x = Lin.lift F3 d2
    have hpart1 : LinEq
        (Lin.lift fRight (iterDeltaRaw R C.basis C.cobracket (q + 2) x))
        (Lin.lift F3
          (Lin.lift (fun p => Lin.lift (fun r => Lin.single (r.1, (r.2, p.2)))
            (C.cobracket p.1)) (C.cobracket x))) := by
      simp only [iterDeltaRaw]
      refine qA (qC _ _ _) ?_
      refine qD (qA (qC _ _ _) ?_)
      apply qH; intro p
      refine qD (qA (qC _ _ _) ?_)
      -- LHS: Lin.lift (fun w => fRight (w ++ [p.2])) (iDelta (q + 1) p.1)
      have h1 : LinEq
          (Lin.lift (fun w => Lin.lift fRight (Lin.single (w ++ [p.2])))
            (iterDeltaRaw R C.basis C.cobracket (q + 1) p.1))
          (Lin.lift (fun u => Lin.single (u ++ [p.2]))
            (Lin.lift (fun w => match w with
              | [] => Lin.zero
              | a :: rest => Lin.lift (fun v => Lin.single (a :: v)) (dynkinList R C.basis rest))
              (iterDeltaRaw R C.basis C.cobracket (q + 1) p.1))) := by
        refine qA ?_ (qD (qC _ _ _))
        refine qK (fun w => w.length < 2)
          (iterDeltaRaw R C.basis C.cobracket (q + 1) p.1) ?_ ?_
        · intro w hw; exact qg C (q + 1) p.1 w (by omega)
        · intro w hw
          rcases w with _ | ⟨a, _ | ⟨b, r⟩⟩
          · simp at hw
          · simp at hw
          · refine qA (qB _ _) ?_
            simp only [List.cons_append, fRight]
            have hda := dynRight_append (R := R) (A := C.basis) (b :: r) (by simp) p.2
            simp only [List.cons_append] at hda
            rw [hda]
            refine qA (qC _ _ _) ?_
            refine qD (qA (qC _ _ _) ?_)
            apply qH; intro v
            refine qA (qB _ _) ?_
            exact qD (qB _ _)
      refine qA h1 ?_
      refine qA (qE _ (zq C q p.1)) ?_
      refine qA (qC _ _ _) ?_
      refine qD (qA (qC _ _ _) ?_)
      apply qH; intro r
      refine qA (qB _ _) ?_
      refine qD (qA (qC _ _ _) ?_)
      apply qH; intro v
      exact qB _ _
    -- Part 2: fLeft on iterDeltaRaw (q + 2) x = Lin.lift F3 (twist23 d2)
    have hpart2 : LinEq
        (Lin.lift fLeft (iterDeltaRaw R C.basis C.cobracket (q + 2) x))
        (Lin.lift F3
          (Lin.lift (fun p => Lin.lift (fun r =>
            Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (C.basis.deg p.2)))
              (Lin.single (r.1, (p.2, r.2))))
            (C.cobracket p.1)) (C.cobracket x))) := by
      have hsp := iDelta_split C 1 (q + 1) x
      have h1q : 1 + (q + 1) = q + 2 := by omega
      rw [h1q] at hsp
      refine qA (qE _ hsp) ?_
      refine qA (qC _ _ _) ?_
      have h1 : LinEq
          (Lin.lift (fun w => Lin.lift fLeft (match w with
            | [] => Lin.zero
            | y :: ys => Lin.lift (fun u => Lin.single (u ++ ys))
                (iterDeltaRaw R C.basis C.cobracket 1 y)))
            (iterDeltaRaw R C.basis C.cobracket (q + 1) x))
          (Lin.lift (fun w => match w with
            | [] => Lin.zero
            | y :: ys => Lin.lift (fun r =>
                Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (wordDeg C.basis ys)))
                  (Lin.single (r.1 :: (ys ++ [r.2]))))
              (C.cobracket y))
            (Lin.lift (fun w => match w with
              | [] => Lin.zero
              | a :: rest => Lin.lift (fun v => Lin.single (a :: v)) (dynkinList R C.basis rest))
              (iterDeltaRaw R C.basis C.cobracket (q + 1) x))) := by
        refine qA ?_ (qD (qC _ _ _))
        refine qK (fun w => w.length < 2)
          (iterDeltaRaw R C.basis C.cobracket (q + 1) x) ?_ ?_
        · intro w hw; exact qg C (q + 1) x w (by omega)
        · intro w hw
          rcases w with _ | ⟨y, _ | ⟨z, ys⟩⟩
          · simp at hw
          · simp at hw
          · simp only [iterDeltaRaw]
            refine qA (qC _ _ _) ?_
            refine qA (qC _ _ _) ?_
            refine qD (qA (qC _ _ _) ?_)
            -- Swap lift over C.cobracket y and lift over dynkinList (z :: ys)
            have hleft_step : LinEq
                (Lin.lift (fun r => Lin.lift (fun w' => Lin.lift fLeft (Lin.single (w' ++ z :: ys)))
                  (Lin.lift (fun u => Lin.single (u ++ [r.2])) (Lin.single [r.1]))) (C.cobracket y))
                (Lin.lift (fun r => Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (wordDeg C.basis (z :: ys))))
                  (Lin.lift (fun v => Lin.single (r.1 :: (v ++ [r.2]))) (dynkinList R C.basis (z :: ys))))
                  (C.cobracket y)) := by
              apply qH; intro r
              refine qA (qC _ _ _) ?_
              refine qA (qB _ _) ?_
              refine qA (qB _ _) ?_
              refine qA (qB _ _) ?_
              simp only [List.cons_append, List.nil_append, fLeft]
              rw [dynLeft_cons r.2 (z :: ys) (by simp)]
              refine qA (qN _ _ _) ?_
              apply qG
              refine qA (qC _ _ _) ?_
              apply qH; intro v
              exact qB _ _
            have hright_step : LinEq
                (Lin.lift (fun v => Lin.lift (fun w => match w with
                  | [] => Lin.zero
                  | y :: ys => Lin.lift (fun r =>
                      Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (wordDeg C.basis ys)))
                        (Lin.single (r.1 :: (ys ++ [r.2]))))
                    (C.cobracket y)) (Lin.single (y :: v)))
                  (dynkinList R C.basis (z :: ys)))
                (Lin.lift (fun r => Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (wordDeg C.basis (z :: ys))))
                  (Lin.lift (fun v => Lin.single (r.1 :: (v ++ [r.2]))) (dynkinList R C.basis (z :: ys))))
                  (C.cobracket y)) := by
              have hdeg_step : LinEq
                  (Lin.lift (fun v => Lin.lift (fun w => match w with
                    | [] => Lin.zero
                    | y :: ys => Lin.lift (fun r =>
                        Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (wordDeg C.basis ys)))
                          (Lin.single (r.1 :: (ys ++ [r.2]))))
                      (C.cobracket y)) (Lin.single (y :: v)))
                    (dynkinList R C.basis (z :: ys)))
                  (Lin.lift (fun v => Lin.lift (fun r =>
                      Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (wordDeg C.basis (z :: ys))))
                        (Lin.single (r.1 :: (v ++ [r.2]))))
                    (C.cobracket y))
                    (dynkinList R C.basis (z :: ys))) := by
                refine qK
                  (fun v => wordDeg C.basis v ≠ wordDeg C.basis (z :: ys))
                  (dynkinList R C.basis (z :: ys))
                  (fun v hv => dynkinList_deg_zero (z :: ys) v hv) ?_
                intro v hv
                have hdv : wordDeg C.basis v = wordDeg C.basis (z :: ys) :=
                  Classical.byContradiction hv
                refine qA (qB _ _) ?_
                dsimp only
                rw [hdv]; exact qP _
              have hsw := linEq_lift_swap
                (fun (r : C.basis.Idx × C.basis.Idx) (v : List C.basis.Idx) =>
                  Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (wordDeg C.basis (z :: ys))))
                    (Lin.single (r.1 :: (v ++ [r.2]))))
                (C.cobracket y) (dynkinList R C.basis (z :: ys))
              have hsm := qH
                (fun (r : C.basis.Idx × C.basis.Idx) =>
                  qj
                    (R.ofInt (koszulSign (C.basis.deg r.2) (wordDeg C.basis (z :: ys))))
                    (fun v => Lin.single (r.1 :: (v ++ [r.2])))
                    (dynkinList R C.basis (z :: ys)))
                (C.cobracket y)
              exact qA hdeg_step (qA hsw hsm)
            exact qA hright_step (qD hleft_step)
      refine qA h1 ?_
      refine qA (qE _ (zq C q x)) ?_
      refine qA (qC _ _ _) ?_
      refine qD (qA (qC _ _ _) ?_)
      apply qH; intro p
      refine qD (qA (qC _ _ _) ?_)
      have h2 : LinEq
          (Lin.lift (fun v => Lin.lift (fun w => match w with
            | [] => Lin.zero
            | y :: ys => Lin.lift (fun r =>
                Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (wordDeg C.basis ys)))
                  (Lin.single (r.1 :: (ys ++ [r.2]))))
              (C.cobracket y)) (Lin.single (p.1 :: v)))
            (iterDeltaRaw R C.basis C.cobracket q p.2))
          (Lin.lift (fun r => Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (C.basis.deg p.2)))
            (Lin.lift (fun v => Lin.single (r.1 :: (v ++ [r.2])))
              (iterDeltaRaw R C.basis C.cobracket q p.2))) (C.cobracket p.1)) := by
        have h2a : LinEq
            (Lin.lift (fun v => Lin.lift (fun w => match w with
              | [] => Lin.zero
              | y :: ys => Lin.lift (fun r =>
                  Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (wordDeg C.basis ys)))
                    (Lin.single (r.1 :: (ys ++ [r.2]))))
                (C.cobracket y)) (Lin.single (p.1 :: v)))
              (iterDeltaRaw R C.basis C.cobracket q p.2))
            (Lin.lift (fun v => Lin.lift (fun r =>
                Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (C.basis.deg p.2)))
                  (Lin.single (r.1 :: (v ++ [r.2]))))
              (C.cobracket p.1))
              (iterDeltaRaw R C.basis C.cobracket q p.2)) := by
          refine qK
            (fun v => wordDeg C.basis v ≠ C.basis.deg p.2)
            (iterDeltaRaw R C.basis C.cobracket q p.2)
            (fun v hv => iDelta_deg_zero C q p.2 v hv) ?_
          intro v hv
          have hdv : wordDeg C.basis v = C.basis.deg p.2 := Classical.byContradiction hv
          refine qA (qB _ _) ?_
          dsimp only
          rw [hdv]; exact qP _
        have hsw := linEq_lift_swap
          (fun (r : C.basis.Idx × C.basis.Idx) (v : List C.basis.Idx) =>
            Lin.smul (R.ofInt (koszulSign (C.basis.deg r.2) (C.basis.deg p.2)))
              (Lin.single (r.1 :: (v ++ [r.2]))))
          (C.cobracket p.1) (iterDeltaRaw R C.basis C.cobracket q p.2)
        have hsm := qH
          (fun (r : C.basis.Idx × C.basis.Idx) =>
            qj (R.ofInt (koszulSign (C.basis.deg r.2) (C.basis.deg p.2)))
              (fun v => Lin.single (r.1 :: (v ++ [r.2])))
              (iterDeltaRaw R C.basis C.cobracket q p.2))
          (C.cobracket p.1)
        exact qA h2a (qA hsw hsm)
      refine qA h2 ?_
      refine qD (qA (qC _ _ _) ?_)
      apply qH; intro r
      refine qA (qN _ _ _) ?_
      exact qG _ (qB _ _)
    -- Combine Part 1 - Part 2 via cojacobi_id_tensor_delta!
    refine qA (qy hpart1 hpart2) ?_
    refine qA (qD (zH _ _ _)) ?_
    refine qA (qE F3 (cojacobi_id_tensor_delta C x)) ?_
    refine qA (qC _ _ _) ?_
    apply qH; intro p
    refine qA (qC _ _ _) ?_
    simp only [iterDeltaRaw]
    refine qD (qA (qC _ _ _) ?_)
    apply qH; intro s
    refine qA (qC _ _ _) ?_
    refine qD (qA (qB _ _) ?_)
    apply qH; intro v
    exact qD (qB _ _)

/-- Corollary: D_{p+1}(delta_C^{[p]}(x)) = (p + 1) * delta_C^{[p]}(x). -/
private lemma dynkin_iDelta {R : QAlg.{u}} (C : GradedLieCoalg.{u, v} R) :
    ∀ (p : Nat) (x : C.basis.Idx),
      LinEq (Lin.lift (dynkinList R C.basis) (iterDeltaRaw R C.basis C.cobracket p x))
            (Lin.smul (R.ofNat (p + 1)) (iterDeltaRaw R C.basis C.cobracket p x))
  | 0, x => by
    simp only [iterDeltaRaw]
    refine qA (qB _ _) ?_
    simp only [dynkinList]
    have h1 : R.ofNat 1 = R.one := by simp [QAlg.ofNat, R.zero_add]
    rw [h1]
    exact qD (zQ _)
  | p + 1, x => by
    have hsplit : LinEq
        (Lin.lift (dynkinList R C.basis) (iterDeltaRaw R C.basis C.cobracket (p + 1) x))
        (Lin.sub
          (Lin.lift (zP R C.basis) (iterDeltaRaw R C.basis C.cobracket (p + 1) x))
          (Lin.lift (dynLeft R C.basis) (iterDeltaRaw R C.basis C.cobracket (p + 1) x))) := by
      refine qA ?_ (zp (zP R C.basis) (dynLeft R C.basis) _)
      refine qK (fun w => w.length < 2)
        (iterDeltaRaw R C.basis C.cobracket (p + 1) x) ?_ ?_
      · intro w hw; exact qg C (p + 1) x w (by omega)
      · intro w hw
        rcases w with _ | ⟨a, _ | ⟨b, r⟩⟩
        · simp at hw
        · simp at hw
        · simp only [dynkinList, zP, dynLeft]; exact qP _
    refine qA hsplit ?_
    -- dynRight part = (p + 1) * iterDeltaRaw (p + 1) x
    have hright : LinEq
        (Lin.lift (zP R C.basis) (iterDeltaRaw R C.basis C.cobracket (p + 1) x))
        (Lin.smul (R.ofNat (p + 1)) (iterDeltaRaw R C.basis C.cobracket (p + 1) x)) := by
      simp only [iterDeltaRaw]
      refine qA (qC _ _ _) ?_
      refine qD (qA (qD (qj _ _ _)) ?_)
      apply qH; intro pr
      refine qD (qA (qC _ _ _) ?_)
      have h1 : LinEq
          (Lin.lift (fun w => Lin.lift (zP R C.basis) (Lin.single (w ++ [pr.2])))
            (iterDeltaRaw R C.basis C.cobracket p pr.1))
          (Lin.lift (fun u => Lin.single (u ++ [pr.2]))
            (Lin.lift (dynkinList R C.basis) (iterDeltaRaw R C.basis C.cobracket p pr.1))) := by
        refine qA ?_ (qD (qC _ _ _))
        refine qK (fun w => w = [])
          (iterDeltaRaw R C.basis C.cobracket p pr.1) ?_ ?_
        · intro w hw; subst hw; exact qg C p pr.1 [] (by simp)
        · intro w hw
          refine qA (qB _ _) ?_
          rw [dynRight_append w hw pr.2]
          exact qP _
      refine qA h1 ?_
      refine qA (qE _ (dynkin_iDelta C p pr.1)) ?_
      exact qN _ _ _
    -- dynLeft part = - iterDeltaRaw (p + 1) x
    have hleft : LinEq
        (Lin.lift (dynLeft R C.basis) (iterDeltaRaw R C.basis C.cobracket (p + 1) x))
        (Lin.neg (iterDeltaRaw R C.basis C.cobracket (p + 1) x)) := by
      have h1 : LinEq
          (Lin.lift (dynLeft R C.basis) (iterDeltaRaw R C.basis C.cobracket (p + 1) x))
          (Lin.lift (fun w => match w with
            | [] => Lin.zero
            | a :: rest => Lin.smul (R.ofInt (koszulSign (C.basis.deg a) (wordDeg C.basis rest)))
                (Lin.single (rest ++ [a])))
            (Lin.lift (fun w => match w with
              | [] => Lin.zero
              | a :: rest => Lin.lift (fun v => Lin.single (a :: v)) (dynkinList R C.basis rest))
              (iterDeltaRaw R C.basis C.cobracket (p + 1) x))) := by
        refine qA ?_ (qD (qC _ _ _))
        refine qK (fun w => w.length < 2)
          (iterDeltaRaw R C.basis C.cobracket (p + 1) x) ?_ ?_
        · intro w hw; exact qg C (p + 1) x w (by omega)
        · intro w hw
          rcases w with _ | ⟨a, _ | ⟨b, r⟩⟩
          · simp at hw
          · simp at hw
          · rw [dynLeft_cons a (b :: r) (by simp)]
            refine qD (qA (qC _ _ _) ?_)
            refine qA ?_ (qj _ _ _)
            refine qK
              (fun v => wordDeg C.basis v ≠ wordDeg C.basis (b :: r))
              (dynkinList R C.basis (b :: r))
              (fun v hv => dynkinList_deg_zero (b :: r) v hv) ?_
            intro v hv
            have hdv : wordDeg C.basis v = wordDeg C.basis (b :: r) := Classical.byContradiction hv
            refine qA (qB _ _) ?_
            dsimp only
            rw [hdv]; exact qP _
      refine qA h1 ?_
      refine qA (qE _ (zq C p x)) ?_
      refine qA (qC _ _ _) ?_
      have h2 : LinEq
          (Lin.lift (fun pr => Lin.lift (fun w => match w with
            | [] => Lin.zero
            | a :: rest => Lin.smul (R.ofInt (koszulSign (C.basis.deg a) (wordDeg C.basis rest)))
                (Lin.single (rest ++ [a])))
            (Lin.lift (fun v => Lin.single (pr.1 :: v)) (iterDeltaRaw R C.basis C.cobracket p pr.2)))
            (C.cobracket x))
          (Lin.lift (fun pr => Lin.smul (R.ofInt (koszulSign (C.basis.deg pr.1) (C.basis.deg pr.2)))
            (Lin.lift (fun v => Lin.single (v ++ [pr.1])) (iterDeltaRaw R C.basis C.cobracket p pr.2)))
            (C.cobracket x)) := by
        apply qH; intro pr
        refine qA (qC _ _ _) ?_
        refine qA ?_ (qj _ _ _)
        refine qK
          (fun v => wordDeg C.basis v ≠ C.basis.deg pr.2)
          (iterDeltaRaw R C.basis C.cobracket p pr.2)
          (fun v hv => iDelta_deg_zero C p pr.2 v hv) ?_
        intro v hv
        have hdv : wordDeg C.basis v = C.basis.deg pr.2 := Classical.byContradiction hv
        refine qA (qB _ _) ?_
        dsimp only
        rw [hdv]; exact qP _
      refine qA h2 ?_
      simp only [iterDeltaRaw]
      refine qD (qA (qD (linEq_lift_neg _ _)) ?_)
      refine qA (qE _ (qD (C.antisym x))) ?_
      refine qA (qC _ _ _) ?_
      apply qH; intro pr
      refine qA (qN _ _ _) ?_
      exact qG _ (qB _ _)
    -- Combine: (p + 1) * v - (- v) = (p + 2) * v
    refine qA (qy hright hleft) ?_
    intro w
    rw [qi, qJ, zU, qJ, zk]
    change R.add (R.mul (R.ofNat (p + 1)) _) _ =
           R.mul (R.add (R.ofNat (p + 1)) R.one) _
    rw [zA, R.one_mul]

/-! ## Section 4B2: Cofree Universal Property (Pillar 3) -/

private lemma iterDelta_eq_toWordLin {R : QAlg.{u}} (C : GradedLieCoalg.{u, v} R) :
    ∀ (k : Nat) (x : C.basis.Idx),
      LinEq (iterDelta C k x)
            (qa R C.basis (k + 1) (iterDeltaRaw R C.basis C.cobracket k x))
  | 0, x => by
    intro w
    rw [qZ]
    simp only [iterDelta, iterDeltaRaw, qM]
    by_cases h : (⟨[x], rfl⟩ : Word C.basis 1) = w
    · subst h; simp
    · have h1 : [x] ≠ w.1 := fun heq => h (Subtype.ext heq)
      simp [h, h1]
  | k + 1, x => by
    intro w
    rw [qZ]
    simp only [iterDelta, iterDeltaRaw]
    have hinner : ∀ pr : C.basis.Idx × C.basis.Idx,
        LinEq (Lin.lift (fun u : Word C.basis (k + 1) =>
                Lin.single (⟨u.1 ++ [pr.2], by simp [u.2]⟩ : Word C.basis (k + 2)))
                (iterDelta C k pr.1))
              (qa R C.basis (k + 2)
                (Lin.lift (fun u => Lin.single (u ++ [pr.2]))
                  (iterDeltaRaw R C.basis C.cobracket k pr.1))) := by
      intro pr
      refine qA (qE _ (iterDelta_eq_toWordLin C k pr.1)) ?_
      unfold qa
      refine qA (qC _ _ _) ?_
      refine qD (qA (qC _ _ _) ?_)
      refine qK (fun u => u.length ≠ k + 1)
        (iterDeltaRaw R C.basis C.cobracket k pr.1)
        (fun u hu => qg C k pr.1 u hu) ?_
      intro u hu
      have hlen : u.length = k + 1 := Classical.byContradiction hu
      rw [dif_pos hlen]
      refine qA (qB _ _) ?_
      refine qD (qA (qB _ _) ?_)
      have hlen2 : (u ++ [pr.2]).length = k + 2 := by simp [hlen]
      rw [dif_pos hlen2]
      exact qP _
    have htop : LinEq
        (Lin.lift (fun pr => Lin.lift (fun u : Word C.basis (k + 1) =>
            Lin.single (⟨u.1 ++ [pr.2], by simp [u.2]⟩ : Word C.basis (k + 2)))
          (iterDelta C k pr.1)) (C.cobracket x))
        (qa R C.basis (k + 2)
          (Lin.lift (fun pr => Lin.lift (fun u => Lin.single (u ++ [pr.2]))
            (iterDeltaRaw R C.basis C.cobracket k pr.1)) (C.cobracket x))) := by
      refine qA (qH hinner (C.cobracket x)) ?_
      unfold qa
      exact qD (qC _ _ _)
    rw [htop w, qZ]

private lemma mapWordTensor_eq_toWordLin {R : QAlg.{u}} {C : GradedLieCoalg.{u, v} R}
    {A : GradedBasis.{w}} (fRaw : C.basis.Idx → Lin R A.Idx) :
    ∀ (n : Nat) (w : Word C.basis n),
      LinEq (mapWordTensor fRaw n w) (qa R A n (qI fRaw w.1))
  | 0, ⟨[], _⟩ => by
    intro z
    rw [qZ]
    simp only [mapWordTensor, qI, qM]
    by_cases h : (⟨[], rfl⟩ : Word A 0) = z
    · subst h; simp
    · have h1 : ([] : List A.Idx) ≠ z.1 := fun heq => h (Subtype.ext heq)
      simp [h, h1]
  | n + 1, ⟨x :: xs, hx⟩ => by
    have hih := mapWordTensor_eq_toWordLin fRaw n ⟨xs, Nat.succ.inj hx⟩
    simp only [mapWordTensor, qI]
    unfold qa
    refine qD (qA (qC _ _ _) ?_)
    apply qH; intro a
    refine qA (qC _ _ _) ?_
    refine qD (qA (qE _ hih) ?_)
    unfold qa
    refine qA (qC _ _ _) ?_
    refine qK (fun u => u.length ≠ n) (qI fRaw xs)
      (fun u hu => qe fRaw xs u (by rw [Nat.succ.inj hx]; exact hu)) ?_
    intro u hu
    have hlen : u.length = n := Classical.byContradiction hu
    rw [dif_pos hlen]
    refine qA (qB _ _) ?_
    refine qD (qA (qB _ _) ?_)
    have hlen2 : (a :: u).length = n + 1 := by simp [hlen]
    rw [dif_pos hlen2]
    exact qP _

private lemma qV {R : QAlg.{u}}
    {C : GradedLieCoalg.{u, v} R} {A : GradedBasis.{w}}
    (fRaw : C.basis.Idx → Lin R A.Idx) (k : Nat) (x : C.basis.Idx) :
    LinEq (Lin.lift (mapWordTensor fRaw (k + 1)) (iterDelta C k x))
          (qa R A (k + 1)
            (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket k x))) := by
  refine qA (qE _ (iterDelta_eq_toWordLin C k x)) ?_
  refine qA (qH (mapWordTensor_eq_toWordLin fRaw (k + 1)) _) ?_
  unfold qa
  refine qA (qC _ _ _) ?_
  refine qD (qA (qC _ _ _) ?_)
  refine qK (fun u => u.length ≠ k + 1)
    (iterDeltaRaw R C.basis C.cobracket k x)
    (fun u hu => qg C k x u hu) ?_
  intro u hu
  have hlen : u.length = k + 1 := Classical.byContradiction hu
  rw [dif_pos hlen]
  exact qD (qB _ _)

private lemma cofreeExtRaw_congr {R : QAlg.{u}} {C : GradedLieCoalg.{u, v} R}
    {A : GradedBasis.{w}} {fRaw gRaw : C.basis.Idx → Lin R A.Idx}
    (hfg : ∀ x, LinEq (fRaw x) (gRaw x)) (n : Nat) (hn : 1 ≤ n) (x : C.basis.Idx) :
    LinEq (cofreeExtRaw fRaw n hn x) (cofreeExtRaw gRaw n hn x) := by
  rcases n with _ | m
  · omega
  · simp only [cofreeExtRaw]
    apply qG
    refine qA (qV fRaw m x) ?_
    refine qA ?_ (qD (qV gRaw m x))
    exact qE _ (qH (mapListTensor_congr hfg) _)

private lemma linEq_tprod_lift_single_right {R : QAlg.{u}} {X : Type v} {Y : Type w}
    [DecidableEq X] [DecidableEq Y] (u : Lin R X) (V : Lin R Y) :
    LinEq (Lin.lift (fun v => Lin.tprod u (Lin.single v)) V) (Lin.tprod u V) := by
  induction V with
  | nil => exact qD (linEq_tprod_zero_right _)
  | cons p Vs ihV =>
    rcases p with ⟨c, v⟩
    intro z; rcases z with ⟨z₁, z₂⟩
    show Lin.coeff (Lin.add (Lin.smul c (Lin.tprod u (Lin.single v)))
      (Lin.lift (fun v => Lin.tprod u (Lin.single v)) Vs)) (z₁, z₂) =
      Lin.coeff (Lin.tprod u ((c, v) :: Vs)) (z₁, z₂)
    rw [qQ, qJ, qR, ihV (z₁, z₂), qR, qR]
    have hcons : Lin.coeff ((c, v) :: Vs) z₂ =
        R.add (R.mul c (Lin.coeff (Lin.single (R := R) v) z₂)) (Lin.coeff Vs z₂) := by
      simp only [Lin.coeff, qM]
      by_cases hv : v = z₂
      · subst hv; simp [qc]
      · simp [hv, qF, R.zero_add]
    rw [hcons, R.left_distrib]
    congr 1
    rw [← R.mul_assoc, R.mul_comm c, R.mul_assoc]

/-- Core universal identity on C: (D_p (x) D_q)(Delta_{p,q}(delta_C^{[p+q-1]}(x)))
    = p * (delta_C^{[p-1]} (x) delta_C^{[q-1]})(delta_C(x)). -/
private lemma dynkin2_deconcat_iDelta {R : QAlg.{u}} (C : GradedLieCoalg.{u, v} R)
    (p' q' : Nat) (x : C.basis.Idx) :
    LinEq
      (Lin.lift (fun w =>
        Lin.tprod (dynkinList R C.basis (w.take (p' + 1)))
                  (dynkinList R C.basis (w.drop (p' + 1))))
        (iterDeltaRaw R C.basis C.cobracket (p' + (q' + 1)) x))
      (Lin.smul (R.ofNat (p' + 1))
        (Lin.lift (fun pr =>
          Lin.tprod (iterDeltaRaw R C.basis C.cobracket p' pr.1)
                    (iterDeltaRaw R C.basis C.cobracket q' pr.2))
          (C.cobracket x))) := by
  refine qA (qE _ (iDelta_split C p' (q' + 1) x)) ?_
  refine qA (qC _ _ _) ?_
  have hstep1 : LinEq
      (Lin.lift (fun w => Lin.lift (fun w' =>
        Lin.tprod (dynkinList R C.basis (w'.take (p' + 1)))
                  (dynkinList R C.basis (w'.drop (p' + 1))))
        (match w with
         | [] => Lin.zero
         | y :: ys => Lin.lift (fun u => Lin.single (u ++ ys))
             (iterDeltaRaw R C.basis C.cobracket p' y)))
        (iterDeltaRaw R C.basis C.cobracket (q' + 1) x))
      (Lin.smul (R.ofNat (p' + 1))
        (Lin.lift (fun w => match w with
          | [] => Lin.zero
          | y :: ys => Lin.tprod (iterDeltaRaw R C.basis C.cobracket p' y) (Lin.single ys))
          (Lin.lift (fun w => match w with
            | [] => Lin.zero
            | a :: rest => Lin.lift (fun v => Lin.single (a :: v)) (dynkinList R C.basis rest))
            (iterDeltaRaw R C.basis C.cobracket (q' + 1) x)))) := by
    refine qA ?_ (qG _ (qD (qC _ _ _)))
    refine qA ?_ (qj _ _ _)
    refine qK (fun w => w.length ≠ q' + 2)
      (iterDeltaRaw R C.basis C.cobracket (q' + 1) x)
      (fun w hw => qg C (q' + 1) x w hw) ?_
    intro w hw
    rcases w with _ | ⟨y, ys⟩
    · simp at hw
    · refine qA (qC _ _ _) ?_
      have hinner : LinEq
          (Lin.lift (fun u => Lin.lift (fun w' =>
              Lin.tprod (dynkinList R C.basis (w'.take (p' + 1)))
                        (dynkinList R C.basis (w'.drop (p' + 1))))
            (Lin.single (u ++ ys)))
            (iterDeltaRaw R C.basis C.cobracket p' y))
          (Lin.tprod (Lin.lift (dynkinList R C.basis) (iterDeltaRaw R C.basis C.cobracket p' y))
                     (dynkinList R C.basis ys)) := by
        have htp : LinEq
            (Lin.tprod (Lin.lift (dynkinList R C.basis) (iterDeltaRaw R C.basis C.cobracket p' y))
                       (dynkinList R C.basis ys))
            (Lin.lift (fun u => Lin.tprod (dynkinList R C.basis u) (dynkinList R C.basis ys))
              (iterDeltaRaw R C.basis C.cobracket p' y)) := by
          intro z; rcases z with ⟨z₁, z₂⟩
          rw [qR]
          have h1 : ∀ (U : Lin R (List C.basis.Idx)),
              Lin.coeff (Lin.lift (fun u => Lin.tprod (dynkinList R C.basis u) (dynkinList R C.basis ys)) U) (z₁, z₂) =
              R.mul (Lin.coeff (Lin.lift (dynkinList R C.basis) U) z₁) (Lin.coeff (dynkinList R C.basis ys) z₂) := by
            intro U
            induction U with
            | nil => change Lin.coeff Lin.zero (z₁, z₂) = R.mul (Lin.coeff Lin.zero z₁) _; rw [qb, qb, qT]
            | cons p Us ihU =>
              rcases p with ⟨c, u⟩
              show Lin.coeff (Lin.add (Lin.smul c (Lin.tprod (dynkinList R C.basis u) (dynkinList R C.basis ys)))
                (Lin.lift (fun u => Lin.tprod (dynkinList R C.basis u) (dynkinList R C.basis ys)) Us)) (z₁, z₂) =
                R.mul (Lin.coeff (Lin.add (Lin.smul c (dynkinList R C.basis u))
                  (Lin.lift (dynkinList R C.basis) Us)) z₁) (Lin.coeff (dynkinList R C.basis ys) z₂)
              rw [qQ, qJ, qR, ihU, qQ, qJ,
                  zA, R.mul_assoc]
          exact (h1 (iterDeltaRaw R C.basis C.cobracket p' y)).symm
        refine qA ?_ (qD htp)
        refine qK (fun u => u.length ≠ p' + 1)
          (iterDeltaRaw R C.basis C.cobracket p' y)
          (fun u hu => qg C p' y u hu) ?_
        intro u hu
        have hlen : u.length = p' + 1 := Classical.byContradiction hu
        refine qA (qB _ _) ?_
        rw [List.take_left' hlen, List.drop_left' hlen]
        exact qP _
      refine qA hinner ?_
      refine qA (zD (dynkin_iDelta C p' y) (qP _)) ?_
      refine qA (linEq_tprod_smul_left _ _ _) ?_
      apply qG
      refine qD (qA (qC _ _ _) ?_)
      refine qA ?_ (linEq_tprod_lift_single_right (iterDeltaRaw R C.basis C.cobracket p' y) (dynkinList R C.basis ys))
      apply qH; intro v
      exact qB _ _
  refine qA hstep1 ?_
  apply qG
  refine qA (qE _ (zq C q' x)) ?_
  refine qA (qC _ _ _) ?_
  apply qH; intro pr
  refine qA (qC _ _ _) ?_
  refine qA ?_ (linEq_tprod_lift_single_right (iterDeltaRaw R C.basis C.cobracket p' pr.1)
    (iterDeltaRaw R C.basis C.cobracket q' pr.2))
  apply qH; intro v
  exact qB _ _

/-- Naturality of deconcat + dynkin2 under mapListTensor. -/
private lemma dynkin2_deconcat_mapListTensor {R : QAlg.{u}} {B : GradedBasis.{v}}
    {A : GradedBasis.{w}} {fRaw : B.Idx → Lin R A.Idx}
    (hf : ∀ x a, Lin.coeff (fRaw x) a ≠ R.zero → A.deg a = B.deg x)
    (p q : Nat) (u : List B.Idx) (hu : u.length = p + q) :
    LinEq
      (Lin.lift (fun w =>
        Lin.tprod (dynkinList R A (w.take p)) (dynkinList R A (w.drop p)))
        (qI fRaw u))
      (Lin.tprod
        (Lin.lift (qI fRaw) (dynkinList R B (u.take p)))
        (Lin.lift (qI fRaw) (dynkinList R B (u.drop p)))) := by
  have hu_eq : u = u.take p ++ u.drop p := (List.take_append_drop p u).symm
  have htp_len : (u.take p).length = p := by rw [List.length_take, hu]; omega
  have hmap := zY fRaw (u.take p) (u.drop p)
  rw [← hu_eq] at hmap
  refine qA (qE _ hmap) ?_
  refine qA (qC _ _ _) ?_
  have h1 : LinEq
      (Lin.lift (fun w₁ => Lin.lift (fun w =>
          Lin.tprod (dynkinList R A (w.take p)) (dynkinList R A (w.drop p)))
        (Lin.lift (fun w₂ => Lin.single (w₁ ++ w₂)) (qI fRaw (u.drop p))))
        (qI fRaw (u.take p)))
      (Lin.tprod
        (Lin.lift (dynkinList R A) (qI fRaw (u.take p)))
        (Lin.lift (dynkinList R A) (qI fRaw (u.drop p)))) := by
    refine qA ?_ (linEq_lift_tprod (dynkinList R A) (dynkinList R A)
      (qI fRaw (u.take p)) (qI fRaw (u.drop p)))
    change LinEq _ (Lin.lift (fun pr => Lin.tprod (dynkinList R A pr.1) (dynkinList R A pr.2))
      (Lin.lift (fun w₁ => Lin.lift (fun w₂ => Lin.single (w₁, w₂)) (qI fRaw (u.drop p)))
        (qI fRaw (u.take p))))
    refine qD (qA (qC _ _ _) ?_)
    refine qK (fun w₁ => w₁.length ≠ p)
      (qI fRaw (u.take p))
      (fun w₁ hw₁ => qe fRaw (u.take p) w₁ (by rw [htp_len]; exact hw₁)) ?_
    intro w₁ hw₁
    have hlen1 : w₁.length = p := Classical.byContradiction hw₁
    refine qA (qC _ _ _) ?_
    refine qD (qA (qC _ _ _) ?_)
    apply qH; intro w₂
    refine qA (qB _ _) ?_
    refine qD (qA (qB _ _) ?_)
    rw [List.take_left' hlen1, List.drop_left' hlen1]
    exact qP _
  refine qA h1 ?_
  exact zD (zm hf (u.take p))
                          (zm hf (u.drop p))

private lemma qo {R : QAlg.{u}} {A : GradedBasis.{w}}
    {n : Nat} (w z : Word A n) :
    Lin.coeff (dynkinWord R A w) z = Lin.coeff (dynkinList R A w.1) z.1 := by
  have h1 := zg (R := R) (A := A) n (Lin.single w.1)
    (fun u hu => by
      simp only [qM]
      have : w.1 ≠ u := fun heq => hu (by rw [← heq, w.2])
      simp [this]) z
  have htw : LinEq (qa R A n (Lin.single w.1)) (Lin.single w) := by
    intro x; rw [qZ, qM, qM]
    by_cases hx : w = x
    · subst hx; simp
    · have hne : w.1 ≠ x.1 := fun heq => hx (Subtype.ext heq)
      simp [hx, hne]
  unfold dynkinLin at h1
  rw [qE _ htw z, qB _ _ z, qZ, qB _ _ z.1] at h1
  exact h1

/-- Bridge: dynkin2Lin on deconcatLin of toWordLin. -/
private lemma dynkin2Lin_deconcatLin_toWordLin {R : QAlg.{u}} {A : GradedBasis.{w}}
    (p q : Nat) (v : Lin R (List A.Idx))
    (hsupp : ∀ l, l.length ≠ p + q → Lin.coeff v l = R.zero) :
    LinEq (qd R A p q (deconcatLin R A p q (qa R A (p + q) v)))
          (zN R A p q
            (Lin.lift (fun w =>
              Lin.tprod (dynkinList R A (w.take p)) (dynkinList R A (w.drop p))) v)) := by
  unfold qd deconcatLin qa zN
  refine qA (qC _ _ _) ?_
  refine qA (qC _ _ _) ?_
  refine qD (qA (qC _ _ _) ?_)
  refine qK (fun l => l.length ≠ p + q) v hsupp ?_
  intro l hl
  have hlen : l.length = p + q := Classical.byContradiction hl
  rw [dif_pos hlen]
  refine qD (qA (qB _ _) ?_)
  refine qA (qB _ _) ?_
  intro z; rcases z with ⟨z₁, z₂⟩
  change Lin.coeff (Lin.tprod (dynkinWord R A ⟨l.take p, _⟩) (dynkinWord R A ⟨l.drop p, _⟩)) (z₁, z₂) =
         Lin.coeff (zN R A p q (Lin.tprod (dynkinList R A (l.take p)) (dynkinList R A (l.drop p)))) (z₁, z₂)
  rw [zJ, qR, qR,
      qo, qo]

/-- dynkin2Lin commutes with twistLin (since dynkinWord preserves word degree). -/
private lemma dynkin2Lin_twistLin {R : QAlg.{u}} {A : GradedBasis.{w}} {p q : Nat}
    (u : Lin R (Word A q × Word A p)) :
    LinEq (qd R A p q (twistLin R A u))
          (twistLin R A (qd R A q p u)) := by
  unfold qd twistLin
  refine qA (qC _ _ _) ?_
  refine qD (qA (qC _ _ _) ?_)
  apply qH; intro pr
  rcases pr with ⟨w₁, w₂⟩
  refine qD (qA (qN _ _ _) ?_)
  refine qA (qG _ (qB _ _)) ?_
  intro z; rcases z with ⟨z₁, z₂⟩
  rw [qJ, qR]
  have htw : LinEq
      (Lin.lift (twistWord R A) (Lin.tprod (dynkinWord R A w₁) (dynkinWord R A w₂)))
      (Lin.smul (R.ofInt (koszulSign (wordDeg A w₁.1) (wordDeg A w₂.1)))
        (Lin.tprod (dynkinWord R A w₂) (dynkinWord R A w₁))) := by
    have hcoeff : ∀ (a : Word A q) (b : Word A p),
        Lin.coeff (Lin.lift (twistWord R A) (Lin.tprod (dynkinWord R A w₁) (dynkinWord R A w₂))) (b, a) =
        R.mul (R.ofInt (koszulSign (wordDeg A a.1) (wordDeg A b.1)))
          (R.mul (Lin.coeff (dynkinWord R A w₁) a) (Lin.coeff (dynkinWord R A w₂) b)) := by
      intro a b
      have h1 : LinEq (Lin.lift (twistWord R A) (Lin.tprod (dynkinWord R A w₁) (dynkinWord R A w₂)))
          (Lin.lift (fun x => Lin.lift (fun y => twistWord R A (x, y)) (dynkinWord R A w₂))
            (dynkinWord R A w₁)) := by
        change LinEq (Lin.lift (twistWord R A)
          (Lin.lift (fun x => Lin.lift (fun y => Lin.single (x, y)) (dynkinWord R A w₂)) (dynkinWord R A w₁))) _
        refine qA (qC _ _ _) ?_
        apply qH; intro x
        refine qA (qC _ _ _) ?_
        apply qH; intro y
        exact qB _ _
      rw [h1 (b, a)]
      have h2 : ∀ (U : Lin R (Word A q)) (V : Lin R (Word A p)),
          Lin.coeff (Lin.lift (fun x => Lin.lift (fun y => twistWord R A (x, y)) V) U) (b, a) =
          R.mul (R.ofInt (koszulSign (wordDeg A a.1) (wordDeg A b.1)))
            (R.mul (Lin.coeff U a) (Lin.coeff V b)) := by
        intro U V
        induction U with
        | nil => change Lin.coeff Lin.zero (b, a) = R.mul _ (R.mul (Lin.coeff Lin.zero a) _); rw [qb, qb, qT, qF]
        | cons pr Us ihU =>
          rcases pr with ⟨c, x⟩
          have hcons : LinEq ((c, x) :: Us) (Lin.add (Lin.smul c (Lin.single x)) Us) := by
            intro t; rw [qQ, qJ, qM]; simp only [Lin.coeff]
            by_cases ht : x = t
            · subst ht; simp [qc]
            · simp [ht, qF, R.zero_add]
          rw [qE _ hcons (b, a), qX _ _ _ (b, a), qQ,
              qN _ _ _ (b, a), qJ, qB _ _ (b, a), ihU,
              hcons a, qQ, qJ, qM, zA, R.left_distrib]
          congr 1
          have hV : ∀ (W : Lin R (Word A p)),
              Lin.coeff (Lin.lift (fun y => twistWord R A (x, y)) W) (b, a) =
              R.mul (R.ofInt (koszulSign (wordDeg A a.1) (wordDeg A b.1)))
                (R.mul (if x = a then R.one else R.zero) (Lin.coeff W b)) := by
            intro W
            induction W with
            | nil => change Lin.coeff Lin.zero (b, a) = R.mul _ (R.mul _ (Lin.coeff Lin.zero b)); rw [qb, qb, qF, qF]
            | cons pr2 Ws ihW =>
              rcases pr2 with ⟨d, y⟩
              have hcons2 : LinEq ((d, y) :: Ws) (Lin.add (Lin.smul d (Lin.single y)) Ws) := by
                intro t; rw [qQ, qJ, qM]; simp only [Lin.coeff]
                by_cases ht : y = t
                · subst ht; simp [qc]
                · simp [ht, qF, R.zero_add]
              rw [qE _ hcons2 (b, a), qX _ _ _ (b, a), qQ,
                  qN _ _ _ (b, a), qJ, qB _ _ (b, a), ihW,
                  hcons2 b, qQ, qJ, qM, R.left_distrib, R.left_distrib]
              congr 1
              simp only [twistWord, qJ, qM]
              by_cases hx : x = a
              · subst hx
                by_cases hy : y = b
                · subst hy
                  simp only [↓reduceIte, qc, R.one_mul]
                  exact R.mul_comm _ _
                · have hne : (y, x) ≠ (b, x) := fun h => hy (Prod.mk.inj h).1
                  simp [hy, hne, qF]
              · have hne : (y, x) ≠ (b, a) := fun h => hx (Prod.mk.inj h).2
                simp [hx, hne, qT, qF]
          rw [hV V]
          rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm c (R.ofInt _), R.mul_assoc, R.mul_assoc]
          congr 1; rw [← R.mul_assoc]
      exact h2 (dynkinWord R A w₁) (dynkinWord R A w₂)
    intro y; rcases y with ⟨b, a⟩
    rw [hcoeff a b, qJ, qR]
    by_cases h1 : wordDeg A a.1 = wordDeg A w₁.1
    · by_cases h2 : wordDeg A b.1 = wordDeg A w₂.1
      · rw [h1, h2, R.mul_comm (Lin.coeff (dynkinWord R A w₁) a)]
      · rw [qo w₂ b, dynkinList_deg_zero w₂.1 b.1 h2,
            qF, qT, qF, qF]
    · rw [qo w₁ a, dynkinList_deg_zero w₁.1 a.1 h1,
          qT, qF, qF, qF]
  rw [htw (z₁, z₂), qJ, qR]

/-- The explicit cofree extension cofreeExtRaw satisfies the Lie coalgebra morphism law. -/
private lemma cofreeExtRaw_cobracket_hom {R : QAlg.{u}} {C : GradedLieCoalg.{u, v} R}
    {A : GradedBasis.{w}} (fRaw : C.basis.Idx → Lin R A.Idx)
    (hf : ∀ x a, Lin.coeff (fRaw x) a ≠ R.zero → A.deg a = C.basis.deg x)
    (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (x : C.basis.Idx) :
    qLie2 (lieCobracketLin R A p q (cofreeExtRaw fRaw (p + q) (by omega) x)) =
    qLie2 (Lin.lift (fun pr => Lin.tprod (cofreeExtRaw fRaw p hp pr.1) (cofreeExtRaw fRaw q hq pr.2))
      (C.cobracket x)) := by
  rcases p with _ | p'; · omega
  rcases q with _ | q'; · omega
  apply qLie2_eq_of_dynkin2_eq hp hq
  let T : Lin R (Word A (p' + 1) × Word A (q' + 1)) :=
    zN R A (p' + 1) (q' + 1)
      (Lin.lift (fun pr =>
        Lin.tprod
          (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket p' pr.1))
          (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket q' pr.2)))
        (C.cobracket x))
  have hd_one : ∀ (k : Nat) (y : C.basis.Idx),
      LinEq (dynkinLin R A (k + 1) (cofreeExtRaw fRaw (k + 1) (by omega) y))
            (qa R A (k + 1)
              (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket k y))) := by
    intro k y
    simp only [cofreeExtRaw]
    refine qA (qN _ _ _) ?_
    refine qA (qG _
      (qE _ (qV fRaw k y))) ?_
    have hsupp : ∀ l, l.length ≠ k + 1 →
        Lin.coeff (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket k y)) l = R.zero := by
      intro l hl
      apply qS
      intro u hu
      have hlu : u.length = k + 1 :=
        Classical.byContradiction (fun h => hu (qg C k y u h))
      exact qe fRaw u l (by rw [hlu]; exact hl)
    refine qA (qG _ (zg (k + 1) _ hsupp)) ?_
    have hnat : LinEq
        (Lin.lift (dynkinList R A) (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket k y)))
        (Lin.smul (R.ofNat (k + 1))
          (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket k y))) := by
      refine qA (qC _ _ _) ?_
      refine qA (qH (zm hf) _) ?_
      refine qA (qD (qC _ _ _)) ?_
      refine qA (qE _ (dynkin_iDelta C k y)) ?_
      exact qN _ _ _
    refine qA (qG _ (qE _ hnat)) ?_
    refine qA (qG _ (qN _ _ _)) ?_
    refine qA (qp _ _ _) ?_
    rw [R.mul_comm, zG R (k + 1) (Nat.succ_ne_zero k)]
    exact zQ _
  have hrhs : LinEq
      (qd R A (p' + 1) (q' + 1)
        (Lin.lift (fun pr => Lin.tprod (cofreeExtRaw fRaw (p' + 1) hp pr.1)
                                       (cofreeExtRaw fRaw (q' + 1) hq pr.2)) (C.cobracket x)))
      T := by
    unfold qd
    refine qA (qC _ _ _) ?_
    have hinner : ∀ pr : C.basis.Idx × C.basis.Idx,
        LinEq (qd R A (p' + 1) (q' + 1)
          (Lin.tprod (cofreeExtRaw fRaw (p' + 1) hp pr.1) (cofreeExtRaw fRaw (q' + 1) hq pr.2)))
          (zN R A (p' + 1) (q' + 1)
            (Lin.tprod
              (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket p' pr.1))
              (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket q' pr.2)))) := by
      intro pr
      refine qA (zx _ _) ?_
      refine qA (zD (hd_one p' pr.1) (hd_one q' pr.2)) ?_
      intro z; rcases z with ⟨z₁, z₂⟩
      rw [qR, qZ, qZ, zJ, qR]
    refine qA (qH hinner (C.cobracket x)) ?_
    unfold T zN
    exact qD (qC _ _ _)
  have hdec_eval : ∀ (a' b' : Nat),
      LinEq
        (qd R A (a' + 1) (b' + 1)
          (deconcatLin R A (a' + 1) (b' + 1)
            (qa R A ((a' + 1) + (b' + 1))
              (Lin.lift (qI fRaw)
                (iterDeltaRaw R C.basis C.cobracket (a' + (b' + 1)) x)))))
        (Lin.smul (R.ofNat (a' + 1))
          (zN R A (a' + 1) (b' + 1)
            (Lin.lift (fun pr =>
              Lin.tprod
                (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket a' pr.1))
                (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket b' pr.2)))
              (C.cobracket x)))) := by
    intro a' b'
    have hsupp : ∀ l, l.length ≠ (a' + 1) + (b' + 1) →
        Lin.coeff (Lin.lift (qI fRaw)
          (iterDeltaRaw R C.basis C.cobracket (a' + (b' + 1)) x)) l = R.zero := by
      intro l hl
      apply qS
      intro u hu
      have hlu : u.length = a' + (b' + 1) + 1 :=
        Classical.byContradiction (fun h => hu (qg C (a' + (b' + 1)) x u h))
      exact qe fRaw u l (by omega)
    refine qA (dynkin2Lin_deconcatLin_toWordLin (a' + 1) (b' + 1) _ hsupp) ?_
    refine qA ?_ (qN _ _ _)
    apply qE
    refine qA (qC _ _ _) ?_
    have hnat : LinEq
        (Lin.lift (fun u => Lin.lift (fun w =>
            Lin.tprod (dynkinList R A (w.take (a' + 1))) (dynkinList R A (w.drop (a' + 1))))
          (qI fRaw u))
          (iterDeltaRaw R C.basis C.cobracket (a' + (b' + 1)) x))
        (Lin.lift (fun pr => Lin.tprod (qI fRaw pr.1) (qI fRaw pr.2))
          (Lin.lift (fun u =>
            Lin.tprod (dynkinList R C.basis (u.take (a' + 1)))
                      (dynkinList R C.basis (u.drop (a' + 1))))
            (iterDeltaRaw R C.basis C.cobracket (a' + (b' + 1)) x))) := by
      refine qD (qA (qC _ _ _) ?_)
      refine qK (fun u => u.length ≠ (a' + 1) + (b' + 1))
        (iterDeltaRaw R C.basis C.cobracket (a' + (b' + 1)) x)
        (fun u hu => qg C (a' + (b' + 1)) x u (by omega)) ?_
      intro u hu
      have hlen : u.length = (a' + 1) + (b' + 1) := Classical.byContradiction hu
      refine qA (linEq_lift_tprod (qI fRaw) (qI fRaw) _ _) ?_
      exact qD (dynkin2_deconcat_mapListTensor hf (a' + 1) (b' + 1) u hlen)
    refine qA hnat ?_
    refine qA (qE _ (dynkin2_deconcat_iDelta C a' b' x)) ?_
    refine qA (qN _ _ _) ?_
    apply qG
    refine qA (qC _ _ _) ?_
    apply qH; intro pr
    exact linEq_lift_tprod (qI fRaw) (qI fRaw) _ _
  have hlhs : LinEq
      (qd R A (p' + 1) (q' + 1)
        (lieCobracketLin R A (p' + 1) (q' + 1)
          (cofreeExtRaw fRaw ((p' + 1) + (q' + 1)) (by omega) x)))
      T := by
    have hcof : LinEq (cofreeExtRaw fRaw ((p' + 1) + (q' + 1)) (by omega) x)
        (Lin.smul (R.invNat ((p' + 1) + (q' + 1)) (by omega))
          (qa R A ((p' + 1) + (q' + 1))
            (Lin.lift (qI fRaw)
              (iterDeltaRaw R C.basis C.cobracket (p' + (q' + 1)) x)))) := by
      have h1 := qV (C := C) (A := A) fRaw (p' + 1 + q') x
      have hidx : p' + (q' + 1) = p' + 1 + q' := by omega
      rw [hidx]
      change LinEq (Lin.smul (R.invNat (p' + 1 + q' + 1) (Nat.succ_ne_zero _))
        (Lin.lift (mapWordTensor fRaw (p' + 1 + q' + 1)) (iterDelta C (p' + 1 + q') x))) _
      exact qG _ h1
    refine qA (qE _ (qE _ hcof)) ?_
    refine qA (qE _ (qN _ _ _)) ?_
    refine qA (qN _ _ _) ?_
    let V := qa R A ((p' + 1) + (q' + 1))
      (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket (p' + (q' + 1)) x))
    have hlc : LinEq (lieCobracketLin R A (p' + 1) (q' + 1) V)
        (Lin.sub (deconcatLin R A (p' + 1) (q' + 1) V)
                 (twistLin R A (deconcatLin R A (q' + 1) (p' + 1)
                   (Nat.add_comm (p' + 1) (q' + 1) ▸ V)))) := by
      unfold lieCobracketLin lieCobracketWord deconcatLin twistLin
      refine qA (zp _ _ V) ?_
      apply qy (qP _)
      refine qD (qA (qC _ _ _) ?_)
      have htr : ∀ (m₁ m₂ : Nat) (h : m₁ = m₂) (u : Lin R (Word A m₁))
          (g : Word A m₂ → Lin R (Word A (p' + 1) × Word A (q' + 1))),
          LinEq (Lin.lift g (h ▸ u)) (Lin.lift (fun w => g (h ▸ w)) u) := by
        intro m₁ m₂ h; subst h; intro u g; exact qP _
      exact htr _ _ (Nat.add_comm (p' + 1) (q' + 1)) V _
    refine qA (qG _ (qE _ hlc)) ?_
    refine qA (qG _ (zH _ _ _)) ?_
    have hterm1 : LinEq (qd R A (p' + 1) (q' + 1) (deconcatLin R A (p' + 1) (q' + 1) V))
        (Lin.smul (R.ofNat (p' + 1)) T) := hdec_eval p' q'
    have hVcomm : LinEq (Nat.add_comm (p' + 1) (q' + 1) ▸ V)
        (qa R A ((q' + 1) + (p' + 1))
          (Lin.lift (qI fRaw)
            (iterDeltaRaw R C.basis C.cobracket (q' + (p' + 1)) x))) := by
      have hcomm1 : (p' + 1) + (q' + 1) = (q' + 1) + (p' + 1) := Nat.add_comm _ _
      have hcomm2 : p' + (q' + 1) = q' + (p' + 1) := by omega
      intro w
      have hcoef : ∀ (n₁ n₂ : Nat) (h : n₁ = n₂) (u : Lin R (List A.Idx)) (z : Word A n₂),
          Lin.coeff (h ▸ qa R A n₁ u) z = Lin.coeff u z.1 := by
        intro n₁ n₂ h; subst h; intro u z; exact qZ n₁ u z
      rw [hcoef _ _ hcomm1 _ w, qZ, hcomm2]
    have hterm2 : LinEq
        (qd R A (p' + 1) (q' + 1)
          (twistLin R A (deconcatLin R A (q' + 1) (p' + 1)
            (Nat.add_comm (p' + 1) (q' + 1) ▸ V))))
        (Lin.neg (Lin.smul (R.ofNat (q' + 1)) T)) := by
      refine qA (dynkin2Lin_twistLin _) ?_
      refine qA (qE _ (qE _ (qE _ hVcomm))) ?_
      refine qA (qE _ (hdec_eval q' p')) ?_
      refine qA (qN _ _ _) ?_
      have htw_T : LinEq
          (twistLin R A
            (zN R A (q' + 1) (p' + 1)
              (Lin.lift (fun pr =>
                Lin.tprod
                  (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket q' pr.1))
                  (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket p' pr.2)))
                (C.cobracket x))))
          (Lin.neg T) := by
        have htw_coeff : ∀ (u : Lin R (Word A (q' + 1) × Word A (p' + 1)))
            (z₁ : Word A (p' + 1)) (z₂ : Word A (q' + 1)),
            Lin.coeff (twistLin R A u) (z₁, z₂) =
            R.mul (R.ofInt (koszulSign (wordDeg A z₂.1) (wordDeg A z₁.1)))
                  (Lin.coeff u (z₂, z₁)) := by
          intro u z₁ z₂
          induction u with
          | nil => change Lin.coeff Lin.zero (z₁, z₂) = R.mul _ (Lin.coeff Lin.zero (z₂, z₁)); rw [qb, qb, qF]
          | cons pr us ihu =>
            rcases pr with ⟨c, ⟨w₂, w₁⟩⟩
            have hcons : LinEq ((c, (w₂, w₁)) :: us) (Lin.add (Lin.smul c (Lin.single (w₂, w₁))) us) := by
              intro t; rw [qQ, qJ, qM]; simp only [Lin.coeff]
              by_cases ht : (w₂, w₁) = t
              · subst ht; simp [qc]
              · simp [ht, qF, R.zero_add]
            unfold twistLin at ihu ⊢
            rw [qE _ hcons (z₁, z₂), qX _ _ _ (z₁, z₂), qQ,
                qN _ _ _ (z₁, z₂), qJ, qB _ _ (z₁, z₂), ihu,
                hcons (z₂, z₁), qQ, qJ, qM, R.left_distrib]
            congr 1
            simp only [twistWord, qJ, qM]
            by_cases h1 : w₁ = z₁
            · subst h1
              by_cases h2 : w₂ = z₂
              · subst h2; simp only [↓reduceIte, qc]; rw [R.mul_comm]
              · have hne : (w₁, w₂) ≠ (w₁, z₂) := fun h => h2 (Prod.mk.inj h).2
                have hne2 : (w₂, w₁) ≠ (z₂, w₁) := fun h => h2 (Prod.mk.inj h).1
                simp [hne, hne2, qF]
            · have hne : (w₁, w₂) ≠ (z₁, z₂) := fun h => h1 (Prod.mk.inj h).1
              have hne2 : (w₂, w₁) ≠ (z₂, z₁) := fun h => h1 (Prod.mk.inj h).2
              simp [hne, hne2, qF]
        intro z; rcases z with ⟨z₁, z₂⟩
        rw [htw_coeff _ z₁ z₂, zJ, zU, zJ]
        have hanti_rhs : LinEq
            (Lin.neg (Lin.lift (fun pr =>
              Lin.tprod
                (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket p' pr.1))
                (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket q' pr.2)))
              (C.cobracket x)))
            (Lin.lift (fun pr =>
              Lin.smul (R.ofInt (koszulSign (C.basis.deg pr.1) (C.basis.deg pr.2)))
                (Lin.tprod
                  (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket p' pr.2))
                  (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket q' pr.1))))
              (C.cobracket x)) := by
          refine qA (qD (linEq_lift_neg _ _)) ?_
          refine qA (qE _ (qD (C.antisym x))) ?_
          refine qA (qC _ _ _) ?_
          apply qH; intro pr
          refine qA (qN _ _ _) ?_
          exact qG _ (qB _ _)
        rw [← zU, hanti_rhs (z₁.1, z₂.1)]
        let ks := zi ((C.cobracket x).map Prod.snd)
        have hnd : ks.Nodup := zf _
        have hcu : ∀ p ∈ C.cobracket x, p.2 ∈ ks := fun p hp =>
          (zc _ _).mpr (List.mem_map_of_mem hp)
        rw [← qm _ (z₂.1, z₁.1) (C.cobracket x) ks hnd hcu,
            ← qm _ (z₁.1, z₂.1) (C.cobracket x) ks hnd hcu]
        clear hnd hcu
        induction ks with
        | nil => simp only [zh, qF]
        | cons k rest ihk =>
          simp only [zh]
          rw [R.left_distrib, ihk]
          congr 1
          rw [qR, qJ, qR]
          by_cases hd1 : wordDeg A z₂.1 = C.basis.deg k.1
          · by_cases hd2 : wordDeg A z₁.1 = C.basis.deg k.2
            · rw [hd1, hd2, R.mul_comm (Lin.coeff (Lin.lift (qI fRaw) _) z₂.1)]
              rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (R.ofInt _), R.mul_assoc, R.mul_assoc]
            · have h0 : Lin.coeff (Lin.lift (qI fRaw)
                (iterDeltaRaw R C.basis C.cobracket p' k.2)) z₁.1 = R.zero := by
                apply qS; intro u hu
                have hdu : wordDeg C.basis u = C.basis.deg k.2 :=
                  Classical.byContradiction (fun h => hu (iDelta_deg_zero C p' k.2 u h))
                exact ze hf u z₁.1 (by rw [hdu]; exact hd2)
              rw [h0, qF, qT, qF, qF, qF, qF]
          · have h0 : Lin.coeff (Lin.lift (qI fRaw)
              (iterDeltaRaw R C.basis C.cobracket q' k.1)) z₂.1 = R.zero := by
              apply qS; intro u hu
              have hdu : wordDeg C.basis u = C.basis.deg k.1 :=
                Classical.byContradiction (fun h => hu (iDelta_deg_zero C q' k.1 u h))
              exact ze hf u z₂.1 (by rw [hdu]; exact hd1)
            rw [h0, qT, qF, qF, qF, qF, qF]
      refine qA (qG _ htw_T) ?_
      intro z; rw [qJ, zU, zU, qJ, zC]
    refine qA (qG _ (qy hterm1 hterm2)) ?_
    intro z
    rw [qJ, qi, qJ, zU, qJ, zk,
        ← zA, ← R.mul_assoc]
    have hof : R.add (R.ofNat (p' + 1)) (R.ofNat (q' + 1)) = R.ofNat ((p' + 1) + (q' + 1)) := by
      have hadd_ofNat : ∀ a b : Nat, R.add (R.ofNat a) (R.ofNat b) = R.ofNat (a + b) := by
        intro a b
        induction b with
        | zero => simp [QAlg.ofNat, qh]
        | succ m ihm =>
          show R.add (R.ofNat a) (R.add (R.ofNat m) R.one) = R.add (R.ofNat (a + m)) R.one
          rw [← R.add_assoc, ihm]
      exact hadd_ofNat (p' + 1) (q' + 1)
    rw [hof, R.mul_comm (R.invNat _ _), zG R ((p' + 1) + (q' + 1)) (by omega), R.one_mul]
  exact qA hlhs (qD hrhs)

/-- Concatenating (D_{m+1} (x) D_1)(lieCobracket_{m+1, 1}(v)) recovers D_{m+2}(v). -/
private lemma concat_dynkin2_lieCobracket {R : QAlg.{u}} {A : GradedBasis.{w}}
    (m : Nat) (v : Lin R (Word A ((m + 1) + 1))) :
    LinEq
      (Lin.lift (fun pr : Word A (m + 1) × Word A 1 =>
        Lin.single (⟨pr.1.1 ++ pr.2.1, by simp [pr.1.2, pr.2.2]⟩ : Word A ((m + 1) + 1)))
        (qd R A (m + 1) 1 (lieCobracketLin R A (m + 1) 1 v)))
      (dynkinLin R A ((m + 1) + 1) v) := by
  unfold qd lieCobracketLin dynkinLin
  refine qA (qC _ _ _) ?_
  refine qA (qC _ _ _) ?_
  apply qH; intro w
  rcases w with ⟨l, hl⟩
  rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hl
  · simp at hl
  · let w0 : Word A ((m + 1) + 1) := ⟨a :: b :: rest, hl⟩
    have hconcat_tprod : ∀ (u : Lin R (Word A (m + 1))) (c : A.Idx),
        LinEq (Lin.lift (fun pr : Word A (m + 1) × Word A 1 =>
          Lin.single (⟨pr.1.1 ++ pr.2.1, by simp [pr.1.2, pr.2.2]⟩ : Word A ((m + 1) + 1)))
          (Lin.tprod u (Lin.single ⟨[c], rfl⟩)))
          (Lin.lift (fun x : Word A (m + 1) =>
            Lin.single (⟨x.1 ++ [c], by simp [x.2]⟩ : Word A ((m + 1) + 1))) u) := by
      intro u c
      change LinEq (Lin.lift _ (Lin.lift (fun x => Lin.lift (fun y => Lin.single (x, y)) (Lin.single (⟨[c], rfl⟩ : Word A 1))) u)) _
      refine qA (qC _ _ _) ?_
      apply qH; intro x
      refine qA (qC _ _ _) ?_
      refine qA (qB _ _) ?_
      exact qB _ _
    have hdw1 : ∀ (c : A.Idx), LinEq (dynkinWord R A (⟨[c], rfl⟩ : Word A 1)) (Lin.single ⟨[c], rfl⟩) := by
      intro c z
      rw [qo]
      simp only [dynkinList, qM]
      by_cases h : (⟨[c], rfl⟩ : Word A 1) = z
      · subst h; simp
      · have hne : [c] ≠ z.1 := fun heq => h (Subtype.ext heq)
        simp [h, hne]
    refine qA (qD (qC _ _ _)) ?_
    show LinEq
      (Lin.lift (fun pr : Word A (m + 1) × Word A 1 =>
        Lin.single (⟨pr.1.1 ++ pr.2.1, by simp [pr.1.2, pr.2.2]⟩ : Word A ((m + 1) + 1)))
        (Lin.lift (fun pr => Lin.tprod (dynkinWord R A pr.1) (dynkinWord R A pr.2))
          (Lin.sub (deconcatWord R A (m + 1) 1 w0)
            (twistLin R A (deconcatWord R A 1 (m + 1) (Nat.add_comm (m + 1) 1 ▸ w0))))))
      (dynkinWord R A w0)
    unfold deconcatWord twistLin
    refine qA (qE _ (zH _ _ _)) ?_
    refine qA (zH _ _ _) ?_
    have hlast : (a :: b :: rest) = (a :: b :: rest).dropLast ++ [(b :: rest).getLast (by simp)] :=
      (qs (by simp)).symm
    have hlen_rest : rest.length = m := by simp [List.length_cons] at hl; omega
    have hlen_dl : (a :: b :: rest).dropLast.length = m + 1 := by simp [hlen_rest]
    have hlen_br : (b :: rest).length = m + 1 := by simp [hlen_rest]
    have htk : (a :: b :: rest).take (m + 1) = (a :: b :: rest).dropLast := by
      have h := List.take_left' hlen_dl (l₂ := [(b :: rest).getLast (by simp)])
      rw [← hlast] at h; exact h
    have hdr : (a :: b :: rest).drop (m + 1) = [(b :: rest).getLast (by simp)] := by
      have h := List.drop_left' hlen_dl (l₂ := [(b :: rest).getLast (by simp)])
      rw [← hlast] at h; exact h
    have hsp1 : splitWord (m + 1) 1 w0 =
        (⟨(a :: b :: rest).dropLast, hlen_dl⟩, ⟨[(b :: rest).getLast (by simp)], rfl⟩) := by
      apply Prod.ext <;> apply Subtype.ext
      · exact htk
      · exact hdr
    have hsp2 : splitWord 1 (m + 1) (Nat.add_comm (m + 1) 1 ▸ w0) =
        (⟨[a], rfl⟩, ⟨b :: rest, hlen_br⟩) := by
      have hval : (Nat.add_comm (m + 1) 1 ▸ w0).1 = a :: b :: rest := by
        have h : ∀ (n₁ n₂ : Nat) (e : n₁ = n₂) (x : Word A n₁), (e ▸ x).1 = x.1 := by
          intro n₁ n₂ e; subst e; intro x; rfl
        exact h _ _ _ w0
      apply Prod.ext <;> apply Subtype.ext
      · show (Nat.add_comm (m + 1) 1 ▸ w0).1.take 1 = [a]; rw [hval]; rfl
      · show (Nat.add_comm (m + 1) 1 ▸ w0).1.drop 1 = b :: rest; rw [hval]; rfl
    have ht1 : LinEq
        (Lin.lift (fun pr : Word A (m + 1) × Word A 1 =>
          Lin.single (⟨pr.1.1 ++ pr.2.1, by simp [pr.1.2, pr.2.2]⟩ : Word A ((m + 1) + 1)))
          (Lin.lift (fun pr => Lin.tprod (dynkinWord R A pr.1) (dynkinWord R A pr.2))
            (Lin.single (splitWord (m + 1) 1 w0))))
        (Lin.lift (fun x : Word A (m + 1) =>
          Lin.single (⟨x.1 ++ [(b :: rest).getLast (by simp)], by simp [x.2]⟩ : Word A ((m + 1) + 1)))
          (dynkinWord R A ⟨(a :: b :: rest).dropLast, hlen_dl⟩)) := by
      rw [hsp1]
      refine qA (qE _ (qB _ _)) ?_
      refine qA (qE _ (zD (qP _) (hdw1 _))) ?_
      exact hconcat_tprod _ _
    have ht2 : LinEq
        (Lin.lift (fun pr : Word A (m + 1) × Word A 1 =>
          Lin.single (⟨pr.1.1 ++ pr.2.1, by simp [pr.1.2, pr.2.2]⟩ : Word A ((m + 1) + 1)))
          (Lin.lift (fun pr => Lin.tprod (dynkinWord R A pr.1) (dynkinWord R A pr.2))
            (Lin.lift (twistWord R A) (Lin.single (splitWord 1 (m + 1) (Nat.add_comm (m + 1) 1 ▸ w0))))))
        (Lin.smul (R.ofInt (koszulSign (A.deg a) (wordDeg A (b :: rest))))
          (Lin.lift (fun x : Word A (m + 1) =>
            Lin.single (⟨x.1 ++ [a], by simp [x.2]⟩ : Word A ((m + 1) + 1)))
            (dynkinWord R A ⟨b :: rest, hlen_br⟩))) := by
      rw [hsp2]
      refine qA (qE _ (qE _ (qB _ _))) ?_
      simp only [twistWord, wordDeg, Int.add_zero]
      refine qA (qE _ (qN _ _ _)) ?_
      refine qA (qN _ _ _) ?_
      apply qG
      refine qA (qE _ (qB _ _)) ?_
      refine qA (qE _ (zD (qP _) (hdw1 _))) ?_
      exact hconcat_tprod _ _
    refine qA (qy ht1 ht2) ?_
    intro z
    rw [qi, qJ, qo w0 z]
    simp only [w0, dynkinList, qi, qJ]
    have hlift_app : ∀ (u : Word A (m + 1)) (c : A.Idx),
        Lin.coeff (Lin.lift (fun x : Word A (m + 1) =>
          Lin.single (⟨x.1 ++ [c], by simp [x.2]⟩ : Word A ((m + 1) + 1)))
          (dynkinWord R A u)) z =
        Lin.coeff (Lin.lift (fun v => Lin.single (v ++ [c])) (dynkinList R A u.1)) z.1 := by
      intro u c
      have h1 : LinEq (dynkinWord R A u) (qa R A (m + 1) (dynkinList R A u.1)) := by
        intro x; rw [qZ, qo]
      rw [qE _ h1 z]
      have h2 : LinEq
          (Lin.lift (fun x : Word A (m + 1) =>
            Lin.single (⟨x.1 ++ [c], by simp [x.2]⟩ : Word A ((m + 1) + 1)))
            (qa R A (m + 1) (dynkinList R A u.1)))
          (qa R A ((m + 1) + 1)
            (Lin.lift (fun v => Lin.single (v ++ [c])) (dynkinList R A u.1))) := by
        unfold qa
        refine qA (qC _ _ _) ?_
        refine qD (qA (qC _ _ _) ?_)
        refine qK (fun v => v.length ≠ m + 1) (dynkinList R A u.1)
          (fun v hv => dynkinList_length_zero u.1 v (by rw [u.2]; exact hv)) ?_
        intro v hv
        have hlv : v.length = m + 1 := Classical.byContradiction hv
        rw [dif_pos hlv]
        refine qA (qB _ _) ?_
        refine qD (qA (qB _ _) ?_)
        have hlv2 : (v ++ [c]).length = (m + 1) + 1 := by simp [hlv]
        rw [dif_pos hlv2]
        exact qP _
      rw [h2 z, qZ]
    rw [hlift_app ⟨(a :: b :: rest).dropLast, hlen_dl⟩ _,
        hlift_app ⟨b :: rest, hlen_br⟩ _]

/-- Uniqueness of the cofree extension: any LieCoalgHom G lifting f equals qLie (cofreeExtRaw fRaw). -/
private lemma cofreeExt_unique {R : QAlg.{u}} {C : GradedLieCoalg.{u, v} R}
    {A : GradedBasis.{w}} (f : GradedLinHom R C A) (fRaw : C.basis.Idx → Lin R A.Idx)
    (hfRaw : ∀ x, f.map x = mkFree (fRaw x))
    (G : LieCoalgHom R C A) (hproj : IsProj1 G f) :
    ∀ n (hn : 1 ≤ n) (x : C.basis.Idx), G.comp n hn x = qLie (cofreeExtRaw fRaw n hn x) := by
  have hdeg_fRaw : ∀ x a, Lin.coeff (fRaw x) a ≠ R.zero → A.deg a = C.basis.deg x := by
    intro x a ha
    rcases f.deg_preserving x with ⟨v, hv, hdv⟩
    have heq : LinEq v (fRaw x) := mkFree_exact (hv.symm.trans (hfRaw x))
    exact hdv a (by rw [heq a]; exact ha)
  have hwt1 : ∀ y, G.comp 1 (Nat.le_refl 1) y = qLie (cofreeExtRaw fRaw 1 (Nat.le_refl 1) y) := by
    intro y
    rw [hproj y (fRaw y) (hfRaw y)]
    apply zB
    simp only [cofreeExtRaw]
    have hinv1 : R.invNat 1 (Nat.succ_ne_zero 0) = R.one := by
      have h := zG R 1 (Nat.succ_ne_zero 0)
      have h1 : R.ofNat 1 = R.one := by simp [QAlg.ofNat, R.zero_add]
      rw [h1, R.one_mul] at h; exact h
    rw [hinv1]
    refine qD (qA (zQ _) ?_)
    refine qA (qV fRaw 0 y) ?_
    simp only [iterDeltaRaw]
    refine qA (qE _ (qB _ _)) ?_
    simp only [qI]
    refine qA (qC _ _ _) ?_
    apply qH; intro a
    refine qA (qC _ _ _) ?_
    refine qA (qB _ _) ?_
    exact qB _ _
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    cases k with
    | zero => intro _ x; exact hwt1 x
    | succ m =>
      intro hn x
      rcases G.deg_preserving ((m + 1) + 1) hn x with ⟨v, hv, _⟩
      rw [hv]
      have hhom := G.cobracket_hom (m + 1) 1 (by omega) (Nat.le_refl 1) x v
        (fun y => cofreeExtRaw fRaw (m + 1) (by omega) y)
        (fun y => cofreeExtRaw fRaw 1 (Nat.le_refl 1) y)
        hv (fun y => ih (by omega) y) hwt1
      have hd2 := qLie2_imp_dynkin2_eq hhom
      let cat : Word A (m + 1) × Word A 1 → Lin R (Word A ((m + 1) + 1)) :=
        fun pr => Lin.single ⟨pr.1.1 ++ pr.2.1, by simp [pr.1.2, pr.2.2]⟩
      have hcat_eq := qE cat hd2
      have hlhs : LinEq (Lin.lift cat (qd R A (m + 1) 1 (lieCobracketLin R A (m + 1) 1 v)))
          (dynkinLin R A ((m + 1) + 1) v) := concat_dynkin2_lieCobracket m v
      have hrhs : LinEq
          (Lin.lift cat (qd R A (m + 1) 1
            (Lin.lift (fun pr => Lin.tprod (cofreeExtRaw fRaw (m + 1) (by omega) pr.1)
                                           (cofreeExtRaw fRaw 1 (Nat.le_refl 1) pr.2))
              (C.cobracket x))))
          (Lin.lift (mapWordTensor fRaw ((m + 1) + 1)) (iterDelta C (m + 1) x)) := by
        have hd_one : ∀ (k : Nat) (y : C.basis.Idx),
            LinEq (dynkinLin R A (k + 1) (cofreeExtRaw fRaw (k + 1) (by omega) y))
                  (qa R A (k + 1)
                    (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket k y))) := by
          intro k y
          simp only [cofreeExtRaw]
          refine qA (qN _ _ _) ?_
          refine qA (qG _
            (qE _ (qV fRaw k y))) ?_
          have hsupp : ∀ l, l.length ≠ k + 1 →
              Lin.coeff (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket k y)) l = R.zero := by
            intro l hl
            apply qS; intro u hu
            have hlu : u.length = k + 1 :=
              Classical.byContradiction (fun h => hu (qg C k y u h))
            exact qe fRaw u l (by rw [hlu]; exact hl)
          refine qA (qG _ (zg (k + 1) _ hsupp)) ?_
          have hnat : LinEq
              (Lin.lift (dynkinList R A) (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket k y)))
              (Lin.smul (R.ofNat (k + 1))
                (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket k y))) := by
            refine qA (qC _ _ _) ?_
            refine qA (qH (zm hdeg_fRaw) _) ?_
            refine qA (qD (qC _ _ _)) ?_
            refine qA (qE _ (dynkin_iDelta C k y)) ?_
            exact qN _ _ _
          refine qA (qG _ (qE _ hnat)) ?_
          refine qA (qG _ (qN _ _ _)) ?_
          refine qA (qp _ _ _) ?_
          rw [R.mul_comm, zG R (k + 1) (Nat.succ_ne_zero k)]
          exact zQ _
        refine qA ?_ (qD (qV fRaw (m + 1) x))
        unfold qd
        refine qA (qC _ _ _) ?_
        refine qA (qC _ _ _) ?_
        simp only [iterDeltaRaw]
        refine qD (qA (qE _ (qC _ _ _)) ?_)
        refine qA (qC _ _ _) ?_
        apply qH; intro pr
        refine qD (qA (qD (qC _ _ _)) ?_)
        refine qA (qE cat (zx _ _)) ?_
        refine qA (qE cat (zD (hd_one m pr.1) (hd_one 0 pr.2))) ?_
        have hcat_tprod_tw : ∀ (U V : Lin R (List A.Idx)),
            (∀ l, l.length ≠ m + 1 → Lin.coeff U l = R.zero) →
            (∀ l, l.length ≠ 1 → Lin.coeff V l = R.zero) →
            LinEq (Lin.lift cat (Lin.tprod (qa R A (m + 1) U) (qa R A 1 V)))
                  (qa R A ((m + 1) + 1)
                    (Lin.lift (fun u => Lin.lift (fun w => Lin.single (u ++ w)) V) U)) := by
          intro U V hU hV
          change LinEq (Lin.lift cat (Lin.lift (fun x => Lin.lift (fun y => Lin.single (x, y))
            (qa R A 1 V)) (qa R A (m + 1) U))) _
          unfold qa
          refine qA (qC _ _ _) ?_
          refine qA (qC _ _ _) ?_
          refine qD (qA (qC _ _ _) ?_)
          refine qK (fun u => u.length ≠ m + 1) U hU ?_
          intro u hu
          have hlu : u.length = m + 1 := Classical.byContradiction hu
          rw [dif_pos hlu]
          refine qD (qA (qB _ _) ?_)
          refine qA (qC _ _ _) ?_
          refine qA (qC _ _ _) ?_
          refine qD (qA (qC _ _ _) ?_)
          refine qK (fun w => w.length ≠ 1) V hV ?_
          intro w hw
          have hlw : w.length = 1 := Classical.byContradiction hw
          rw [dif_pos hlw]
          refine qD (qA (qB _ _) ?_)
          refine qA (qB _ _) ?_
          refine qD (qA (qB _ _) ?_)
          have hluw : (u ++ w).length = (m + 1) + 1 := by simp [hlu, hlw]
          rw [dif_pos hluw]
          exact qP _
        have hU : ∀ l, l.length ≠ m + 1 →
            Lin.coeff (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket m pr.1)) l = R.zero := by
          intro l hl; apply qS; intro u hu
          have hlu : u.length = m + 1 := Classical.byContradiction (fun h => hu (qg C m pr.1 u h))
          exact qe fRaw u l (by rw [hlu]; exact hl)
        have hV : ∀ l, l.length ≠ 1 →
            Lin.coeff (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket 0 pr.2)) l = R.zero := by
          intro l hl; apply qS; intro u hu
          have hlu : u.length = 1 := Classical.byContradiction (fun h => hu (qg C 0 pr.2 u h))
          exact qe fRaw u l (by rw [hlu]; exact hl)
        refine qA (hcat_tprod_tw _ _ hU hV) ?_
        apply qE
        refine qA (qC _ _ _) ?_
        refine qD (qA (qC _ _ _) ?_)
        apply qH; intro u
        refine qA (qB _ _) ?_
        refine qA (zY fRaw u [pr.2]) ?_
        apply qH; intro w₁
        simp only [iterDeltaRaw]
        exact qD (qE _ (qB _ _))
      have hdyn_eq : LinEq (dynkinLin R A ((m + 1) + 1) v)
          (Lin.lift (mapWordTensor fRaw ((m + 1) + 1)) (iterDelta C (m + 1) x)) :=
        qA (qD hlhs) (qA hcat_eq hrhs)
      have hq : qLie (Lin.smul (R.invNat ((m + 1) + 1) (Nat.succ_ne_zero (m + 1)))
                       (dynkinLin R A ((m + 1) + 1) v)) = qLie v := by
        have hsm : qLie (Lin.smul (R.invNat ((m + 1) + 1) (Nat.succ_ne_zero (m + 1)))
                          (dynkinLin R A ((m + 1) + 1) v)) =
                   qLie (Lin.smul (R.invNat ((m + 1) + 1) (Nat.succ_ne_zero (m + 1)))
                          (Lin.smul (R.ofNat ((m + 1) + 1)) v)) := by
          apply zT
          refine InShuffleIdeal.of_linEq (qD ?_)
            (InShuffleIdeal.smul (R.invNat ((m + 1) + 1) (Nat.succ_ne_zero (m + 1))) (zI (by omega) v))
          intro w; simp only [qi, qJ]; rw [R.left_distrib, zC]
        rw [hsm]
        apply zB
        refine qA (qp _ _ _) ?_
        rw [R.mul_comm, zG R ((m + 1) + 1) (Nat.succ_ne_zero (m + 1))]
        exact zQ v
      rw [← hq]
      simp only [cofreeExtRaw]
      exact zB (qG _ hdyn_eq)

private lemma lieCoalgHom_ext {R : QAlg.{u}} {C : GradedLieCoalg.{u, v} R}
    {A : GradedBasis.{w}} {F G : LieCoalgHom R C A}
    (h : ∀ n hn x, F.comp n hn x = G.comp n hn x) : F = G := by
  cases F; cases G
  congr
  funext n hn x
  exact h n hn x

private lemma gradedLinHom_ext {R : QAlg.{u}} {C : GradedLieCoalg.{u, v} R}
    {A : GradedBasis.{w}} {f g : GradedLinHom R C A}
    (h : ∀ x, f.map x = g.map x) : f = g := by
  cases f; cases g
  congr
  funext x
  exact h x

/-- Pillar 3 (Question 2 of MO 187327 — Cofreeness Universal Property). -/
private theorem pillar3 : CofreeUniversalPropertyTheorem.{u, v} := by
  intro R C A
  let toA1 : Lin R (Word A 1) → Lin R A.Idx :=
    Lin.lift (fun w : Word A 1 => match w.1 with | [a] => Lin.single a | _ => Lin.zero)
  let fromA1 : Lin R A.Idx → Lin R (Word A 1) :=
    Lin.lift (fun a => Lin.single ⟨[a], rfl⟩)
  have hto_from : ∀ v : Lin R A.Idx, LinEq (toA1 (fromA1 v)) v := by
    intro v
    unfold toA1 fromA1
    refine qA (qC _ _ _) ?_
    refine qA (qH (fun a => qB _ _) v) ?_
    exact zZ v
  have hfrom_to : ∀ u : Lin R (Word A 1), LinEq (fromA1 (toA1 u)) u := by
    intro u
    unfold toA1 fromA1
    refine qA (qC _ _ _) ?_
    refine qA ?_ (zZ u)
    apply qH; intro w
    rcases w with ⟨l, hl⟩
    rcases l with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hl
    exact qB _ _
  have hdyn1 : ∀ u : Lin R (Word A 1), LinEq (dynkinLin R A 1 u) u := by
    intro u
    unfold dynkinLin
    refine qA ?_ (zZ u)
    apply qH; intro w
    rcases w with ⟨l, hl⟩
    rcases l with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hl
    intro z
    rw [qo]
    simp only [dynkinList, qM]
    by_cases h : (⟨[a], rfl⟩ : Word A 1) = z
    · subst h; simp
    · have hne : [a] ≠ z.1 := fun heq => h (Subtype.ext heq)
      simp [h, hne]
  let toFun : LieCoalgHom R C A → GradedLinHom R C A := fun F =>
    { map := fun x =>
        Quot.lift (fun u => mkFree (toA1 u))
          (fun u₁ u₂ hu => by
            apply Quot.sound
            have hq : qLie u₁ = qLie u₂ := Quot.sound hu
            have hd := zX hq
            have hu12 : LinEq u₁ u₂ := qA (qD (hdyn1 u₁)) (qA hd (hdyn1 u₂))
            exact qE _ hu12)
          (F.comp 1 (Nat.le_refl 1) x)
      deg_preserving := fun x => by
        rcases F.deg_preserving 1 (Nat.le_refl 1) x with ⟨v, hv, hdv⟩
        refine ⟨toA1 v, ?_, ?_⟩
        · show Quot.lift (fun u => mkFree (toA1 u)) _ (F.comp 1 (Nat.le_refl 1) x) = mkFree (toA1 v)
          rw [hv]; rfl
        intro a ha
        have hne : Lin.coeff v ⟨[a], rfl⟩ ≠ R.zero := by
          intro h0
          apply ha
          unfold toA1
          apply qS; intro w hw
          rcases w with ⟨l, hl⟩
          rcases l with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp at hl
          simp only [qM]
          by_cases hba : b = a
          · subst hba; exact absurd h0 hw
          · simp [hba]
        have hd := hdv ⟨[a], rfl⟩ hne
        simp only [wordDeg, Int.add_zero] at hd
        exact hd }
  have htoFun_proj : ∀ F : LieCoalgHom R C A, IsProj1 F (toFun F) := by
    intro F x v hv
    rcases F.deg_preserving 1 (Nat.le_refl 1) x with ⟨u, hu, _⟩
    dsimp only [toFun] at hv
    rw [hu] at hv ⊢
    have htv : LinEq (toA1 u) v := mkFree_exact hv
    apply zB
    exact qA (qD (hfrom_to u)) (qE _ htv)
  let invFun : GradedLinHom R C A → LieCoalgHom R C A := fun f =>
    let fRaw : C.basis.Idx → Lin R A.Idx := fun x => Classical.choose (f.deg_preserving x)
    have hfDeg : ∀ x a, Lin.coeff (fRaw x) a ≠ R.zero → A.deg a = C.basis.deg x := fun x =>
      (Classical.choose_spec (f.deg_preserving x)).2
    { comp := fun n hn x => qLie (cofreeExtRaw fRaw n hn x)
      locally_finite := fun x => by
        rcases C.conilpotent x with ⟨N, hN⟩
        refine ⟨N + 1, fun n hn hle => ?_⟩
        rcases n with _ | m
        · omega
        · show qLie (cofreeExtRaw fRaw (m + 1) hn x) = qLie Lin.zero
          apply zB
          simp only [cofreeExtRaw]
          refine qA (qG _ (qV fRaw m x)) ?_
          refine qA (qG _ (qE _ (qE _ (hN m (by omega))))) ?_
          refine qA (qG _ (qE _ (qn _))) ?_
          refine qA (qG _ (qn _)) ?_
          exact zr _
      deg_preserving := fun n hn x => by
        rcases n with _ | m
        · omega
        · refine ⟨cofreeExtRaw fRaw (m + 1) hn x, rfl, ?_⟩
          intro w hw
          have heq : LinEq (cofreeExtRaw fRaw (m + 1) hn x)
              (Lin.smul (R.invNat (m + 1) (Nat.succ_ne_zero m))
                (qa R A (m + 1)
                  (Lin.lift (qI fRaw) (iterDeltaRaw R C.basis C.cobracket m x)))) :=
            qG _ (qV fRaw m x)
          rw [heq w, qJ, qZ] at hw
          exact Classical.byContradiction (fun hne => hw (by
            have h0 : Lin.coeff (Lin.lift (qI fRaw)
                (iterDeltaRaw R C.basis C.cobracket m x)) w.1 = R.zero := by
              apply qS; intro u hu
              have hdu : wordDeg C.basis u = C.basis.deg x :=
                Classical.byContradiction (fun h => hu (iDelta_deg_zero C m x u h))
              exact ze hfDeg u w.1 (by rw [hdu]; exact hne)
            rw [h0, qF]))
      cobracket_hom := fun p q hp hq x v up uq hv hup huq => by
        have hmain := cofreeExtRaw_cobracket_hom fRaw hfDeg p q hp hq x
        rcases pillar1 R A with ⟨_, δbar, hδ, _⟩
        have hlv : qLie2 (lieCobracketLin R A p q v) =
            qLie2 (lieCobracketLin R A p q (cofreeExtRaw fRaw (p + q) (by omega) x)) := by
          rw [← hδ p q hp hq v, ← hδ p q hp hq (cofreeExtRaw fRaw (p + q) (by omega) x), hv]
        rw [hlv, hmain]
        apply qLie2_eq_of_dynkin2_eq hp hq
        unfold qd
        refine qA (qC _ _ _) ?_
        refine qD (qA (qC _ _ _) ?_)
        apply qH; intro pr
        refine qA (zx _ _) ?_
        refine qD (qA (zx _ _) ?_)
        exact zD (zX (hup pr.1)) (zX (huq pr.2)) }
  have hinv_formula : ∀ (f : GradedLinHom R C A) (fRaw : C.basis.Idx → Lin R A.Idx),
      (∀ x, f.map x = mkFree (fRaw x)) →
      ∀ n (hn : 1 ≤ n) x, (invFun f).comp n hn x = qLie (cofreeExtRaw fRaw n hn x) := by
    intro f fRaw hfRaw n hn x
    apply zB
    apply cofreeExtRaw_congr
    intro y
    have hy1 := (Classical.choose_spec (f.deg_preserving y)).1
    exact mkFree_exact (hy1.symm.trans (hfRaw y))
  have hleft : ∀ F : LieCoalgHom R C A, invFun (toFun F) = F := by
    intro F
    apply lieCoalgHom_ext
    intro n hn x
    let fRaw : C.basis.Idx → Lin R A.Idx := fun y => Classical.choose ((toFun F).deg_preserving y)
    have hfRaw : ∀ y, (toFun F).map y = mkFree (fRaw y) := fun y =>
      (Classical.choose_spec ((toFun F).deg_preserving y)).1
    rw [hinv_formula (toFun F) fRaw hfRaw n hn x]
    exact (cofreeExt_unique (toFun F) fRaw hfRaw F (htoFun_proj F) n hn x).symm
  have hright : ∀ f : GradedLinHom R C A, toFun (invFun f) = f := by
    intro f
    apply gradedLinHom_ext
    intro x
    let fRaw : C.basis.Idx → Lin R A.Idx := fun y => Classical.choose (f.deg_preserving y)
    have hfRaw : ∀ y, f.map y = mkFree (fRaw y) := fun y =>
      (Classical.choose_spec (f.deg_preserving y)).1
    rw [hfRaw x]
    dsimp only [toFun]
    have hcomp1 : (invFun f).comp 1 (Nat.le_refl 1) x = qLie (fromA1 (fRaw x)) := by
      rw [hinv_formula f fRaw hfRaw 1 (Nat.le_refl 1) x]
      apply zB
      simp only [cofreeExtRaw]
      have hinv1 : R.invNat 1 (Nat.succ_ne_zero 0) = R.one := by
        have h := zG R 1 (Nat.succ_ne_zero 0)
        have h1 : R.ofNat 1 = R.one := by simp [QAlg.ofNat, R.zero_add]
        rw [h1, R.one_mul] at h; exact h
      rw [hinv1]
      refine qA (zQ _) ?_
      refine qA (qV fRaw 0 x) ?_
      simp only [iterDeltaRaw]
      refine qA (qE _ (qB _ _)) ?_
      simp only [qI]
      unfold fromA1
      refine qA (qC _ _ _) ?_
      apply qH; intro a
      refine qA (qC _ _ _) ?_
      refine qA (qB _ _) ?_
      exact qB _ _
    rw [hcomp1]
    exact Quot.sound (hto_from (fRaw x))
  exact ⟨⟨toFun, invFun, hleft, hright⟩, htoFun_proj, hinv_formula,
    fun f fRaw hfRaw G hG => cofreeExt_unique f fRaw hfRaw G hG⟩

/-! ## Section 5: Concrete Non-Degenerate Positive and Contrast Witnesses (Pillar 4) -/

local instance : DecidableEq ratQAlg.Carrier := inferInstanceAs (DecidableEq Rat)

private lemma qLie_eq_of_dynkin_eq {R : QAlg.{u}} {A : GradedBasis.{v}} {n : Nat}
    (hn : 1 ≤ n) {u v : Lin R (Word A n)}
    (h : LinEq (dynkinLin R A n u) (dynkinLin R A n v)) :
    qLie u = qLie v := by
  have hn0 : n ≠ 0 := by omega
  have h1 : qLie (Lin.smul (R.invNat n hn0) (dynkinLin R A n u)) = qLie u := by
    have hsm : qLie (Lin.smul (R.invNat n hn0) (dynkinLin R A n u)) =
        qLie (Lin.smul (R.invNat n hn0) (Lin.smul (R.ofNat n) u)) := by
      apply zT
      refine InShuffleIdeal.of_linEq (qD ?_)
        (InShuffleIdeal.smul (R.invNat n hn0) (zI hn u))
      intro w; simp only [qi, qJ]; rw [R.left_distrib, zC]
    rw [hsm]
    apply zB
    refine qA (qp _ _ _) ?_
    rw [R.mul_comm, zG R n hn0]
    exact zQ u
  have h2 : qLie (Lin.smul (R.invNat n hn0) (dynkinLin R A n v)) = qLie v := by
    have hsm : qLie (Lin.smul (R.invNat n hn0) (dynkinLin R A n v)) =
        qLie (Lin.smul (R.invNat n hn0) (Lin.smul (R.ofNat n) v)) := by
      apply zT
      refine InShuffleIdeal.of_linEq (qD ?_)
        (InShuffleIdeal.smul (R.invNat n hn0) (zI hn v))
      intro w; simp only [qi, qJ]; rw [R.left_distrib, zC]
    rw [hsm]
    apply zB
    refine qA (qp _ _ _) ?_
    rw [R.mul_comm, zG R n hn0]
    exact zQ v
  rw [← h1, ← h2]
  exact zB (qG _ h)

private lemma filiform_hdeg : ∀ x a b, Lin.coeff (filiformCobracket x) (a, b) ≠ ratQAlg.zero →
    filiformBasis.deg a + filiformBasis.deg b = filiformBasis.deg x :=
  fun _ _ _ _ => rfl

private lemma filiform_hanti : ∀ x,
    LinEq
      (Lin.lift (fun p => Lin.smul (ratQAlg.ofInt (koszulSign (filiformBasis.deg p.1) (filiformBasis.deg p.2)))
        (Lin.single (p.2, p.1))) (filiformCobracket x))
      (Lin.neg (filiformCobracket x)) := by
  intro x p
  have hall : ∀ (x a b : Fin 4),
      Lin.coeff
        (Lin.lift (fun p => Lin.smul (ratQAlg.ofInt (koszulSign (filiformBasis.deg p.1) (filiformBasis.deg p.2)))
          (Lin.single (p.2, p.1))) (filiformCobracket x)) (a, b) =
      Lin.coeff (Lin.neg (filiformCobracket x)) (a, b) := by
    decide +kernel
  exact hall x p.1 p.2

private lemma filiform_hjac : ∀ x,
    let d2 := Lin.lift (fun p => Lin.lift (fun q => Lin.single (q.1, (q.2, p.2)))
      (filiformCobracket p.1)) (filiformCobracket x)
    let cyc := Lin.lift (fun t : Fin 4 × Fin 4 × Fin 4 =>
      Lin.smul (ratQAlg.ofInt (koszulSign (filiformBasis.deg t.1) (filiformBasis.deg t.2.1 + filiformBasis.deg t.2.2)))
        (Lin.single (t.2.1, (t.2.2, t.1))))
    LinEq (Lin.add d2 (Lin.add (cyc d2) (cyc (cyc d2)))) Lin.zero := by
  intro x
  dsimp only
  intro z
  have hall : ∀ (x a b c : Fin 4),
      let d2 := Lin.lift (fun p => Lin.lift (fun q => Lin.single (q.1, (q.2, p.2)))
        (filiformCobracket p.1)) (filiformCobracket x)
      let cyc := Lin.lift (fun t : Fin 4 × Fin 4 × Fin 4 =>
        Lin.smul (ratQAlg.ofInt (koszulSign (filiformBasis.deg t.1) (filiformBasis.deg t.2.1 + filiformBasis.deg t.2.2)))
          (Lin.single (t.2.1, (t.2.2, t.1))))
      Lin.coeff (Lin.add d2 (Lin.add (cyc d2) (cyc (cyc d2)))) (a, (b, c)) =
      Lin.coeff (R := ratQAlg) Lin.zero (a, (b, c)) := by
    decide +kernel
  exact hall x z.1 z.2.1 z.2.2

private lemma filiform_iterDelta_3_zero : ∀ x : Fin 4,
    LinEq (iterDeltaRaw ratQAlg filiformBasis filiformCobracket 3 x) Lin.zero := by
  intro x
  have hnil : ∀ y : Fin 4, iterDeltaRaw ratQAlg filiformBasis filiformCobracket 3 y = [] := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  rw [hnil x]
  exact qP _

private lemma filiform_hconil : ∀ x, ∃ N : Nat, ∀ n ≥ N,
    LinEq (iterDeltaRaw ratQAlg filiformBasis filiformCobracket n x) Lin.zero := by
  intro x
  refine ⟨3, fun n hn => ?_⟩
  have hmain : ∀ k (y : Fin 4),
      LinEq (iterDeltaRaw ratQAlg filiformBasis filiformCobracket (3 + k) y) Lin.zero := by
    intro k
    induction k with
    | zero => exact filiform_iterDelta_3_zero
    | succ m ih =>
      intro y
      have hadd : 3 + (m + 1) = (3 + m) + 1 := by omega
      rw [hadd]
      simp only [iterDeltaRaw]
      refine qA (qH (fun (pr : Fin 4 × Fin 4) =>
        qA (qE _ (ih pr.1)) (qn _)) _) ?_
      exact linEq_lift_zero_fn _
  have hnk : n = 3 + (n - 3) := by omega
  rw [hnk]
  exact hmain (n - 3) x

private def qt : GradedLieCoalg.{0, 0} ratQAlg :=
  ⟨filiformBasis, filiformCobracket, filiform_hdeg, filiform_hanti, filiform_hjac, filiform_hconil⟩

private lemma shList_single_single {R : QAlg.{u}} {A : GradedBasis.{v}} (a b : A.Idx) :
    shList R A [a] [b] =
      Lin.add (Lin.lift (fun w => Lin.single (a :: w)) (Lin.single [b]))
        (Lin.smul (R.ofInt (koszulSign (A.deg b) (wordDeg A [a])))
          (Lin.lift (fun w => Lin.single (b :: w)) (Lin.single [a]))) := by
  rw [zL, qq, qf]

private theorem pillar4 : ConcreteLieCoalgWitnesses := by
  dsimp only [ConcreteLieCoalgWitnesses]
  let wx : Word even2Basis 1 := ⟨[false], rfl⟩
  let wy : Word even2Basis 1 := ⟨[true], rfl⟩
  let wxy : Word even2Basis 2 := ⟨[false, true], rfl⟩
  let wxx : Word even2Basis 2 := ⟨[false, false], rfl⟩
  let wxxy : Word even2Basis 3 := ⟨[false, false, true], rfl⟩
  let wyyx : Word even2Basis 3 := ⟨[true, true, false], rfl⟩
  -- Witness 1a: [x (x) y] != 0
  have hw1a : qLie (R := ratQAlg) (Lin.single wxy) ≠ LieCoalgDeg.zero := by
    intro h
    have hd := zX h wxy
    have hne : Lin.coeff (dynkinLin ratQAlg even2Basis 2 (Lin.single wxy)) wxy ≠
               Lin.coeff (dynkinLin ratQAlg even2Basis 2 Lin.zero) wxy := by decide +kernel
    exact hne hd
  -- Witness 1b: [x (x) x] = 0
  have hw1b : qLie (R := ratQAlg) (Lin.single wxx) = LieCoalgDeg.zero := by
    apply qLie_eq_of_dynkin_eq (by omega)
    intro w
    rcases w with ⟨l, hl⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at hl
    have hall : ∀ a b : Bool,
        Lin.coeff (dynkinLin ratQAlg even2Basis 2 (Lin.single (⟨[false, false], rfl⟩ : Word even2Basis 2))) ⟨[a, b], rfl⟩ =
        Lin.coeff (dynkinLin ratQAlg even2Basis 2 Lin.zero) ⟨[a, b], rfl⟩ := by decide +kernel
    exact hall a b
  -- Witness 1c: linear independence of wxxy and wyyx in weight 3
  have hw1c : ∀ a b : Rat,
      qLie (R := ratQAlg) (Lin.add (Lin.smul a (Lin.single wxxy)) (Lin.smul b (Lin.single wyyx))) =
        LieCoalgDeg.zero →
      a = 0 ∧ b = 0 := by
    intro a b h
    let ar : ratQAlg.Carrier := a
    let br : ratQAlg.Carrier := b
    have hd : LinEq (dynkinLin ratQAlg even2Basis 3
        (Lin.add (Lin.smul ar (Lin.single wxxy)) (Lin.smul br (Lin.single wyyx))))
        (dynkinLin ratQAlg even2Basis 3 Lin.zero) := zX h
    have heval : ∀ z : Word even2Basis 3,
        Lin.coeff (dynkinLin ratQAlg even2Basis 3
          (Lin.add (Lin.smul ar (Lin.single wxxy)) (Lin.smul br (Lin.single wyyx)))) z =
        ratQAlg.add
          (ratQAlg.mul ar (Lin.coeff (dynkinWord ratQAlg even2Basis wxxy) z))
          (ratQAlg.mul br (Lin.coeff (dynkinWord ratQAlg even2Basis wyyx) z)) := by
      intro z
      unfold dynkinLin
      rw [qX _ _ _ z, qQ,
          qN _ _ _ z, qJ, qB _ _ z,
          qN _ _ _ z, qJ, qB _ _ z]
    have h0z : ∀ z : Word even2Basis 3,
        Lin.coeff (dynkinLin ratQAlg even2Basis 3 Lin.zero) z = ratQAlg.zero := by
      intro z; unfold dynkinLin; rw [qn _ z]; rfl
    let wyxx : Word even2Basis 3 := ⟨[true, false, false], rfl⟩
    let wxyy : Word even2Basis 3 := ⟨[false, true, true], rfl⟩
    have h1 := hd wyxx
    rw [heval wyxx, h0z wyxx] at h1
    have hc11 : Lin.coeff (dynkinWord ratQAlg even2Basis wxxy) wyxx = ratQAlg.one := by decide +kernel
    have hc21 : Lin.coeff (dynkinWord ratQAlg even2Basis wyyx) wyxx = ratQAlg.zero := by decide +kernel
    rw [hc11, hc21, ratQAlg.mul_comm ar ratQAlg.one, ratQAlg.one_mul, qF,
        ratQAlg.add_comm ar ratQAlg.zero, ratQAlg.zero_add] at h1
    have h2 := hd wxyy
    rw [heval wxyy, h0z wxyy] at h2
    have hc12 : Lin.coeff (dynkinWord ratQAlg even2Basis wxxy) wxyy = ratQAlg.zero := by decide +kernel
    have hc22 : Lin.coeff (dynkinWord ratQAlg even2Basis wyyx) wxyy = ratQAlg.one := by decide +kernel
    rw [hc12, hc22, qF, ratQAlg.mul_comm br ratQAlg.one, ratQAlg.one_mul, ratQAlg.zero_add] at h2
    exact ⟨h1, h2⟩
  -- Witness 1d: nonzero cobracket in weight 3
  have hw1d : qLie2 (lieCobracketLin ratQAlg even2Basis 1 2 (Lin.single wxxy)) ≠ LieCoalgDeg2.zero := by
    intro h
    have hd := qLie2_imp_dynkin2_eq h (wx, wxy)
    have hne : Lin.coeff (qd ratQAlg even2Basis 1 2
                 (lieCobracketLin ratQAlg even2Basis 1 2 (Lin.single wxxy))) (wx, wxy) ≠
               Lin.coeff (qd ratQAlg even2Basis 1 2 Lin.zero) (wx, wxy) := by decide +kernel
    exact hne hd
  -- Witness 2: odd degree-1 generator [z (x) z] != 0
  have hw2 : qLie (R := ratQAlg) (Lin.single (⟨[(), ()], rfl⟩ : Word odd1Basis 2)) ≠ LieCoalgDeg.zero := by
    intro h
    let wzz : Word odd1Basis 2 := ⟨[(), ()], rfl⟩
    have hd := zX h wzz
    have hne : Lin.coeff (dynkinLin ratQAlg odd1Basis 2 (Lin.single wzz)) wzz ≠
               Lin.coeff (dynkinLin ratQAlg odd1Basis 2 Lin.zero) wzz := by decide +kernel
    exact hne hd
  -- Witness 3: filiform Lie coalgebra filiformCoalg + Contrast B
  have hw3a : qLie (cofreeExtRaw (C := qt) (A := even2Basis) filiformProj 2 (by decide) ⟨2, by decide⟩) =
      qLie (R := ratQAlg) (Lin.single wxy) := by
    apply qLie_eq_of_dynkin_eq (by omega)
    intro w
    rcases w with ⟨l, hl⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at hl
    have hall : ∀ a b : Bool,
        Lin.coeff (dynkinLin ratQAlg even2Basis 2
          (cofreeExtRaw (C := qt) (A := even2Basis) filiformProj 2 (by decide) ⟨2, by decide⟩)) ⟨[a, b], rfl⟩ =
        Lin.coeff (dynkinLin ratQAlg even2Basis 2 (Lin.single (⟨[false, true], rfl⟩ : Word even2Basis 2))) ⟨[a, b], rfl⟩ := by
      decide +kernel
    exact hall a b
  have hw3b : qLie (cofreeExtRaw (C := qt) (A := even2Basis) filiformProj 2 (by decide) ⟨2, by decide⟩) ≠
      LieCoalgDeg.zero := by
    rw [hw3a]; exact hw1a
  have hw3c : qLie (cofreeExtRaw (C := qt) (A := even2Basis) filiformProj 3 (by decide) ⟨3, by decide⟩) ≠
      LieCoalgDeg.zero := by
    intro h
    let wyxx : Word even2Basis 3 := ⟨[true, false, false], rfl⟩
    have hd := zX h wyxx
    have hne : Lin.coeff (dynkinLin ratQAlg even2Basis 3
                 (cofreeExtRaw (C := qt) (A := even2Basis) filiformProj 3 (by decide) ⟨3, by decide⟩)) wyxx ≠
               Lin.coeff (dynkinLin ratQAlg even2Basis 3 Lin.zero) wyxx := by decide +kernel
    exact hne hd
  have hw3d :
      qLie2 (lieCobracketLin ratQAlg even2Basis 1 1
        (Lin.lift (mapWordTensor (C := qt) (A := even2Basis) filiformProj 2)
          (iterDelta qt 1 ⟨2, by decide⟩))) ≠
      qLie2 (Lin.lift (fun pair =>
        Lin.tprod
          (Lin.lift (mapWordTensor (C := qt) (A := even2Basis) filiformProj 1) (iterDelta qt 0 pair.1))
          (Lin.lift (mapWordTensor (C := qt) (A := even2Basis) filiformProj 1) (iterDelta qt 0 pair.2)))
        (qt.cobracket ⟨2, by decide⟩)) := by
    intro h
    have hd := qLie2_imp_dynkin2_eq h (wx, wy)
    have hne : Lin.coeff (qd ratQAlg even2Basis 1 1
                 (lieCobracketLin ratQAlg even2Basis 1 1
                   (Lin.lift (mapWordTensor (C := qt) (A := even2Basis) filiformProj 2)
                     (iterDelta qt 1 ⟨2, by decide⟩)))) (wx, wy) ≠
               Lin.coeff (qd ratQAlg even2Basis 1 1
                 (Lin.lift (fun pair =>
                   Lin.tprod
                     (Lin.lift (mapWordTensor (C := qt) (A := even2Basis) filiformProj 1) (iterDelta qt 0 pair.1))
                     (Lin.lift (mapWordTensor (C := qt) (A := even2Basis) filiformProj 1) (iterDelta qt 0 pair.2)))
                   (qt.cobracket ⟨2, by decide⟩))) (wx, wy) := by decide +kernel
    exact hne hd
  -- Witness 4: Contrast A (raw deconcatenation fails anti-symmetry and fails to preserve I_sh)
  have hw4a : ¬ LinEq (deconcatLin ratQAlg even2Basis 1 1 (Lin.single wxy))
      (Lin.neg (twistLin ratQAlg even2Basis (deconcatLin ratQAlg even2Basis 1 1 (Lin.single wxy)))) := by
    intro h
    have hxy := h (wx, wy)
    have hne : Lin.coeff (deconcatLin ratQAlg even2Basis 1 1 (Lin.single wxy)) (wx, wy) ≠
               Lin.coeff (Lin.neg (twistLin ratQAlg even2Basis (deconcatLin ratQAlg even2Basis 1 1 (Lin.single wxy)))) (wx, wy) := by
      decide +kernel
    exact hne hxy
  have hw4b : qLie2 (deconcatLin ratQAlg even2Basis 1 1 (shWord ratQAlg even2Basis wx wy)) ≠
      LieCoalgDeg2.zero := by
    intro h
    have hsh : LinEq (shWord ratQAlg even2Basis wx wy)
        (Lin.add (Lin.single wxy) (Lin.single (⟨[true, false], rfl⟩ : Word even2Basis 2))) := by
      have hsh_eq : shWord ratQAlg even2Basis wx wy =
          Lin.lift (fun (l : List even2Basis.Idx) =>
            if h : l.length = 1 + 1 then Lin.single (R := ratQAlg) (⟨l, h⟩ : Word even2Basis (1 + 1)) else Lin.zero)
            (Lin.add (Lin.lift (fun w => Lin.single (false :: w)) (Lin.single [true]))
              (Lin.smul (ratQAlg.ofInt (koszulSign (even2Basis.deg true) (wordDeg even2Basis [false])))
                (Lin.lift (fun w => Lin.single (true :: w)) (Lin.single [false])))) :=
        congrArg
          (Lin.lift (fun (l : List even2Basis.Idx) =>
            if h : l.length = 1 + 1 then Lin.single (R := ratQAlg) (⟨l, h⟩ : Word even2Basis (1 + 1)) else Lin.zero))
          (shList_single_single (R := ratQAlg) (A := even2Basis) false true)
      rw [hsh_eq]
      intro w
      rcases w with ⟨l, hl⟩
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at hl
      have hall : ∀ a b : Bool,
          Lin.coeff
            (Lin.lift (fun (l : List even2Basis.Idx) =>
              if h : l.length = 1 + 1 then Lin.single (R := ratQAlg) (⟨l, h⟩ : Word even2Basis (1 + 1)) else Lin.zero)
              (Lin.add (Lin.lift (fun w => Lin.single (false :: w)) (Lin.single [true]))
                (Lin.smul (ratQAlg.ofInt (koszulSign (even2Basis.deg true) (wordDeg even2Basis [false])))
                  (Lin.lift (fun w => Lin.single (true :: w)) (Lin.single [false])))))
            (⟨[a, b], rfl⟩ : Word even2Basis 2) =
          Lin.coeff (R := ratQAlg)
            (Lin.add (Lin.single (⟨[false, true], rfl⟩ : Word even2Basis 2))
              (Lin.single (⟨[true, false], rfl⟩ : Word even2Basis 2)))
            (⟨[a, b], rfl⟩ : Word even2Basis 2) := by decide +kernel
      exact hall a b
    have hd := qLie2_imp_dynkin2_eq h (wx, wy)
    have hd_eq : Lin.coeff (qd ratQAlg even2Basis 1 1
                   (deconcatLin ratQAlg even2Basis 1 1 (shWord ratQAlg even2Basis wx wy))) (wx, wy) =
                 Lin.coeff (qd ratQAlg even2Basis 1 1
                   (deconcatLin ratQAlg even2Basis 1 1
                     (Lin.add (Lin.single wxy) (Lin.single (⟨[true, false], rfl⟩ : Word even2Basis 2))))) (wx, wy) :=
      qE _ (qE _ hsh) (wx, wy)
    rw [hd_eq] at hd
    have hne : Lin.coeff (qd ratQAlg even2Basis 1 1
                 (deconcatLin ratQAlg even2Basis 1 1
                   (Lin.add (Lin.single wxy) (Lin.single (⟨[true, false], rfl⟩ : Word even2Basis 2))))) (wx, wy) ≠
               Lin.coeff (qd ratQAlg even2Basis 1 1 Lin.zero) (wx, wy) := by decide +kernel
    exact hne hd
  exact ⟨hw1a, hw1b, hw1c, hw1d, hw2, ⟨filiform_hdeg, filiform_hanti, filiform_hjac, filiform_hconil, hw3a, hw3b, hw3c, hw3d⟩, hw4a, hw4b⟩

end OMA.S_mo_187327

theorem OMA.solution : type_of% @OMA.S_mo_187327.main :=
  ⟨OMA.S_mo_187327.pillar1,
   OMA.S_mo_187327.pillar2,
   OMA.S_mo_187327.pillar3,
   OMA.S_mo_187327.pillar4⟩
