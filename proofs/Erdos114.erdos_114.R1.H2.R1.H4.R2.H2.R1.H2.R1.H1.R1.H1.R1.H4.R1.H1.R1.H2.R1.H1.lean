import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib

noncomputable section
def dP (m p : Int) : Dyadic := Dyadic.ofIntWithPrec m p
instance : LinearOrder Dyadic where
  le_refl := Std.IsPreorder.le_refl
  le_trans := Std.IsPreorder.le_trans
  le_antisymm := Std.IsPartialOrder.le_antisymm
  lt_iff_le_not_ge := Std.LawfulOrderLT.lt_iff
  le_total := Std.IsLinearOrder.le_total
  toDecidableLE := Dyadic.instDecidableLE
instance : AddCommGroup Dyadic where
  nsmul := (· * ·)
  zsmul := (· * ·)
  add_zero := Dyadic.add_zero
  zero_add := Dyadic.zero_add
  add_assoc := Dyadic.add_assoc
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel := Dyadic.neg_add_cancel
  add_comm := Dyadic.add_comm
  nsmul_zero := by grind
  nsmul_succ := by grind
  zsmul_zero' := by grind
  zsmul_succ' := by grind
  zsmul_neg' := by grind
namespace Dyadic
def step (prec : Int) : Dyadic := .ofOdd 1 prec (by decide)
theorem ofIntWithPrec_one (prec : Int) : ofIntWithPrec 1 prec = step prec := by
  simp [step, ofIntWithPrec, Int.trailingZeros_eq_zero_of_mod_eq (show 1 % 2 = 1 by decide)]
section Real
def toReal (d : Dyadic) : ℝ := d.toRat
@[simp]
lemma toReal_natCast (n : ℕ) : toReal (n : Dyadic) = (n : ℝ) := by simp [toReal]
@[simp]
lemma toReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    toReal (ofNat(n) : Dyadic) = (ofNat(n) : ℝ) := by
  rw [← Nat.cast_ofNat (R := Dyadic), ← Nat.cast_ofNat (R := ℝ)]
  exact toReal_natCast n
@[simp]
lemma toReal_intCast (z : ℤ) : toReal (z : Dyadic) = (z : ℝ) := by simp [toReal]
@[simp]
lemma toReal_add (a b : Dyadic) : toReal (a + b) = toReal a + toReal b := by simp [toReal]
@[simp]
lemma toReal_mul (a b : Dyadic) : toReal (a * b) = toReal a * toReal b := by simp [toReal]
@[simp]
lemma toReal_pow (a : Dyadic) (n : ℕ) : toReal (a ^ n) = toReal a ^ n := by
  simpa [toReal] using map_pow (Rat.castHom ℝ) a.toRat n
def toRealAddMonoidHom : Dyadic →+ ℝ where
  toFun := toReal
  map_zero' := by simp [toReal]
  map_add' := toReal_add
@[simp]
lemma toReal_le_toReal {a b : Dyadic} : toReal a ≤ toReal b ↔ a ≤ b := by simp [toReal]
@[simp]
lemma toReal_lt_toReal {a b : Dyadic} : toReal a < toReal b ↔ a < b := by simp [toReal]
def toRealOrderEmbedding : Dyadic ↪o ℝ :=
  OrderEmbedding.ofStrictMono toReal fun _ _ h ↦ toReal_lt_toReal.mpr h
end Real
end Dyadic
namespace Inclusion
class ToSet (Iα : Type*) (α : outParam Type*) where
    toSet : Iα → Set α
instance {Iα α : Type*} [ToSet Iα α] : Membership α Iα where
  mem s a := ToSet.toSet s a
lemma ToSet.mem_def {Iα α : Type*} [ToSet Iα α] (a : α) (s : Iα) :
    a ∈ s ↔ a ∈ ToSet.toSet s := Iff.rfl
lemma ToSet.mem_of_eq_of_mem {Iα α : Type*} [ToSet Iα α] {x y : α} {s : Iα}
    (hxy : x = y) (hy : y ∈ s) : x ∈ s := hxy ▸ hy
lemma ToSet.mem_of_mem_of_eq {Iα α : Type*} [ToSet Iα α] {x y : α} {s : Iα}
    (hxy : x = y) (hx : x ∈ s) : y ∈ s := hxy ▸ hx
class Univ (Iα α : Type*) [ToSet Iα α] where
    univ : Iα
    mem_univ (x : α) : x ∈ univ
class Refine (Iα α : Type*) [ToSet Iα α] where
    refine : Iα → Iα → Iα
    mem_refine {x : α} {s t : Iα} (hs : x ∈ s) (ht : x ∈ t) : x ∈ refine s t
class Coarsen (Iα α : Type*) [ToSet Iα α] where
    coarsen : Iα → Iα → Iα
    mem_coarsen_left {x : α} {s t : Iα} (hx : x ∈ s) : x ∈ coarsen s t
    mem_coarsen_right {x : α} {s t : Iα} (hx : x ∈ t) : x ∈ coarsen s t
universe u
structure Cover (Iα α : Type*) [ToSet Iα α] where
    coverMap {Iβ β : Type u} [ToSet Iβ β] [Coarsen Iβ β] (s : Iα) (F : Iα → Iβ) : Iβ
    mem_coverMap {Iβ β : Type u} [ToSet Iβ β] [Coarsen Iβ β] {s : Iα} {F : Iα → Iβ} {x : α} {y : β}
    (hx : x ∈ s) (hy : ∀ t, x ∈ t → y ∈ F t) : y ∈ coverMap s F
section IntervalBool
inductive IntervalBool
  | true
  | false
  | undetermined
def IntervalBool.toPropSet : IntervalBool → Set Prop
  | true => {True}
  | false => {False}
  | undetermined => {True, False}
instance : ToSet IntervalBool Prop := ⟨IntervalBool.toPropSet⟩
@[simp]
theorem IntervalBool.mem_true_iff {p : Prop} : p ∈ IntervalBool.true ↔ p := by
  simp [ToSet.mem_def, ToSet.toSet, IntervalBool.toPropSet]
@[simp]
theorem IntervalBool.mem_false_iff {p : Prop} : p ∈ IntervalBool.false ↔ ¬p := by
  simp [ToSet.mem_def, ToSet.toSet, IntervalBool.toPropSet]
theorem IntervalBool.mem_true {p : Prop} (hp : p) : p ∈ IntervalBool.true :=
  IntervalBool.mem_true_iff.mpr hp
theorem IntervalBool.mem_false {p : Prop} (hp : ¬p) : p ∈ IntervalBool.false :=
  IntervalBool.mem_false_iff.mpr hp
@[simp]
theorem IntervalBool.mem_undetermined (p : Prop) : p ∈ IntervalBool.undetermined := by
  simpa [ToSet.mem_def, ToSet.toSet, IntervalBool.toPropSet] using Classical.em p
def IntervalBool.not : IntervalBool → IntervalBool
  | .true => .false
  | .false => .true
  | .undetermined => .undetermined
theorem IntervalBool.not_mem {p : Prop} {a : IntervalBool}
    (hp : p ∈ a) : (¬p) ∈ a.not := by
  cases a <;> by_cases hp' : p <;> simp_all [IntervalBool.not]
def IntervalBool.and : IntervalBool → IntervalBool → IntervalBool
  | .true, .true => .true
  | .false, _ | _, .false => .false
  | _, _ => .undetermined
theorem IntervalBool.and_mem {p q : Prop} {a b : IntervalBool}
    (hp : p ∈ a) (hq : q ∈ b) : (p ∧ q) ∈ a.and b := by
  cases a <;> cases b <;> simp_all [IntervalBool.and]
def IntervalBool.or : IntervalBool → IntervalBool → IntervalBool
  | .true, _ | _, .true => .true
  | .false, .false => .false
  | _, _ => .undetermined
theorem IntervalBool.or_mem {p q : Prop} {a b : IntervalBool}
    (hp : p ∈ a) (hq : q ∈ b) : (p ∨ q) ∈ a.or b := by
  cases a <;> cases b <;> by_cases hp' : p <;> by_cases hq' : q <;>
    simp_all [IntervalBool.or]
theorem true_of_mem_intervalBool_true {p : Prop} (hp : p ∈ IntervalBool.true) : p :=
  IntervalBool.mem_true_iff.mp hp
theorem qr {p : Prop} {b : IntervalBool} (hp : p ∈ b)
    (hb : b = IntervalBool.true) : p :=
  true_of_mem_intervalBool_true (hb ▸ hp)
def IntervalBool.isTrue : IntervalBool → Bool
  | .true => Bool.true
  | .false | .undetermined => Bool.false
theorem IntervalBool.eq_true_of_isTrue_eq_true {b : IntervalBool}
    (h : b.isTrue = Bool.true) : b = .true := by
  cases b <;> simp_all [IntervalBool.isTrue]
def IntervalBool.union : IntervalBool → IntervalBool → IntervalBool
  | .true, .true => .true
  | .false, .false => .false
  | _, _ => .undetermined
instance : Coarsen IntervalBool Prop where
  coarsen := IntervalBool.union
  mem_coarsen_left := by
    intro p s t hp
    cases s <;> cases t <;> simp_all [IntervalBool.union]
  mem_coarsen_right := by
    intro p s t hp
    cases s <;> cases t <;> simp_all [IntervalBool.union]
end IntervalBool
end Inclusion
namespace Inclusion
variable {α β : Type*}
structure DInterval (α : Type*) where
    lb : WithBot α
    ub : WithTop α
  deriving Inhabited
def DInterval.toSet [Preorder α] (I : DInterval α) : Set α := {a | I.lb ≤ a ∧ a ≤ I.ub}
instance [Preorder α] : ToSet (DInterval α) α := ⟨DInterval.toSet⟩
@[simp]
theorem DInterval.mem_def [Preorder α] {x : α} {I : DInterval α} :
    x ∈ I ↔ I.lb ≤ x ∧ x ≤ I.ub := Iff.rfl
def DInterval.map (I : DInterval α) (f : α → β) : DInterval β :=
  ⟨WithBot.map f I.lb, WithTop.map f I.ub⟩
theorem DInterval.map_map {γ : Type*} (I : DInterval α) (f : α → β) (g : β → γ) :
    (I.map f).map g = I.map (g ∘ f) := by
  simp [DInterval.map, WithBot.map_map, WithTop.map_map]
theorem DInterval.map_comp {γ : Type*} (I : DInterval α) (f : α → β) (g : β → γ) :
    I.map (g ∘ f) = (I.map f).map g := (I.map_map f g).symm
theorem DInterval.mem_map_iff [Preorder β] (f : α → β) {x : β} {I : DInterval α} :
    x ∈ I.map f ↔ (∀ a : α, I.lb = ↑a → f a ≤ x) ∧
      (∀ a : α, I.ub = ↑a → x ≤ f a) := by
  simp [DInterval.map, WithBot.le_coe_iff, WithTop.coe_le_iff,
    WithBot.map_eq_some_iff, WithTop.map_eq_some_iff]
def DInterval.univ (α : Type*) : DInterval α := ⟨⊥, ⊤⟩
instance [Preorder α] : Univ (DInterval α) α where
  univ := DInterval.univ α
  mem_univ _ := ⟨bot_le, le_top⟩
theorem DInterval.mem_map_univ [Preorder β] (f : α → β) (x : β) :
    x ∈ (DInterval.univ α).map f := ⟨bot_le, le_top⟩
def DInterval.singleton (a : α) : DInterval α := ⟨a, a⟩
theorem DInterval.mem_map_singleton [Preorder β] (a : α) (f : α → β) :
    f a ∈ (DInterval.singleton a).map f := ⟨le_rfl, le_rfl⟩
def DInterval.Icc (lb : WithBot α) (ub : WithTop α) : DInterval α := ⟨lb, ub⟩
theorem DInterval.mem_map_Icc [Preorder β] (f : α → β) {lb ub : α} {x : β}
    (hl : f lb ≤ x) (hu : x ≤ f ub) : x ∈ (DInterval.Icc lb ub).map f :=
  ⟨WithBot.coe_le_coe.mpr hl, WithTop.coe_le_coe.mpr hu⟩
theorem DInterval.map_lb_le [Preorder β] (f : α → β) {lb : α} {ub : WithTop α} {x : β}
    (hx : x ∈ (DInterval.Icc lb ub).map f) : f lb ≤ x :=
  WithBot.coe_le_coe.mp hx.1
theorem DInterval.le_map_ub [Preorder β] (f : α → β) {lb : WithBot α} {ub : α} {x : β}
    (hx : x ∈ (DInterval.Icc lb ub).map f) : x ≤ f ub :=
  WithTop.coe_le_coe.mp hx.2
def DInterval.Iic (ub : WithTop α) : DInterval α := ⟨⊥, ub⟩
def DInterval.Ici (lb : WithBot α) : DInterval α := ⟨lb, ⊤⟩
theorem DInterval.mem_Iic_of_le [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x ≤ y) (hy : y ∈ I) : x ∈ DInterval.Iic I.ub :=
  ⟨bot_le, (WithTop.coe_le_coe.mpr hxy).trans hy.2⟩
theorem DInterval.mem_Ici_of_le [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x ≤ y) (hx : x ∈ I) : y ∈ DInterval.Ici I.lb :=
  ⟨hx.1.trans (WithBot.coe_le_coe.mpr hxy), le_top⟩
theorem DInterval.mem_Icc_of_le [Preorder α] {a b x : α} {I J : DInterval α}
    (ha : a ∈ I) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.mem_def, DInterval.Icc, WithBot.le_coe_iff, WithTop.coe_le_iff]
theorem DInterval.mem_Iic_of_lt [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x < y) (hy : y ∈ I) : x ∈ DInterval.Iic I.ub :=
  DInterval.mem_Iic_of_le hxy.le hy
theorem DInterval.mem_Ici_of_lt [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x < y) (hx : x ∈ I) : y ∈ DInterval.Ici I.lb :=
  DInterval.mem_Ici_of_le hxy.le hx
theorem DInterval.mem_Ici_of_mem_Ici [Preorder α] {a x : α} {I : DInterval α}
    (hx : x ∈ Set.Ici a) (ha : a ∈ I) : x ∈ DInterval.Ici I.lb :=
  DInterval.mem_Ici_of_le hx ha
theorem DInterval.mem_Ici_of_mem_Ioi [Preorder α] {a x : α} {I : DInterval α}
    (hx : x ∈ Set.Ioi a) (ha : a ∈ I) : x ∈ DInterval.Ici I.lb :=
  DInterval.mem_Ici_of_le hx.le ha
theorem DInterval.mem_Iic_of_mem_Iic [Preorder α] {b x : α} {I : DInterval α}
    (hx : x ∈ Set.Iic b) (hb : b ∈ I) : x ∈ DInterval.Iic I.ub :=
  DInterval.mem_Iic_of_le hx hb
theorem DInterval.mem_Iic_of_mem_Iio [Preorder α] {b x : α} {I : DInterval α}
    (hx : x ∈ Set.Iio b) (hb : b ∈ I) : x ∈ DInterval.Iic I.ub :=
  DInterval.mem_Iic_of_le hx.le hb
theorem DInterval.mem_Icc_of_mem_Ico [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Ico a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1 hx.2.le hb
theorem DInterval.mem_Icc_of_mem_Ioc [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Ioc a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1.le hx.2 hb
theorem DInterval.mem_Icc_of_mem_Icc [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Icc a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1 hx.2 hb
theorem DInterval.mem_Icc_of_mem_Ioo [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Ioo a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1.le hx.2.le hb
def DInterval.inter [LinearOrder α] (I J : DInterval α) : DInterval α :=
  ⟨max I.lb J.lb, min I.ub J.ub⟩
instance [LinearOrder α] : Refine (DInterval α) α where
  refine := DInterval.inter
  mem_refine hs ht := ⟨max_le hs.1 ht.1, le_min hs.2 ht.2⟩
@[simp]
theorem DInterval.map_inter [LinearOrder α] [LinearOrder β] (f : α ↪o β) (I J : DInterval α) :
    (I.inter J).map f = (I.map f).inter (J.map f) := by
  simp [f.monotone.withBot_map.map_max, f.monotone.withTop_map.map_min,
    DInterval.inter, DInterval.map]
theorem DInterval.inter_mem [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : DInterval α} (hxI : x ∈ I.map f) (hxJ : x ∈ J.map f) :
    x ∈ (I.inter J).map f := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.inter, max_le, le_min]
def DInterval.hull [LinearOrder α] (I J : DInterval α) : DInterval α :=
  ⟨min I.lb J.lb, max I.ub J.ub⟩
theorem DInterval.mem_hull_left [LinearOrder α] {x : α} {I J : DInterval α} (hx : x ∈ I) :
    x ∈ I.hull J := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.mem_def, DInterval.hull, min_le_left, le_max_left]
theorem DInterval.mem_hull_right [LinearOrder α] {x : α} {I J : DInterval α} (hx : x ∈ J) :
    x ∈ I.hull J := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.mem_def, DInterval.hull, min_le_right, le_max_right]
instance [LinearOrder α] : Coarsen (DInterval α) α where
  coarsen := DInterval.hull
  mem_coarsen_left := DInterval.mem_hull_left
  mem_coarsen_right := DInterval.mem_hull_right
@[simp]
theorem DInterval.map_hull [LinearOrder α] [LinearOrder β] (f : α ↪o β) (I J : DInterval α) :
    (I.hull J).map f = (I.map f).hull (J.map f) := by
  simp [f.monotone.withBot_map.map_min, f.monotone.withTop_map.map_max,
    DInterval.hull, DInterval.map]
theorem DInterval.hull_mem_left [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : DInterval α} (hx : x ∈ I.map f) : x ∈ (I.hull J).map f := by
  simpa using DInterval.mem_hull_left hx
theorem DInterval.hull_mem_right [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : DInterval α} (hx : x ∈ J.map f) : x ∈ (I.hull J).map f := by
  simpa using DInterval.mem_hull_right hx
def DInterval.add [Add α] (I J : DInterval α) : DInterval α where
  lb := match I.lb, J.lb with
    | some a, some b => some (a + b)
    | _, _ => ⊥
  ub := match I.ub, J.ub with
    | some a, some b => some (a + b)
    | _, _ => ⊤
@[simp]
theorem DInterval.add_lb [AddZero α] (I J : DInterval α) : (I.add J).lb = I.lb + J.lb := by
  rcases I with ⟨_ | il, iu⟩ <;> rcases J with ⟨_ | jl, ju⟩ <;> rfl
@[simp]
theorem DInterval.add_ub [AddZero α] (I J : DInterval α) : (I.add J).ub = I.ub + J.ub := by
  rcases I with ⟨il, _ | iu⟩ <;> rcases J with ⟨jl, _ | ju⟩ <;> rfl
theorem DInterval.add_mem [AddZero α] [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    x + y ∈ (I.add J).map f := by
  rw [DInterval.mem_map_iff] at hx hy ⊢
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [DInterval.add_lb, WithBot.add_eq_coe] at ha
    obtain ⟨b, c, hb, hc, rfl⟩ := ha
    rw [map_add]
    exact add_le_add (hx.1 b hb.symm) (hy.1 c hc.symm)
  · rw [DInterval.add_ub, WithTop.add_eq_coe] at ha
    obtain ⟨b, c, hb, hc, rfl⟩ := ha
    rw [map_add]
    exact add_le_add (hx.2 b hb.symm) (hy.2 c hc.symm)
def DInterval.neg [Neg α] (I : DInterval α) : DInterval α where
  lb := match I.ub with
    | some a => some (-a)
    | ⊤ => ⊥
  ub := match I.lb with
    | some a => some (-a)
    | ⊥ => ⊤
theorem DInterval.neg_mem [AddGroup α] [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x : β} {I : DInterval α} (hx : x ∈ I.map f) : -x ∈ I.neg.map f := by
  rw [DInterval.mem_map_iff] at hx ⊢
  rcases I with ⟨_ | l, _ | u⟩ <;>
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;>
    simp only [DInterval.neg] at ha <;>
    first
    | exact absurd ha (by simp)
    | (obtain rfl := Option.some.inj ha
       first
       | (rw [map_neg]; exact neg_le_neg_iff.mpr (hx.2 _ rfl))
       | (rw [map_neg]; exact neg_le_neg_iff.mpr (hx.1 _ rfl)))
def DInterval.abs [Zero α] [Neg α] [LinearOrder α] (I : DInterval α) : DInterval α :=
  match I.lb with
  | some lb =>
    if 0 ≤ lb then
      I
    else
      match I.ub with
      | some ub => if ub ≤ 0 then  ⟨some (-ub), some (-lb)⟩ else ⟨0, some (max (-lb) ub)⟩
      | ⊤ => DInterval.Ici 0
  | ⊥ =>
    let lb := match I.ub with
      | some ub => if ub ≤ 0 then some (-ub) else 0
      | ⊤ => 0
    DInterval.Ici lb
def DInterval.sub [Sub α] (I J : DInterval α) : DInterval α where
  lb := match I.lb, J.ub with
    | some a, some b => some (a - b)
    | _, _ => ⊥
  ub := match I.ub, J.lb with
    | some a, some b => some (a - b)
    | _, _ => ⊤
theorem DInterval.sub_eq_add_neg [AddGroup α] (I J : DInterval α) : I.sub J = I.add J.neg := by
  rcases I with ⟨_ | il, _ | iu⟩ <;> rcases J with ⟨_ | jl, _ | ju⟩ <;>
    simp [DInterval.sub, DInterval.add, DInterval.neg, _root_.sub_eq_add_neg] <;> rfl
theorem DInterval.sub_mem [AddGroup α] [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x y : β} {I J : DInterval α}
    (hx : x ∈ I.map f) (hy : y ∈ J.map f) : x - y ∈ (I.sub J).map f := by
  rw [_root_.sub_eq_add_neg, DInterval.sub_eq_add_neg]
  exact DInterval.add_mem f hx (DInterval.neg_mem f hy)
def DInterval.mulBound [Mul α] [Zero α] [DecidableEq α] :
    Option α → Option α → Option α
  | some a, some b => some (a * b)
  | some a, none => if a = 0 then some 0 else none
  | none, some b => if b = 0 then some 0 else none
  | none, none => none
theorem DInterval.map_mulBound_le [Mul α] [Zero α] [DecidableEq α] [LE β]
    (f : α → β) (a b : Option α) {z : β}
    (hmul : ∀ x y, a = some x → b = some y → f (x * y) ≤ z)
    (hzero : (a = none ∧ b = some 0 ∨ a = some 0 ∧ b = none) → f 0 ≤ z) :
    WithBot.map f (DInterval.mulBound a b : WithBot α) ≤ z := by
  rcases a with _ | x <;> rcases b with _ | y
  · exact bot_le
  · by_cases hy : y = 0
    · subst hy
      simp only [DInterval.mulBound, if_pos (rfl : (0:α) = 0)]
      exact WithBot.coe_le_coe.mpr (hzero (Or.inl ⟨rfl, rfl⟩))
    · simp only [DInterval.mulBound, if_neg hy]
      exact bot_le
  · by_cases hx : x = 0
    · subst hx
      simp only [DInterval.mulBound, if_pos (rfl : (0:α) = 0)]
      exact WithBot.coe_le_coe.mpr (hzero (Or.inr ⟨rfl, rfl⟩))
    · simp only [DInterval.mulBound, if_neg hx]
      exact bot_le
  · exact WithBot.coe_le_coe.mpr (hmul x y rfl rfl)
theorem DInterval.le_map_mulBound [Mul α] [Zero α] [DecidableEq α] [LE β]
    (f : α → β) (a b : Option α) {z : β}
    (hmul : ∀ x y, a = some x → b = some y → z ≤ f (x * y))
    (hzero : (a = none ∧ b = some 0 ∨ a = some 0 ∧ b = none) → z ≤ f 0) :
    z ≤ WithTop.map f (DInterval.mulBound a b : WithTop α) := by
  rcases a with _ | x <;> rcases b with _ | y
  · exact le_top
  · by_cases hy : y = 0
    · subst hy
      simp only [DInterval.mulBound, if_pos (rfl : (0:α) = 0)]
      exact WithTop.coe_le_coe.mpr (hzero (Or.inl ⟨rfl, rfl⟩))
    · simp only [DInterval.mulBound, if_neg hy]
      exact le_top
  · by_cases hx : x = 0
    · subst hx
      simp only [DInterval.mulBound, if_pos (rfl : (0:α) = 0)]
      exact WithTop.coe_le_coe.mpr (hzero (Or.inr ⟨rfl, rfl⟩))
    · simp only [DInterval.mulBound, if_neg hx]
      exact le_top
  · exact WithTop.coe_le_coe.mpr (hmul x y rfl rfl)
def DInterval.mul [Mul α] [Zero α] [LinearOrder α] (I J : DInterval α) : DInterval α :=
  if 0 ≤ I.lb then
    if 0 ≤ J.lb then
      ⟨DInterval.mulBound I.lb J.lb, DInterval.mulBound I.ub J.ub⟩
    else if J.ub ≤ 0 then
      ⟨DInterval.mulBound I.ub J.lb, DInterval.mulBound I.lb J.ub⟩
    else
      ⟨DInterval.mulBound I.ub J.lb, DInterval.mulBound I.ub J.ub⟩
  else if I.ub ≤ 0 then
    if 0 ≤ J.lb then
      ⟨DInterval.mulBound I.lb J.ub, DInterval.mulBound I.ub J.lb⟩
    else if J.ub ≤ 0 then
      ⟨DInterval.mulBound I.ub J.ub, DInterval.mulBound I.lb J.lb⟩
    else
      ⟨DInterval.mulBound I.lb J.ub, DInterval.mulBound I.lb J.lb⟩
  else
    if 0 ≤ J.lb then
      ⟨DInterval.mulBound I.lb J.ub, DInterval.mulBound I.ub J.ub⟩
    else if J.ub ≤ 0 then
      ⟨DInterval.mulBound I.ub J.lb, DInterval.mulBound I.lb J.lb⟩
    else
      ⟨min (DInterval.mulBound I.lb J.ub) (DInterval.mulBound I.ub J.lb),
        max (DInterval.mulBound I.lb J.lb) (DInterval.mulBound I.ub J.ub)⟩
theorem DInterval.mul_mem [Mul α] [Zero α] [LinearOrder α] (f : α ↪o ℝ) (map_zero : f 0 = 0)
    (map_mul : ∀ a b, f (a * b) = f a * f b) {x y : ℝ} {I J : DInterval α}
    (hx : x ∈ I.map f) (hy : y ∈ J.map f) : x * y ∈ (I.mul J).map f := by
  have hz : ∀ e : α, (0 : α) ≤ e ↔ 0 ≤ f e := fun e => by rw [← map_zero, f.le_iff_le]
  have hz' : ∀ e : α, e ≤ (0 : α) ↔ f e ≤ 0 := fun e => by rw [← map_zero, f.le_iff_le]
  obtain ⟨hxl, hxu⟩ := (DInterval.mem_map_iff f).mp hx
  obtain ⟨hyl, hyu⟩ := (DInterval.mem_map_iff f).mp hy
  have hx0 : 0 ≤ I.lb → 0 ≤ x := fun h => by
    obtain ⟨l, hl, h0l⟩ := (WithBot.coe_le_iff (a := (0 : α))).mp h
    linarith [hxl l hl, (hz l).mp h0l]
  have hy0 : 0 ≤ J.lb → 0 ≤ y := fun h => by
    obtain ⟨l, hl, h0l⟩ := (WithBot.coe_le_iff (a := (0 : α))).mp h
    linarith [hyl l hl, (hz l).mp h0l]
  have hx0' : I.ub ≤ 0 → x ≤ 0 := fun h => by
    obtain ⟨l, hl, h0l⟩ := (WithTop.le_coe_iff (a := (0 : α))).mp h
    linarith [hxu l hl, (hz' l).mp h0l]
  have hy0' : J.ub ≤ 0 → y ≤ 0 := fun h => by
    obtain ⟨l, hl, h0l⟩ := (WithTop.le_coe_iff (a := (0 : α))).mp h
    linarith [hyu l hl, (hz' l).mp h0l]
  have sxl : ∀ a, I.lb = some a → (0 : WithBot α) ≤ I.lb → 0 ≤ f a := fun a ha h => by
    rw [ha] at h; exact (hz a).mp (WithBot.coe_le_coe.mp h)
  have syl : ∀ a, J.lb = some a → (0 : WithBot α) ≤ J.lb → 0 ≤ f a := fun a ha h => by
    rw [ha] at h; exact (hz a).mp (WithBot.coe_le_coe.mp h)
  have sxu : ∀ a, I.ub = some a → I.ub ≤ (0 : WithTop α) → f a ≤ 0 := fun a ha h => by
    rw [ha] at h; exact (hz' a).mp (WithTop.coe_le_coe.mp h)
  have syu : ∀ a, J.ub = some a → J.ub ≤ (0 : WithTop α) → f a ≤ 0 := fun a ha h => by
    rw [ha] at h; exact (hz' a).mp (WithTop.coe_le_coe.mp h)
  have nxl : ∀ a, I.lb = some a → ¬ (0 : WithBot α) ≤ I.lb → f a < 0 := fun a ha h => by
    rw [ha] at h; exact lt_of_not_ge fun h' => h (WithBot.coe_le_coe.mpr ((hz a).mpr h'))
  have nyl : ∀ a, J.lb = some a → ¬ (0 : WithBot α) ≤ J.lb → f a < 0 := fun a ha h => by
    rw [ha] at h; exact lt_of_not_ge fun h' => h (WithBot.coe_le_coe.mpr ((hz a).mpr h'))
  have nxu : ∀ a, I.ub = some a → ¬ I.ub ≤ (0 : WithTop α) → 0 < f a := fun a ha h => by
    rw [ha] at h; exact lt_of_not_ge fun h' => h (WithTop.coe_le_coe.mpr ((hz' a).mpr h'))
  have nyu : ∀ a, J.ub = some a → ¬ J.ub ≤ (0 : WithTop α) → 0 < f a := fun a ha h => by
    rw [ha] at h; exact lt_of_not_ge fun h' => h (WithTop.coe_le_coe.mpr ((hz' a).mpr h'))
  have hb1 : I.lb = none → ¬ (0 : WithBot α) ≤ I.lb := fun h h' => by
    rw [h] at h'; exact WithBot.not_coe_le_bot _ h'
  have hb2 : J.lb = none → ¬ (0 : WithBot α) ≤ J.lb := fun h h' => by
    rw [h] at h'; exact WithBot.not_coe_le_bot _ h'
  have ht1 : I.ub = none → ¬ I.ub ≤ (0 : WithTop α) := fun h h' => by
    rw [h] at h'; exact WithTop.not_top_le_coe _ h'
  have ht2 : J.ub = none → ¬ J.ub ≤ (0 : WithTop α) := fun h h' => by
    rw [h] at h'; exact WithTop.not_top_le_coe _ h'
  unfold DInterval.mul
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> first
    | refine ⟨DInterval.map_mulBound_le f _ _ ?_ ?_, DInterval.le_map_mulBound f _ _ ?_ ?_⟩
    | constructor
  all_goals try (first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith)))))
  · by_cases hy0 : 0 ≤ y
    · refine (f.monotone.withBot_map (min_le_left _ _)).trans ?_
      apply DInterval.map_mulBound_le <;> first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith))))
    · refine (f.monotone.withBot_map (min_le_right _ _)).trans ?_
      apply DInterval.map_mulBound_le <;> first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith))))
  · by_cases hy0 : 0 ≤ y
    · refine (f.monotone.withTop_map (le_max_right _ _)).trans' ?_
      apply DInterval.le_map_mulBound <;> first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith))))
    · refine (f.monotone.withTop_map (le_max_left _ _)).trans' ?_
      apply DInterval.le_map_mulBound <;> first
    | (intro a b ha hb
       rw [map_mul]
       (try have := hxl a ha); (try have := hxu a ha); (try have := hyl b hb); (try have := hyu b hb); (try have := sxl a ha (by assumption)); (try have := sxu a ha (by assumption)); (try have := nxl a ha (by assumption)); (try have := nxu a ha (by assumption)); (try have := syl b hb (by assumption)); (try have := syu b hb (by assumption)); (try have := nyl b hb (by assumption)); (try have := nyu b hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption))
       nlinarith)
    | (rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;>
       (first | exact absurd ‹(0 : WithBot α) ≤ I.lb› (hb1 ha) | exact absurd ‹I.ub ≤ (0 : WithTop α)› (ht1 ha) | exact absurd ‹(0 : WithBot α) ≤ J.lb› (hb2 hb) | exact absurd ‹J.ub ≤ (0 : WithTop α)› (ht2 hb) | ((try have := hxl 0 ha); (try have := hxu 0 ha); (try have := hyl 0 hb); (try have := hyu 0 hb); (try have := sxl 0 ha (by assumption)); (try have := sxu 0 ha (by assumption)); (try have := nxl 0 ha (by assumption)); (try have := nxu 0 ha (by assumption)); (try have := syl 0 hb (by assumption)); (try have := syu 0 hb (by assumption)); (try have := nyl 0 hb (by assumption)); (try have := nyu 0 hb (by assumption)); (try have := hx0 (by assumption)); (try have := hy0 (by assumption)); (try have := hx0' (by assumption)); (try have := hy0' (by assumption)); (try simp only [map_zero] at *); first | nlinarith | ((suffices hx00 : x = 0 by (subst hx00; simp)); linarith) | ((suffices hy00 : y = 0 by (subst hy00; simp)); linarith))))
def DInterval.pow [Pow α ℕ] [Zero α] [One α] [Neg α] [LinearOrder α]
    (I : DInterval α) (n : ℕ) : DInterval α :=
  if n = 0 then
    DInterval.singleton 1
  else if n % 2 = 1 || 0 ≤ I.lb then
    I.map (· ^ n)
  else if I.ub ≤ 0 then
    let lb := match I.ub with | some ub => some (ub ^ n) | ⊤ => ⊥
    let ub := match I.lb with | some lb => some (lb ^ n) | ⊥ => ⊤
    ⟨lb, ub⟩
  else
    let ub := match I.lb, I.ub with
      | some lb, some ub => some (max (-lb) ub ^ n)
      | _, _ => ⊤
    ⟨0, ub⟩
theorem Even.pow_le_pow_of_nonpos {β : Type*} [Ring β] [LinearOrder β] [IsStrictOrderedRing β]
    {n : ℕ} (hn : Even n) {a b : β} (ha : a ≤ 0) (hab : b ≤ a) : a ^ n ≤ b ^ n := by
  rw [← hn.pow_abs a, ← hn.pow_abs b]
  refine pow_le_pow_left₀ (abs_nonneg a) ?_ n
  rw [abs_of_nonpos ha, abs_of_nonpos (hab.trans ha)]
  exact neg_le_neg hab
theorem DInterval.pow_mem [Pow α ℕ] [Zero α] [One α] [Neg α] [LinearOrder α]
    [Ring β] [LinearOrder β] [IsStrictOrderedRing β] (f : α ↪o β)
    (map_zero : f 0 = 0) (map_one : f 1 = 1) (map_neg : ∀ a, f (-a) = -f a)
    (map_pow : ∀ a n, f (a ^ n) = f a ^ n) (n : ℕ) {x : β} {I : DInterval α}
    (hx : x ∈ I.map f) : x ^ n ∈ (I.pow n).map f := by
  have ⟨hl, hu⟩ := (DInterval.mem_map_iff f).mp hx
  unfold DInterval.pow
  split_ifs with h0 hsign hneg
  · simp [h0, DInterval.singleton, DInterval.map, map_one]
  · simp only [DInterval.map_map, DInterval.mem_map_iff, Function.comp_apply, map_pow]
    obtain hn | hpos : Odd n ∨ 0 ≤ I.lb := by simpa [Nat.odd_iff] using hsign
    · simpa [hn.pow_le_pow] using And.intro hl hu
    · have hx0 : 0 ≤ x := by simpa [map_zero] using (f.monotone.withBot_map hpos).trans hx.1
      constructor <;> intro a ha
      · apply pow_le_pow_left₀ _ (hl _ ha) n
        simpa [ha, map_zero] using f.monotone.withBot_map hpos
      · exact pow_le_pow_left₀ hx0 (hu _ ha) n
  all_goals obtain ⟨hn, _⟩ : Even n ∧ ¬0 ≤ I.lb := (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsign; exact ⟨Nat.even_iff.mpr (by omega), hsign.2⟩)
  · obtain ⟨ub, hub, hub0⟩ := WithTop.le_coe_iff.mp hneg
    have hub0 : f ub ≤ 0 := by simpa [map_zero] using f.monotone hub0
    constructor
    · have H := Even.pow_le_pow_of_nonpos hn hub0 (hu _ hub)
      simp [hub, DInterval.map, WithBot.some_eq_coe, map_pow]
      exact_mod_cast H
    · cases h : I.lb with
      | bot => exact le_top
      | coe lb =>
        have H := Even.pow_le_pow_of_nonpos hn ((hu _ hub).trans hub0) (hl _ h)
        simp [DInterval.map, WithTop.some_eq_coe, map_pow]
        exact_mod_cast H
  · constructor
    · have h0x : (0 : β) ≤ x ^ n := hn.pow_nonneg x
      simp only [DInterval.map]
      rw [show (0 : WithBot α) = ((0 : α) : WithBot α) from rfl, WithBot.map_coe, map_zero]
      exact WithBot.coe_le_coe.mpr h0x
    · rcases I with ⟨_ | lb, _ | ub⟩ <;> try exact le_top
      apply WithTop.coe_le_coe.mpr
      rw [map_pow, f.monotone.map_max, map_neg, ← hn.pow_abs x]
      apply pow_le_pow_left₀ (abs_nonneg x)
      rw [abs_le']
      simp [hl _ rfl, hu _ rfl]
def DInterval.orderRelFalse (r : α → α → Prop) [DecidableRel r]
    (I J : DInterval α) : IntervalBool :=
  match I.lb, J.ub with
  | some il, some ju => if r il ju then .undetermined else .false
  | _, _ => .undetermined
theorem DInterval.orderRelFalse_mem [Preorder β] {r : α → α → Prop} {s : β → β → Prop}
    [DecidableRel r] [Trans (· ≤ ·) s s] [Trans s (· ≤ ·) s] (f : r ↪r s)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    s x y ∈ DInterval.orderRelFalse r I J := by
  rcases I with ⟨_ | il, iu⟩
  · simp [DInterval.orderRelFalse]
  rcases J with ⟨jl, _ | ju⟩
  · simp [DInterval.orderRelFalse]
  dsimp [DInterval.orderRelFalse]
  split_ifs with h
  · simp
  · exact IntervalBool.mem_false fun hxy ↦ h <| f.map_rel_iff.mp <|
      trans (DInterval.map_lb_le f hx) (trans hxy (DInterval.le_map_ub f hy))
def DInterval.orderRel (r : α → α → Prop) [DecidableRel r]
    (I J : DInterval α) : IntervalBool :=
  match I.ub, J.lb with
  | some iu, some jl =>
      if r iu jl then
        .true
      else
        DInterval.orderRelFalse r I J
  | _, _ => DInterval.orderRelFalse r I J
theorem DInterval.orderRel_mem [Preorder β] {r : α → α → Prop} {s : β → β → Prop}
    [DecidableRel r] [Trans (· ≤ ·) s s] [Trans s (· ≤ ·) s] (f : r ↪r s)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    s x y ∈ DInterval.orderRel r I J := by
  have hFalse := DInterval.orderRelFalse_mem f hx hy
  rcases I with ⟨il, _ | iu⟩
  · exact hFalse
  rcases J with ⟨_ | jl, ju⟩
  · exact hFalse
  dsimp [DInterval.orderRel]
  split_ifs with h
  · apply IntervalBool.mem_true
    exact trans (DInterval.le_map_ub f hx) <| trans (f.map_rel_iff.mpr h) (DInterval.map_lb_le f hy)
  · exact hFalse
def DInterval.le [LE α] [DecidableLE α] (I J : DInterval α) : IntervalBool :=
  match I.ub, J.lb with
  | some iu, some jl =>
      if iu ≤ jl then .true
      else
        match I.lb, J.ub with
        | some il, some ju => if il ≤ ju then .undetermined else .false
        | _, _ => .undetermined
  | _, _ =>
      match I.lb, J.ub with
      | some il, some ju => if il ≤ ju then .undetermined else .false
      | _, _ => .undetermined
theorem DInterval.le_mem [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x ≤ y) ∈ I.le J :=
  DInterval.orderRel_mem f hx hy
def DInterval.lt [LT α] [DecidableLT α] (I J : DInterval α) : IntervalBool :=
  match I.ub, J.lb with
  | some iu, some jl =>
      if iu < jl then .true
      else
        match I.lb, J.ub with
        | some il, some ju => if il < ju then .undetermined else .false
        | _, _ => .undetermined
  | _, _ =>
      match I.lb, J.ub with
      | some il, some ju => if il < ju then .undetermined else .false
      | _, _ => .undetermined
theorem DInterval.lt_mem [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x < y) ∈ I.lt J :=
  DInterval.orderRel_mem f.ltEmbedding hx hy
def DInterval.eq [LE α] [DecidableLE α] (I J : DInterval α) : IntervalBool :=
  (I.le J).and (J.le I)
theorem DInterval.eq_mem [Preorder α] [PartialOrder β] [DecidableLE α] (f : α ↪o β)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x = y) ∈ I.eq J := by
  apply ToSet.mem_of_eq_of_mem (propext le_antisymm_iff)
  exact IntervalBool.and_mem (DInterval.le_mem f hx hy) (DInterval.le_mem f hy hx)
theorem DInterval.mem_Ici [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {a x : β} {I J : DInterval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f) :
    (x ∈ Set.Ici a) ∈ I.le J := DInterval.le_mem f ha hx
theorem DInterval.mem_Ioi [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {a x : β} {I J : DInterval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f) :
    (x ∈ Set.Ioi a) ∈ I.lt J := DInterval.lt_mem f ha hx
theorem DInterval.mem_Iic [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {b x : β} {I J : DInterval α} (hx : x ∈ I.map f) (hb : b ∈ J.map f) :
    (x ∈ Set.Iic b) ∈ I.le J := DInterval.le_mem f hx hb
theorem DInterval.mem_Iio [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {b x : β} {I J : DInterval α} (hx : x ∈ I.map f) (hb : b ∈ J.map f) :
    (x ∈ Set.Iio b) ∈ I.lt J := DInterval.lt_mem f hx hb
theorem DInterval.mem_Icc [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {a b x : β} {I J K : DInterval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Icc a b) ∈ (I.le J).and (J.le K) :=
  IntervalBool.and_mem (DInterval.le_mem f ha hx) (DInterval.le_mem f hx hb)
theorem DInterval.mem_Ico [Preorder α] [Preorder β] [DecidableLE α] [DecidableLT α]
    (f : α ↪o β) {a b x : β} {I J K : DInterval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Ico a b) ∈ (I.le J).and (J.lt K) :=
  IntervalBool.and_mem (DInterval.le_mem f ha hx) (DInterval.lt_mem f hx hb)
theorem DInterval.mem_Ioc [Preorder α] [Preorder β] [DecidableLE α] [DecidableLT α]
    (f : α ↪o β) {a b x : β} {I J K : DInterval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Ioc a b) ∈ (I.lt J).and (J.le K) :=
  IntervalBool.and_mem (DInterval.lt_mem f ha hx) (DInterval.le_mem f hx hb)
theorem DInterval.mem_Ioo [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {a b x : β} {I J K : DInterval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f)
    (hb : b ∈ K.map f) : (x ∈ Set.Ioo a b) ∈ (I.lt J).and (J.lt K) :=
  IntervalBool.and_mem (DInterval.lt_mem f ha hx) (DInterval.lt_mem f hx hb)
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
instance instToSetIntervalDyadicReal : ToSet (DInterval Dyadic) ℝ where
  toSet I := (I.map Dyadic.toReal).toSet
instance : Univ (DInterval Dyadic) ℝ where
  univ := DInterval.univ Dyadic
  mem_univ := DInterval.mem_map_univ Dyadic.toReal
instance : Refine (DInterval Dyadic) ℝ where
  refine := DInterval.inter
  mem_refine := DInterval.inter_mem Dyadic.toRealOrderEmbedding
instance : Coarsen (DInterval Dyadic) ℝ where
  coarsen := DInterval.hull
  mem_coarsen_left := DInterval.hull_mem_left Dyadic.toRealOrderEmbedding
  mem_coarsen_right := DInterval.hull_mem_right Dyadic.toRealOrderEmbedding
end IntervalDyadicReal
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
def zu (a b : Dyadic) : Dyadic :=
  match a + b with
  | .zero => .zero
  | .ofOdd n k hn => .ofOdd n (k + 1) hn
def zT {Iβ β : Type*} [ToSet Iβ β] [Coarsen Iβ β] :
    ℕ → DInterval Dyadic → (DInterval Dyadic → Iβ) → Iβ
  | 0, I, F => F I
  | n + 1, I, F =>
      match I with
      | ⟨some l, some u⟩ =>
          let m := zu l u
          Coarsen.coarsen β (zT n ⟨l, m⟩ F) (zT n ⟨m, u⟩ F)
      | _ => F I
theorem mem_binarySplitMap {Iβ β : Type*} [ToSet Iβ β] [Coarsen Iβ β]
    (n : ℕ) {I : DInterval Dyadic} {F : DInterval Dyadic → Iβ} {y : β} {r : ℝ}
    (hr : r ∈ I) (hy : ∀ J, r ∈ J → y ∈ F J) : y ∈ zT             n I F := by
  induction n generalizing I with
  | zero => exact hy I hr
  | succ n ih => match I with
    | ⟨some l, some u⟩ =>
      let m := zu l u
      by_cases hl : r ≤ Dyadic.toReal m
      · exact Coarsen.mem_coarsen_left (ih ⟨hr.1, WithTop.coe_le_coe.mpr hl⟩)
      · exact Coarsen.mem_coarsen_right (ih ⟨WithBot.coe_le_coe.mpr (le_of_not_ge hl), hr.2⟩)
    | ⟨⊥, ⊤⟩ | ⟨⊥, some u⟩ | ⟨some l, ⊤⟩ => exact hy _ hr
def binarySplit (n : ℕ) : Cover (DInterval Dyadic) ℝ where
  coverMap := zT n
  mem_coverMap := mem_binarySplitMap n
end IntervalDyadicReal
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
theorem mem_iff_mem_map {x : ℝ} {I : DInterval Dyadic} : x ∈ I ↔ x ∈ I.map Dyadic.toReal :=
  Iff.rfl
section Constants
theorem natCast_mem (n : ℕ) : (n : ℝ) ∈ DInterval.singleton (n : Dyadic) := by
  simpa [mem_iff_mem_map] using DInterval.mem_map_singleton (n : Dyadic) Dyadic.toReal
theorem ofNat_mem (n : ℕ) : (OfNat.ofNat n : ℝ) ∈ DInterval.singleton (n : Dyadic) := by
  rw [Semiring.toGrindSemiring_ofNat]
  exact natCast_mem n
theorem intCast_mem (z : ℤ) : (z : ℝ) ∈ DInterval.singleton (z : Dyadic) := by
  simpa [mem_iff_mem_map] using DInterval.mem_map_singleton (z : Dyadic) Dyadic.toReal
end Constants
section Arithmetic
theorem add_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) : x + y ∈ I.add J :=
  DInterval.add_mem Dyadic.toRealAddMonoidHom hx hy
theorem neg_mem {x : ℝ} {I : DInterval Dyadic} (hx : x ∈ I) : -x ∈ I.neg :=
  DInterval.neg_mem Dyadic.toRealAddMonoidHom hx
theorem sub_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) : x - y ∈ I.sub J :=
  DInterval.sub_mem Dyadic.toRealAddMonoidHom hx hy
theorem mul_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) : x * y ∈ I.mul J :=
  DInterval.mul_mem Dyadic.toRealOrderEmbedding (map_zero Dyadic.toRealAddMonoidHom)
    Dyadic.toReal_mul hx hy
theorem pow_mem (n : ℕ) {x : ℝ} {I : DInterval Dyadic} (hx : x ∈ I) : x ^ n ∈ I.pow n :=
  DInterval.pow_mem Dyadic.toRealOrderEmbedding (map_zero Dyadic.toRealAddMonoidHom)
    (by exact map_one (Rat.castHom ℝ)) (map_neg Dyadic.toRealAddMonoidHom) Dyadic.toReal_pow n hx
end Arithmetic
section Props
theorem le_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) :
    (x ≤ y) ∈ I.le J :=
  DInterval.le_mem Dyadic.toRealOrderEmbedding hx hy
theorem lt_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) :
    (x < y) ∈ I.lt J :=
  DInterval.lt_mem Dyadic.toRealOrderEmbedding hx hy
theorem eq_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) :
    (x = y) ∈ I.eq J :=
  DInterval.eq_mem Dyadic.toRealOrderEmbedding hx hy
theorem mem_Ici {a x : ℝ} {I J : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) :
    (x ∈ Set.Ici a) ∈ I.le J :=
  DInterval.mem_Ici Dyadic.toRealOrderEmbedding ha hx
theorem mem_Ioi {a x : ℝ} {I J : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) :
    (x ∈ Set.Ioi a) ∈ I.lt J :=
  DInterval.mem_Ioi Dyadic.toRealOrderEmbedding ha hx
theorem mem_Iic {b x : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hb : b ∈ J) :
    (x ∈ Set.Iic b) ∈ I.le J :=
  DInterval.mem_Iic Dyadic.toRealOrderEmbedding hx hb
theorem mem_Iio {b x : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hb : b ∈ J) :
    (x ∈ Set.Iio b) ∈ I.lt J :=
  DInterval.mem_Iio Dyadic.toRealOrderEmbedding hx hb
theorem mem_Icc {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Icc a b) ∈ (I.le J).and (J.le K) :=
  DInterval.mem_Icc Dyadic.toRealOrderEmbedding ha hx hb
theorem mem_Ico {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Ico a b) ∈ (I.le J).and (J.lt K) :=
  DInterval.mem_Ico Dyadic.toRealOrderEmbedding ha hx hb
theorem mem_Ioc {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Ioc a b) ∈ (I.lt J).and (J.le K) :=
  DInterval.mem_Ioc Dyadic.toRealOrderEmbedding ha hx hb
theorem mem_Ioo {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Ioo a b) ∈ (I.lt J).and (J.lt K) :=
  DInterval.mem_Ioo Dyadic.toRealOrderEmbedding ha hx hb
end Props
end IntervalDyadicReal
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
def rat (x : ℚ) (prec : ℕ) : DInterval Dyadic :=
  let lower := x.toDyadic prec
  let upper := if lower.toRat = x then lower else lower + Dyadic.step prec
  DInterval.Icc lower upper
theorem ratCast_mem (q : ℚ) (prec : ℕ) : (q : ℝ) ∈ rat q prec := by
  apply DInterval.mem_map_Icc Dyadic.toReal
  · exact Rat.cast_le.mpr Rat.toRat_toDyadic_le
  · split_ifs with h
    · rw [Dyadic.toReal, h]
    · rw [← Dyadic.ofIntWithPrec_one]
      exact Rat.cast_lt.mpr Rat.lt_toRat_toDyadic_add |>.le
def natDiv (m d prec : ℕ) : DInterval Dyadic :=
  let scaled := m <<< prec
  let quotient := scaled / d
  let lower := Dyadic.ofIntWithPrec quotient prec
  let upper := if quotient * d = scaled then lower else lower + Dyadic.step prec
  DInterval.Icc lower upper
theorem natDiv_eq_rat (m : ℕ) {d : ℕ} (prec : ℕ) (hd : 0 < d) :
    natDiv m d prec = rat (mkRat m d) prec := by
  rw [natDiv, rat]
  congr 2 <;>
    simp [Rat.toDyadic_mkRat, Dyadic.toRat_ofIntWithPrec_eq_mkRat, Rat.mkRat_eq_iff,
      Int.shiftLeft_eq, Nat.shiftLeft_eq, hd.ne']
  norm_cast
theorem natDiv_mem (m : ℕ) {d : ℕ} (prec : ℕ) (hd : 0 < d) :
    (m : ℝ) / d ∈ natDiv m d prec := by
  rw [natDiv_eq_rat m prec hd]
  simpa [Rat.cast_mkRat_of_ne_zero, hd.ne'] using ratCast_mem (mkRat m d) prec
def zn (m : ℕ) (s : Bool) (e prec : ℕ) : DInterval Dyadic :=
  if s then
    natDiv m (10 ^ e) prec
  else
    DInterval.singleton (m * (10 : Dyadic) ^ e)
theorem scientific_mem (m : ℕ) (s : Bool) (e prec : ℕ) :
    (OfScientific.ofScientific (α := ℝ) m s e) ∈ zn         m s e prec := by
  cases s
  · simpa [zn, NNRatCast.ofScientific_eq_ite, mem_iff_mem_map] using
      DInterval.mem_map_singleton (m * (10 : Dyadic) ^ e) Dyadic.toReal
  · simpa [zn, NNRatCast.ofScientific_eq_ite] using
      natDiv_mem m prec (Nat.pow_pos (by decide : 0 < 10))
end IntervalDyadicReal
end Inclusion
section
open Polynomial
namespace EHP
def zs (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
end EHP
end
section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
def affineLineTruncation (p : ℂ[X]) (w₀ u : ℂ) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) ''
    Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))
end EHP
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def qV (E J : ℂ) (c h : ℝ) : ℝ :=
  (h * (E * star J).im + E.im * c) ^ 2 + (4 / 27 : ℝ) * E.im * J.im ^ 3 +
    h ^ 2 * (4 * h * E.re * c - (4 / 3 : ℝ) * J.im ^ 2 +
      4 * h ^ 2 * ((E * star J).re - h ^ 2))
end EHP
end
section
namespace EHP
theorem zG (f f₁ f₂ : ℝ → ℝ) (a b M t : ℝ)
    (hab : a ≤ b) (hM : 0 ≤ M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc : ContinuousOn f (Set.Icc a b))
    (h₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, f₂ x ≤ M) :
    (1 - t) * f a + t * f b - M * (b - a) ^ 2 / 8 ≤
      f ((1 - t) * a + t * b) := by
  let g : ℝ → ℝ := fun x => M / 2 * x ^ 2 - f x
  have hgcont : ContinuousOn g (Set.Icc a b) :=
    ((continuous_const.mul (continuous_id.pow 2)).continuousOn).sub hc
  have hg : ConvexOn ℝ (Set.Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hgcont
      (f' := fun x => M * x - f₁ x) (f'' := fun x => M - f₂ x)
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      have hd := (((hasDerivAt_id x).fun_pow 2).const_mul (M / 2)).fun_sub (h₁ x hx')
      have hd' : HasDerivAt g (M * x - f₁ x) x := by
        exact hd.congr_deriv (by simp only [id_eq]; push_cast; ring)
      exact hd'.hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id x).const_mul M).fun_sub (h₂ x hx')).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      exact sub_nonneg.mpr (hbound x hx')
  have hchord := hg.2 (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = (1 : ℝ))
  simp only [smul_eq_mul, g] at hchord
  have herr : 0 ≤ M * (b - a) ^ 2 * (2 * t - 1) ^ 2 :=
    mul_nonneg (mul_nonneg hM (sq_nonneg _)) (sq_nonneg _)
  nlinarith [hchord, herr]
end EHP
end
section
open Polynomial
namespace EHP
def qk (a₀ a₁ a₂ a₃ a₄ h : ℝ) : ℝ :=
  a₀ + a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3 + a₄ * h ^ 4 - 4 * h ^ 6
def qY (a₁ a₂ a₃ a₄ h : ℝ) : ℝ :=
  a₁ + 2 * a₂ * h + 3 * a₃ * h ^ 2 + 4 * a₄ * h ^ 3 - 24 * h ^ 5
def qf (a₂ a₃ a₄ h : ℝ) : ℝ :=
  2 * a₂ + 6 * a₃ * h + 12 * a₄ * h ^ 2 - 120 * h ^ 4
theorem zJ (a₀ a₁ a₂ a₃ a₄ h : ℝ) :
    HasDerivAt (qk            a₀ a₁ a₂ a₃ a₄) (qY                 a₁ a₂ a₃ a₄ h) h := by
  let P : ℝ[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 - C 4 * X ^ 6
  have H := P.hasDerivAt h
  have he : (fun x : ℝ => P.eval x) = qk            a₀ a₁ a₂ a₃ a₄ := by
    funext x
    simp [P, qk]
  rw [he] at H
  have hv : P.derivative.eval h = qY                 a₁ a₂ a₃ a₄ h := by
    simp [P, qY, derivative_add, derivative_sub, derivative_mul, derivative_pow]
    ring
  rwa [hv] at H
theorem sexticDeficitFirst_hasDerivAt (a₁ a₂ a₃ a₄ h : ℝ) :
    HasDerivAt (qY                 a₁ a₂ a₃ a₄) (qf                  a₂ a₃ a₄ h) h := by
  let P : ℝ[X] := C a₁ + C (2 * a₂) * X + C (3 * a₃) * X ^ 2 + C (4 * a₄) * X ^ 3 - C 24 * X ^ 5
  have H := P.hasDerivAt h
  have he : (fun x : ℝ => P.eval x) = qY                 a₁ a₂ a₃ a₄ := by
    funext x
    simp [P, qY]
  rw [he] at H
  have hv : P.derivative.eval h = qf                  a₂ a₃ a₄ h := by
    simp [P, qf, derivative_add, derivative_sub, derivative_mul, derivative_pow]
    ring
  rwa [hv] at H
theorem sexticDeficitSecond_upper_bound (a₂ a₃ a₄ f g r v h : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : 0 ≤ v)
    (h₂ : a₂ ≤ f ^ 2) (h₃ : |a₃| ≤ 4 * g) (h₄ : a₄ ≤ 4 * f)
    (hlo : v ≤ |h|) (hhi : |h| ≤ r) :
    qf a₂ a₃ a₄ h ≤
      max 0 (48 * f * r ^ 2 + 24 * g * r + 2 * f ^ 2 - 120 * v ^ 4) := by
  have hr : 0 ≤ r := (abs_nonneg h).trans hhi
  have hs : h ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp hhi]
  have hvs : v ^ 2 ≤ h ^ 2 := by
    have H := mul_self_le_mul_self hv hlo
    simpa only [← sq, sq_abs] using H
  have hv4 : v ^ 4 ≤ h ^ 4 := by nlinarith [sq_nonneg (h ^ 2 - v ^ 2)]
  have h3h : a₃ * h ≤ 4 * g * r := by
    calc
      a₃ * h ≤ |a₃ * h| := le_abs_self _
      _ = |a₃| * |h| := abs_mul _ _
      _ ≤ (4 * g) * r := mul_le_mul h₃ hhi (abs_nonneg _) (by positivity)
  have h4h : a₄ * h ^ 2 ≤ 4 * f * r ^ 2 := by
    calc
      a₄ * h ^ 2 ≤ (4 * f) * h ^ 2 := mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)
      _ ≤ (4 * f) * r ^ 2 := mul_le_mul_of_nonneg_left hs (by positivity)
  apply le_trans _ (le_max_right _ _)
  dsimp [qf]
  nlinarith [h₂, h3h, h4h, hv4]
end EHP
end
section
open Polynomial
namespace EHP
def qH (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * Real.cos (2 * θ) - 4 * h ^ 6
theorem cubicSliceTest_phase_expansion (n α β f g θ h : ℝ) :
    qV
      (Complex.exp (((n * θ + α : ℝ) : ℂ) * Complex.I))
      ((f : ℂ) * Complex.exp ((((n - 2) * θ + α : ℝ) : ℂ) * Complex.I))
      (g * Real.sin ((n - 3) * θ + α + β)) h = qH             n α β f g θ h := by
  let φ₀ := n * θ + α
  let φ₁ := (n - 2) * θ + α
  let E := Complex.exp ((φ₀ : ℂ) * Complex.I)
  let J := (f : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)
  have he : E.re = Real.cos φ₀ := Complex.exp_ofReal_mul_I_re φ₀
  have hi : E.im = Real.sin φ₀ := Complex.exp_ofReal_mul_I_im φ₀
  have hjr : J.re = f * Real.cos φ₁ := by
    simp only [J, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  have hji : J.im = f * Real.sin φ₁ := by
    simp only [J, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im]
  have hphase : φ₀ - φ₁ = 2 * θ := by dsimp [φ₀, φ₁]; ring
  have hzre : (E * star J).re = f * Real.cos (2 * θ) := by
    rw [← hphase, Real.cos_sub]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      he, hi, hjr, hji]
    ring
  have hzim : (E * star J).im = f * Real.sin (2 * θ) := by
    rw [← hphase, Real.sin_sub]
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      he, hi, hjr, hji]
    ring
  change qV E J (g * Real.sin ((n - 3) * θ + α + β)) h = _
  simp only [qV, he, hi, hji, hzre, hzim, qH, φ₀, φ₁]
  ring
theorem cubicPhaseTest_as_sextic (n α β f g θ : ℝ) :
    qH n α β f g θ =
      qk
        (g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
          4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3)
        (2 * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β))
        (f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2))
        (4 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β))
        (4 * f * Real.cos (2 * θ)) := by
  funext h
  dsimp [qH, qk]
  ring
theorem cubicPhase_height_coeff_bounds (n α β f g θ : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) ≤ f ^ 2 ∧
    |4 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β)| ≤ 4 * g ∧
    4 * f * Real.cos (2 * θ) ≤ 4 * f := by
  constructor
  · have hs : Real.sin (2 * θ) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * θ), sq_nonneg (Real.cos (2 * θ))]
    calc
      _ ≤ f ^ 2 * 1 := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (Real.sin ((n - 2) * θ + α))]) (sq_nonneg f)
      _ = _ := mul_one _
  constructor
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * g)]
    calc
      4 * g * |Real.cos (n * θ + α)| * |Real.sin ((n - 3) * θ + α + β)| ≤
          (4 * g * 1) * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = 4 * g := by ring
  · simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * θ))
      (show 0 ≤ 4 * f by positivity)
end EHP
end
section
open scoped BigOperators
namespace EHP
def qR : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((qR n).2, -(qR n).1)
theorem zf (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((qR n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((qR            n).2 : ℝ) := by
  induction n with
  | zero => simp [qR]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, qR, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩
def zd (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((qR k).1 : ℝ) * x ^ k / (k.factorial : ℝ)
def ze (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((qR k).2 : ℝ) * x ^ k / (k.factorial : ℝ)
theorem zU (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y| ≤ 1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)| ≤
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ) ≠ x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)
theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - zd        n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [zd, (zf _).1] using
    zU Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))
theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - ze        n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [ze, (zf _).2] using
    zU Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ ≤ zd n y) (hb : zd n y ≤ b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ e)
    (hδ : |x - y| ≤ δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith
theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ ≤ ze n y) (hb : ze n y ≤ b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ e)
    (hδ : |x - y| ≤ δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith
end EHP
end
section
namespace EHP
theorem zW :
    |Real.pi / 256 - (314159265358979323846 : ℝ) / 25600000000000000000000| ≤
      1 / 10000000000000000000000 := by
  rw [abs_le]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
theorem zI :
    Real.sin (Real.pi / 256) ∈ Set.Icc
      ((14148120384212744 : ℝ) / 1152921504606846976)
      ((14148120384212745 : ℝ) / 1152921504606846976) := by
  apply sin_mem_of_taylor_center 8 _
    ((314159265358979323846 : ℝ) / 25600000000000000000000) _ _
    (1 / 10000000000000000000000) (1 / 10000000000000000000000)
  · norm_num [zd, Finset.sum_range_succ, qR, Nat.factorial]
  · norm_num [zd, Finset.sum_range_succ, qR, Nat.factorial]
  · norm_num [Nat.factorial]
  · exact zW
theorem zM :
    Real.cos (Real.pi / 256) ∈ Set.Icc
      ((1152834691737939371 : ℝ) / 1152921504606846976)
      ((1152834691737939372 : ℝ) / 1152921504606846976) := by
  apply cos_mem_of_taylor_center 8 _
    ((314159265358979323846 : ℝ) / 25600000000000000000000) _ _
    (1 / 10000000000000000000000) (1 / 10000000000000000000000)
  · norm_num [ze, Finset.sum_range_succ, qR, Nat.factorial]
  · norm_num [ze, Finset.sum_range_succ, qR, Nat.factorial]
  · norm_num [Nat.factorial]
  · exact zW
end EHP
end
section
open Inclusion
namespace EHP
def zH (I : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      .Icc (IntervalDyadicReal.rat lo.toRat prec).lb
        (IntervalDyadicReal.rat hi.toRat prec).ub
  | _, _ => .univ _
theorem qz (I : DInterval Dyadic) (prec : ℕ)
    (x : ℝ) (hx : x ∈ I) : x ∈ zH                  I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact DInterval.mem_map_univ Dyadic.toReal x
  | coe lo =>
    cases hi with
    | top => exact DInterval.mem_map_univ Dyadic.toReal x
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hlo : lo.toReal ∈ (IntervalDyadicReal.rat lo.toRat prec).map Dyadic.toReal :=
        IntervalDyadicReal.ratCast_mem lo.toRat prec
      have hhi : hi.toReal ∈ (IntervalDyadicReal.rat hi.toRat prec).map Dyadic.toReal :=
        IntervalDyadicReal.ratCast_mem hi.toRat prec
      exact DInterval.mem_Icc_of_le hlo hb.1 hb.2 hhi
end EHP
end
section
open Inclusion
namespace EHP
def qs : DInterval Dyadic :=
  .Icc (Dyadic.ofIntWithPrec 14148120384212744 60)
    (Dyadic.ofIntWithPrec 14148120384212745 60)
def ql : DInterval Dyadic :=
  .Icc (Dyadic.ofIntWithPrec 1152834691737939371 60)
    (Dyadic.ofIntWithPrec 1152834691737939372 60)
theorem qi                        : Real.sin (Real.pi / 256) ∈ qs                := by
  apply DInterval.mem_map_Icc Dyadic.toReal
  · convert zI.1 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  · convert zI.2 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
theorem qb                          : Real.cos (Real.pi / 256) ∈ ql                  := by
  apply DInterval.mem_map_Icc Dyadic.toReal
  · convert zM.1 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  · convert zM.2 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
def zo : ℕ → DInterval Dyadic × DInterval Dyadic
  | 0 => (.singleton 0, .singleton 1)
  | n + 1 =>
    let z := zo n
    (zH ((z.1.mul ql).add (z.2.mul qs)) 60,
      zH ((z.2.mul ql).sub (z.1.mul qs)) 60)
theorem trigGrid_correct (n : ℕ) :
    Real.sin ((n : ℝ) * Real.pi / 256) ∈ (zo n).1 ∧
    Real.cos ((n : ℝ) * Real.pi / 256) ∈ (zo       n).2 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, Real.cos_zero, zo]
    constructor
    · change (0 : ℝ) ∈ (DInterval.singleton (0 : Dyadic)).map Dyadic.toReal
      convert DInterval.mem_map_singleton (0 : Dyadic) Dyadic.toReal using 1
      norm_num [Dyadic.toReal]
    · change (1 : ℝ) ∈ (DInterval.singleton (1 : Dyadic)).map Dyadic.toReal
      convert DInterval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
      change (1 : ℝ) = ((1 : ℚ) : ℝ)
      norm_num
  | succ n ih =>
    have heq : ((n + 1 : ℕ) : ℝ) * Real.pi / 256 =
        (n : ℝ) * Real.pi / 256 + Real.pi / 256 := by push_cast; ring
    rw [heq, Real.sin_add, Real.cos_add]
    exact ⟨qz _ 60 _ (IntervalDyadicReal.add_mem
      (IntervalDyadicReal.mul_mem ih.1 qb)
      (IntervalDyadicReal.mul_mem ih.2 qi)),
      qz _ 60 _ (IntervalDyadicReal.sub_mem
        (IntervalDyadicReal.mul_mem ih.2 qb)
        (IntervalDyadicReal.mul_mem ih.1 qi))⟩
end EHP
end
section
open Inclusion
namespace EHP
structure ComplexDyadicInterval where
  re : DInterval Dyadic
  im : DInterval Dyadic
namespace ComplexDyadicInterval
def Contains (I : ComplexDyadicInterval) (z : ℂ) : Prop := z.re ∈ I.re ∧ z.im ∈ I.im
def mul (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im), (I.re.mul J.im).add (I.im.mul J.re)⟩
def conjugate (I : ComplexDyadicInterval) : ComplexDyadicInterval := ⟨I.re, I.im.neg⟩
theorem mul_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.mul J).Contains (z * w) := by
  simp only [Contains, mul, Complex.mul_re, Complex.mul_im]
  exact ⟨IntervalDyadicReal.sub_mem (IntervalDyadicReal.mul_mem hz.1 hw.1)
      (IntervalDyadicReal.mul_mem hz.2 hw.2),
    IntervalDyadicReal.add_mem (IntervalDyadicReal.mul_mem hz.1 hw.2)
      (IntervalDyadicReal.mul_mem hz.2 hw.1)⟩
theorem conjugate_correct (I : ComplexDyadicInterval) (z : ℂ)
    (hz : I.Contains z) : I.conjugate.Contains (star z) :=
  ⟨hz.1, IntervalDyadicReal.neg_mem hz.2⟩
end ComplexDyadicInterval
end EHP
end
section
open Inclusion
namespace EHP
def zB (x : ℚ) (prec : ℕ) : ℚ :=
  (Nat.sqrt ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊ : ℚ) / (2 : ℚ) ^ prec
def zA (x : ℚ) (prec : ℕ) : ℚ :=
  ((Nat.sqrt ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊ : ℚ) + 1) / (2 : ℚ) ^ prec
theorem za (x : ℚ) (hx : 0 ≤ x) (prec : ℕ) :
    (zB x prec : ℝ) ≤ Real.sqrt (x : ℝ) ∧
      Real.sqrt (x : ℝ) ≤ (zA                x prec : ℝ) := by
  let N := ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊
  let m := Nat.sqrt N
  let S : ℝ := (2 : ℝ) ^ prec
  have hS : 0 < S := by dsimp [S]; positivity
  have hN : (N : ℝ) ≤ (x : ℝ) * S ^ 2 := by
    have H : (N : ℚ) ≤ x * ((2 : ℚ) ^ prec) ^ 2 :=
      Nat.floor_le (mul_nonneg hx (sq_nonneg ((2 : ℚ) ^ prec)))
    have H' : ((N : ℚ) : ℝ) ≤ ((x * ((2 : ℚ) ^ prec) ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr H
    simpa only [S, Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using H'
  have hN' : (x : ℝ) * S ^ 2 < (N : ℝ) + 1 := by
    have H : x * ((2 : ℚ) ^ prec) ^ 2 < (N : ℚ) + 1 :=
      Nat.lt_floor_add_one (x * ((2 : ℚ) ^ prec) ^ (2 : ℕ))
    have H' : ((x * ((2 : ℚ) ^ prec) ^ 2 : ℚ) : ℝ) < (((N : ℚ) + 1 : ℚ) : ℝ) := Rat.cast_lt.mpr H
    simpa only [S, Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_one] using H'
  have hm : (m : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hm' : (N : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.succ_le_succ_sqrt' N
  constructor
  · simp only [zB, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    change (m : ℝ) / S ≤ Real.sqrt (x : ℝ)
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hS)]
    exact hm.trans hN
  · simp only [zA, Rat.cast_div, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    change Real.sqrt (x : ℝ) ≤ ((m : ℝ) + 1) / S
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hS)]
    exact hN'.le.trans hm'
def qX (I : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      .Icc (IntervalDyadicReal.rat (zB (max 0 lo.toRat) prec) prec).lb
        (IntervalDyadicReal.rat (zA (max 0 hi.toRat) prec) prec).ub
  | _, _ => .univ _
theorem zR                     (x : ℝ) : Real.sqrt (max 0 x) = Real.sqrt x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
  · rw [max_eq_left (le_of_not_ge hx), Real.sqrt_zero,
      Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
theorem qL (I : DInterval Dyadic) (prec : ℕ) (x : ℝ)
    (hx : x ∈ I) : Real.sqrt x ∈ qX                 I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact DInterval.mem_map_univ Dyadic.toReal _
  | coe lo =>
    cases hi with
    | top => exact DInterval.mem_map_univ Dyadic.toReal _
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hlo := (za (max 0 lo.toRat) (le_max_left _ _) prec).1
      have hhi := (za (max 0 hi.toRat) (le_max_left _ _) prec).2
      have hmaxlo : Real.sqrt ((max 0 lo.toRat : ℚ) : ℝ) = Real.sqrt lo.toReal := by
        simp only [Rat.cast_max, Rat.cast_zero]
        exact zR _
      have hmaxhi : Real.sqrt ((max 0 hi.toRat : ℚ) : ℝ) = Real.sqrt hi.toReal := by
        simp only [Rat.cast_max, Rat.cast_zero]
        exact zR _
      rw [hmaxlo] at hlo
      rw [hmaxhi] at hhi
      have hl := hlo.trans (Real.sqrt_le_sqrt hb.1)
      have hh := (Real.sqrt_le_sqrt hb.2).trans hhi
      exact DInterval.mem_Icc_of_le
        (IntervalDyadicReal.ratCast_mem (zB (max 0 lo.toRat) prec) prec)
        hl hh
        (IntervalDyadicReal.ratCast_mem (zA (max 0 hi.toRat) prec) prec)
end EHP
end
section
open Inclusion
namespace EHP
def qa (I : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      if 0 < lo.toRat then
        .Icc (IntervalDyadicReal.rat hi.toRat⁻¹ prec).lb
          (IntervalDyadicReal.rat lo.toRat⁻¹ prec).ub
      else .univ _
  | _, _ => .univ _
theorem qh (I : DInterval Dyadic) (prec : ℕ) (x : ℝ)
    (hx : x ∈ I) : x⁻¹ ∈ qa                      I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact DInterval.mem_map_univ Dyadic.toReal _
  | coe lo =>
    cases hi with
    | top => exact DInterval.mem_map_univ Dyadic.toReal _
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      dsimp only [qa]
      split_ifs with hpos
      · have hlo : 0 < lo.toReal := Rat.cast_pos.mpr hpos
        have hxpos : 0 < x := hlo.trans_le hb.1
        have hlow : ((hi.toRat⁻¹ : ℚ) : ℝ) ≤ x⁻¹ := by
          rw [Rat.cast_inv]
          exact inv_anti₀ hxpos hb.2
        have hupp : x⁻¹ ≤ ((lo.toRat⁻¹ : ℚ) : ℝ) := by
          rw [Rat.cast_inv]
          exact inv_anti₀ hlo hb.1
        exact DInterval.mem_Icc_of_le
          (IntervalDyadicReal.ratCast_mem hi.toRat⁻¹ prec) hlow hupp
          (IntervalDyadicReal.ratCast_mem lo.toRat⁻¹ prec)
      · exact DInterval.mem_map_univ Dyadic.toReal _
end EHP
end
section
open Inclusion
namespace EHP.ComplexDyadicInterval
def add (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨I.re.add J.re, I.im.add J.im⟩
def sub (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨I.re.sub J.re, I.im.sub J.im⟩
def neg (I : ComplexDyadicInterval) : ComplexDyadicInterval := ⟨I.re.neg, I.im.neg⟩
def real (I : DInterval Dyadic) : ComplexDyadicInterval := ⟨I, .singleton 0⟩
def scale (I : ComplexDyadicInterval) (a : DInterval Dyadic) : ComplexDyadicInterval :=
  ⟨a.mul I.re, a.mul I.im⟩
def norm (I : ComplexDyadicInterval) (prec : ℕ) : DInterval Dyadic :=
  qX ((I.re.pow 2).add (I.im.pow 2)) prec
theorem add_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.add J).Contains (z + w) :=
  ⟨IntervalDyadicReal.add_mem hz.1 hw.1, IntervalDyadicReal.add_mem hz.2 hw.2⟩
theorem sub_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.sub J).Contains (z - w) :=
  ⟨IntervalDyadicReal.sub_mem hz.1 hw.1, IntervalDyadicReal.sub_mem hz.2 hw.2⟩
theorem neg_correct (I : ComplexDyadicInterval) (z : ℂ)
    (hz : I.Contains z) : I.neg.Contains (-z) :=
  ⟨IntervalDyadicReal.neg_mem hz.1, IntervalDyadicReal.neg_mem hz.2⟩
theorem real_correct (I : DInterval Dyadic) (x : ℝ) (hx : x ∈ I) :
    (real I).Contains (x : ℂ) := by
  refine ⟨hx, ?_⟩
  change (0 : ℝ) ∈ (DInterval.singleton (0 : Dyadic)).map Dyadic.toReal
  convert DInterval.mem_map_singleton (0 : Dyadic) Dyadic.toReal using 1 <;> norm_num [Dyadic.toReal]
theorem parts_correct (I J : DInterval Dyadic) (x y : ℝ) (hx : x ∈ I) (hy : y ∈ J) :
    (ComplexDyadicInterval.mk I J).Contains ((x : ℂ) + Complex.I * (y : ℂ)) := by
  simpa only [Contains, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, sub_zero, add_zero, zero_add] using And.intro hx hy
theorem scale_correct (I : ComplexDyadicInterval) (J : DInterval Dyadic) (z : ℂ) (x : ℝ)
    (hz : I.Contains z) (hx : x ∈ J) : (I.scale J).Contains ((x : ℂ) * z) := by
  simpa only [Contains, scale, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] using
    And.intro (IntervalDyadicReal.mul_mem hx hz.1) (IntervalDyadicReal.mul_mem hx hz.2)
theorem norm_correct (I : ComplexDyadicInterval) (z : ℂ) (hz : I.Contains z) (prec : ℕ) :
    ‖z‖ ∈ I.norm prec := by
  have H := qL ((I.re.pow 2).add (I.im.pow 2)) prec
    (z.re ^ 2 + z.im ^ 2)
    (IntervalDyadicReal.add_mem (IntervalDyadicReal.pow_mem 2 hz.1)
      (IntervalDyadicReal.pow_mem 2 hz.2))
  have hs : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm z).symm
  rw [hs, Real.sqrt_sq (norm_nonneg z)] at H
  exact H
end EHP.ComplexDyadicInterval
end
section
open Inclusion
namespace EHP
def zX (I : DInterval Dyadic) (lo hi : Dyadic) : Bool :=
  match I.lb, I.ub with
  | some a, some b => decide (lo.toRat ≤ a.toRat ∧ b.toRat ≤ hi.toRat)
  | _, _ => false
theorem dyadicEnclosureCheck_sound (I : DInterval Dyadic) (lo hi : Dyadic)
    (hcheck : zX I lo hi = true) (x : ℝ) (hx : x ∈ I) :
    x ∈ (DInterval.Icc lo hi : DInterval Dyadic) := by
  rcases I with ⟨a, b⟩
  cases a with
  | bot => exact False.elim (Bool.false_ne_true hcheck)
  | coe a =>
    cases b with
    | top => exact False.elim (Bool.false_ne_true hcheck)
    | coe b =>
      have hab : a.toReal ≤ x ∧ x ≤ b.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hc : lo.toRat ≤ a.toRat ∧ b.toRat ≤ hi.toRat := of_decide_eq_true hcheck
      exact DInterval.mem_map_Icc Dyadic.toReal
        ((Rat.cast_le.mpr hc.1).trans hab.1) (hab.2.trans (Rat.cast_le.mpr hc.2))
def qd (I J : DInterval Dyadic) : Bool :=
  match J.lb, J.ub with
  | some lo, some hi => zX I lo hi
  | _, _ => false
theorem qW (I J : DInterval Dyadic)
    (hcheck : qd                     I J = true) (x : ℝ) (hx : x ∈ I) : x ∈ J := by
  rcases J with ⟨lo, hi⟩
  cases lo with
  | bot => exact False.elim (Bool.false_ne_true hcheck)
  | coe lo =>
    cases hi with
    | top => exact False.elim (Bool.false_ne_true hcheck)
    | coe hi => exact dyadicEnclosureCheck_sound I lo hi hcheck x hx
end EHP
end
section
open Inclusion
namespace EHP
def qA (a b : DInterval Dyadic × DInterval Dyadic) : Bool :=
  qd ((a.1.mul ql).add (a.2.mul qs)) b.1 &&
  qd ((a.2.mul ql).sub (a.1.mul qs)) b.2
def qB (k : ℕ) (a : DInterval Dyadic × DInterval Dyadic) : Prop :=
  Real.sin ((k : ℝ) * Real.pi / 256) ∈ a.1 ∧
    Real.cos ((k : ℝ) * Real.pi / 256) ∈ a.2
theorem qC (k : ℕ) (a b : DInterval Dyadic × DInterval Dyadic)
    (ha : qB k a) (hcheck : qA a b = true) :
    qB               (k + 1) b := by
  simp only [qA, Bool.and_eq_true] at hcheck
  have heq : ((k + 1 : ℕ) : ℝ) * Real.pi / 256 =
      (k : ℝ) * Real.pi / 256 + Real.pi / 256 := by push_cast; ring
  unfold qB
  rw [heq, Real.sin_add, Real.cos_add]
  exact ⟨qW _ _ hcheck.1 _
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.mul_mem ha.1 qb)
        (IntervalDyadicReal.mul_mem ha.2 qi)),
    qW _ _ hcheck.2 _
      (IntervalDyadicReal.sub_mem
        (IntervalDyadicReal.mul_mem ha.2 qb)
        (IntervalDyadicReal.mul_mem ha.1 qi))⟩
theorem trigWitness_zero : qB               0 (.singleton 0, .singleton 1) := by
  exact trigGrid_correct 0
theorem complex_exp_from_trigWitness (k : ℕ) (a : DInterval Dyadic × DInterval Dyadic)
    (ha : qB (k % 512) a) :
    (ComplexDyadicInterval.mk a.2 a.1).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I)) := by
  change _ ∈ a.2 ∧ _ ∈ a.1
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hk : (k : ℝ) = (k % 512 : ℕ) + 512 * (k / 512 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 512).symm
  have he : (k : ℝ) * Real.pi / 256 =
      ((k % 512 : ℕ) : ℝ) * Real.pi / 256 + ((k / 512 : ℕ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [hk]
    ring
  rw [he, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact ⟨ha.2, ha.1⟩
end EHP
end
section
open Inclusion
namespace EHP.TrigTable
def te000 : DInterval Dyadic × DInterval Dyadic := (.singleton 0, .singleton 1)
theorem tv000 : qB 0 te000 := trigWitness_zero
def te001 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 14148120384212744 60) (dP 14148120384212745 60)), (.Icc (dP 1152834691737939371 60) (dP 1152834691737939372 60)))
theorem ts001 : qA                   te000 te001 = true := by decide +kernel
theorem tv001 : qB 1 te001 :=
  qC 0 te000 te001 tv000 ts001
def te002 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 28294110113536502 60) (dP 28294110113536506 60)), (.Icc (dP 1152574266204915291 60) (dP 1152574266204915295 60)))
theorem ts002 : qA                   te001 te002 = true := by decide +kernel
theorem tv002 : qB 2 te002 :=
  qC 1 te001 te002 tv001 ts002
def te003 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 42435838853951077 60) (dP 42435838853951084 60)), (.Icc (dP 1152140267226902090 60) (dP 1152140267226902097 60)))
theorem ts003 : qA                   te002 te003 = true := by decide +kernel
theorem tv003 : qB 3 te003 :=
  qC 2 te002 te003 tv002 ts003
def te004 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 56571176913125529 60) (dP 56571176913125539 60)), (.Icc (dP 1151532760162549484 60) (dP 1151532760162549494 60)))
theorem ts004 : qA                   te003 te004 = true := by decide +kernel
theorem tv004 : qB 4 te004 :=
  qC 3 te003 te004 tv003 ts004
def te005 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 70697995561142007 60) (dP 70697995561142020 60)), (.Icc (dP 1150751836500186776 60) (dP 1150751836500186789 60)))
theorem ts005 : qA                   te004 te005 = true := by decide +kernel
theorem tv005 : qB 5 te005 :=
  qC 4 te004 te005 tv004 ts005
def te006 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 84814167351074642 60) (dP 84814167351074659 60)), (.Icc (dP 1149797613844045057 60) (dP 1149797613844045073 60)))
theorem ts006 : qA                   te005 te006 = true := by decide +kernel
theorem tv006 : qB 6 te006 :=
  qC 5 te005 te006 tv005 ts006
def te007 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 98917566439375231 60) (dP 98917566439375251 60)), (.Icc (dP 1148670235896546434 60) (dP 1148670235896546453 60)))
theorem ts007 : qA                   te006 te007 = true := by decide +kernel
theorem tv007 : qB 7 te007 :=
  qC 6 te006 te007 tv006 ts007
def te008 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 113006068906017455 60) (dP 113006068906017478 60)), (.Icc (dP 1147369872436662978 60) (dP 1147369872436663000 60)))
theorem ts008 : qA                   te007 te008 = true := by decide +kernel
theorem tv008 : qB 8 te008 :=
  qC 7 te007 te008 tv007 ts008
def te009 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 127077553074351422 60) (dP 127077553074351448 60)), (.Icc (dP 1145896719294348635 60) (dP 1145896719294348660 60)))
theorem ts009 : qA                   te008 te009 = true := by decide +kernel
theorem tv009 : qB 9 te009 :=
  qC 8 te008 te009 tv008 ts009
def te010 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 141129899830620368 60) (dP 141129899830620397 60)), (.Icc (dP 1144250998321047955 60) (dP 1144250998321047983 60)))
theorem ts010 : qA                   te009 te010 = true := by decide +kernel
theorem tv010 : qB 10 te010 :=
  qC 9 te009 te010 tv009 ts010
def te011 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 155160992943091393 60) (dP 155160992943091425 60)), (.Icc (dP 1142432957356286079 60) (dP 1142432957356286111 60)))
theorem ts011 : qA                   te010 te011 = true := by decide +kernel
theorem tv011 : qB 11 te011 :=
  qC 10 te010 te011 tv010 ts011
def te012 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 169168719380752174 60) (dP 169168719380752209 60)), (.Icc (dP 1140442870190345020 60) (dP 1140442870190345055 60)))
theorem ts012 : qA                   te011 te012 = true := by decide +kernel
theorem tv012 : qB 12 te012 :=
  qC 11 te011 te012 tv011 ts012
def te013 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 183150969631525666 60) (dP 183150969631525706 60)), (.Icc (dP 1138281036523031853 60) (dP 1138281036523031892 60)))
theorem ts013 : qA                   te012 te013 = true := by decide +kernel
theorem tv013 : qB 13 te013 :=
  qC 12 te012 te013 tv012 ts013
def te014 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 197105638019954863 60) (dP 197105638019954907 60)), (.Icc (dP 1135947781918545026 60) (dP 1135947781918545069 60)))
theorem ts014 : qA                   te013 te014 = true := by decide +kernel
theorem tv014 : qB 14 te014 :=
  qC 13 te013 te014 tv013 ts014
def te015 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 211030623024309771 60) (dP 211030623024309819 60)), (.Icc (dP 1133443457756445590 60) (dP 1133443457756445636 60)))
theorem ts015 : qA                   te014 te015 = true := by decide +kernel
theorem tv015 : qB 15 te015 :=
  qC 14 te014 te015 tv014 ts015
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te016 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 224923827593068854 60) (dP 224923827593068906 60)), (.Icc (dP 1130768441178740729 60) (dP 1130768441178740778 60)))
theorem ts016 : qA                   te015 te016 = true := by decide +kernel
theorem tv016 : qB 16 te016 :=
  qC 15 te015 te016 tv015 ts016
def te017 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 238783159460727281 60) (dP 238783159460727336 60)), (.Icc (dP 1127923135033087560 60) (dP 1127923135033087613 60)))
theorem ts017 : qA                   te016 te017 = true := by decide +kernel
theorem tv017 : qB 17 te017 :=
  qC 16 te016 te017 tv016 ts017
def te018 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 252606531462884411 60) (dP 252606531462884469 60)), (.Icc (dP 1124907967812125762 60) (dP 1124907967812125819 60)))
theorem ts018 : qA                   te017 te018 = true := by decide +kernel
theorem tv018 : qB 18 te018 :=
  qC 17 te017 te018 tv017 ts018
def te019 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 266391861850563076 60) (dP 266391861850563139 60)), (.Icc (dP 1121723393588948154 60) (dP 1121723393588948215 60)))
theorem ts019 : qA                   te018 te019 = true := by decide +kernel
theorem tv019 : qB 19 te019 :=
  qC 18 te018 te019 tv018 ts019
def te020 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 280137074603713323 60) (dP 280137074603713391 60)), (.Icc (dP 1118369891948718961 60) (dP 1118369891948719026 60)))
theorem ts020 : qA                   te019 te020 = true := by decide +kernel
theorem tv020 : qB 20 te020 :=
  qC 19 te019 te020 tv019 ts020
def te021 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 293840099743853394 60) (dP 293840099743853466 60)), (.Icc (dP 1114847967916450054 60) (dP 1114847967916450123 60)))
theorem ts021 : qA                   te020 te021 = true := by decide +kernel
theorem tv021 : qB 21 te021 :=
  qC 20 te020 te021 tv020 ts021
def te022 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 307498873645800872 60) (dP 307498873645800948 60)), (.Icc (dP 1111158151880946038 60) (dP 1111158151880946111 60)))
theorem ts022 : qA                   te021 te022 = true := by decide +kernel
theorem tv022 : qB 22 te022 :=
  qC 21 te021 te022 tv021 ts022
def te023 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 321111339348447042 60) (dP 321111339348447122 60)), (.Icc (dP 1107300999514929650 60) (dP 1107300999514929727 60)))
theorem ts023 : qA                   te022 te023 = true := by decide +kernel
theorem tv023 : qB 23 te023 :=
  qC 22 te022 te023 tv022 ts023
def te024 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 334675446864527669 60) (dP 334675446864527753 60)), (.Icc (dP 1103277091691359490 60) (dP 1103277091691359571 60)))
theorem ts024 : qA                   te023 te024 = true := by decide +kernel
theorem tv024 : qB 24 te024 :=
  qC 23 te023 te024 tv023 ts024
def te025 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 348189153489343540 60) (dP 348189153489343629 60)), (.Icc (dP 1099087034395952692 60) (dP 1099087034395952778 60)))
theorem ts025 : qA                   te024 te025 = true := by decide +kernel
theorem tv025 : qB 25 te025 :=
  qC 24 te024 te025 tv024 ts025
def te026 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 361650424108384278 60) (dP 361650424108384371 60)), (.Icc (dP 1094731458635925702 60) (dP 1094731458635925793 60)))
theorem ts026 : qA                   te025 te026 = true := by decide +kernel
theorem tv026 : qB 26 te026 :=
  qC 25 te025 te026 tv025 ts026
def te027 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 375057231503809100 60) (dP 375057231503809197 60)), (.Icc (dP 1090211020344966914 60) (dP 1090211020344967009 60)))
theorem ts027 : qA                   te026 te027 = true := by decide +kernel
theorem tv027 : qB 27 te027 :=
  qC 26 te026 te027 tv026 ts027
def te028 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 388407556659738367 60) (dP 388407556659738470 60)), (.Icc (dP 1085526400284455466 60) (dP 1085526400284455566 60)))
theorem ts028 : qA                   te027 te028 = true := by decide +kernel
theorem tv028 : qB 28 te028 :=
  qC 27 te027 te028 tv027 ts028
def te029 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 401699389066309953 60) (dP 401699389066310061 60)), (.Icc (dP 1080678303940941085 60) (dP 1080678303940941190 60)))
theorem ts029 : qA                   te028 te029 = true := by decide +kernel
theorem tv029 : qB 29 te029 :=
  qC 28 te028 te029 tv028 ts029
def te030 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 414930727022454630 60) (dP 414930727022454742 60)), (.Icc (dP 1075667461419900405 60) (dP 1075667461419900515 60)))
theorem ts030 : qA                   te029 te030 = true := by decide +kernel
theorem tv030 : qB 30 te030 :=
  qC 29 te029 te030 tv029 ts030
def te031 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 428099577937344888 60) (dP 428099577937345004 60)), (.Icc (dP 1070494627335785768 60) (dP 1070494627335785882 60)))
theorem ts031 : qA                   te030 te031 = true := by decide +kernel
theorem tv031 : qB 31 te031 :=
  qC 30 te030 te031 tv030 ts031
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te032 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 441203958630471785 60) (dP 441203958630471906 60)), (.Icc (dP 1065160580698383061 60) (dP 1065160580698383180 60)))
theorem ts032 : qA                   te031 te032 = true := by decide +kernel
theorem tv032 : qB 32 te032 :=
  qC 31 te031 te032 tv031 ts032
def te033 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 454241895630304637 60) (dP 454241895630304763 60)), (.Icc (dP 1059666124795495712 60) (dP 1059666124795495836 60)))
theorem ts033 : qA                   te032 te033 = true := by decide +kernel
theorem tv033 : qB 33 te033 :=
  qC 32 te032 te033 tv032 ts033
def te034 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 467211425471488570 60) (dP 467211425471488701 60)), (.Icc (dP 1054012087071972499 60) (dP 1054012087071972628 60)))
theorem ts034 : qA                   te033 te034 = true := by decide +kernel
theorem tv034 : qB 34 te034 :=
  qC 33 te033 te034 tv033 ts034
def te035 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 480110594990535183 60) (dP 480110594990535318 60)), (.Icc (dP 1048199319005097398 60) (dP 1048199319005097532 60)))
theorem ts035 : qA                   te034 te035 = true := by decide +kernel
theorem tv035 : qB 35 te035 :=
  qC 34 te034 te035 tv034 ts035
def te036 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 492937461619961781 60) (dP 492937461619961920 60)), (.Icc (dP 1042228695976360240 60) (dP 1042228695976360379 60)))
theorem ts036 : qA                   te035 te036 = true := by decide +kernel
theorem tv036 : qB 36 te036 :=
  qC 35 te035 te036 tv035 ts036
def te037 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 505690093680834896 60) (dP 505690093680835039 60)), (.Icc (dP 1036101117139627476 60) (dP 1036101117139627619 60)))
theorem ts037 : qA                   te036 te037 = true := by decide +kernel
theorem tv037 : qB 37 te037 :=
  qC 36 te036 te037 tv036 ts037
def te038 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 518366570673674027 60) (dP 518366570673674175 60)), (.Icc (dP 1029817505285732910 60) (dP 1029817505285733058 60)))
theorem ts038 : qA                   te037 te038 = true := by decide +kernel
theorem tv038 : qB 38 te038 :=
  qC 37 te037 te038 tv037 ts038
def te039 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 530964983567671800 60) (dP 530964983567671953 60)), (.Icc (dP 1023378806703508799 60) (dP 1023378806703508952 60)))
theorem ts039 : qA                   te038 te039 = true := by decide +kernel
theorem tv039 : qB 39 te039 :=
  qC 38 te038 te039 tv038 ts039
def te040 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 543483435088186983 60) (dP 543483435088187142 60)), (.Icc (dP 1016785991037278231 60) (dP 1016785991037278389 60)))
theorem ts040 : qA                   te039 te040 = true := by decide +kernel
theorem tv040 : qB 40 te040 :=
  qC 39 te039 te040 tv039 ts040
def te041 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 555920040002467070 60) (dP 555920040002467235 60)), (.Icc (dP 1010040051140830259 60) (dP 1010040051140830421 60)))
theorem ts041 : qA                   te040 te041 = true := by decide +kernel
theorem tv041 : qB 41 te041 :=
  qC 40 te040 te041 tv040 ts041
def te042 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 568272925403557399 60) (dP 568272925403557570 60)), (.Icc (dP 1003142002927899770 60) (dP 1003142002927899936 60)))
theorem ts042 : qA                   te041 te042 = true := by decide +kernel
theorem tv042 : qB 42 te042 :=
  qC 41 te041 te042 tv041 ts042
def te043 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 580540230992354050 60) (dP 580540230992354226 60)), (.Icc (dP 996092885219174615 60) (dP 996092885219174787 60)))
theorem ts043 : qA                   te042 te043 = true := by decide +kernel
theorem tv043 : qB 43 te043 :=
  qC 42 te042 te043 tv042 ts043
def te044 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 592720109357758045 60) (dP 592720109357758227 60)), (.Icc (dP 988893759585853037 60) (dP 988893759585853215 60)))
theorem ts044 : qA                   te043 te044 = true := by decide +kernel
theorem tv044 : qB 44 te044 :=
  qC 43 te043 te044 tv043 ts044
def te045 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 604810726254888669 60) (dP 604810726254888857 60)), (.Icc (dP 981545710189774949 60) (dP 981545710189775132 60)))
theorem ts045 : qA                   te044 te045 = true := by decide +kernel
theorem tv045 : qB 45 te045 :=
  qC 44 te044 te045 tv044 ts045
def te046 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 616810260881313997 60) (dP 616810260881314191 60)), (.Icc (dP 974049843620151149 60) (dP 974049843620151338 60)))
theorem ts046 : qA                   te045 te046 = true := by decide +kernel
theorem tv046 : qB 46 te046 :=
  qC 45 te045 te046 tv045 ts046
def te047 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 628716906151257048 60) (dP 628716906151257248 60)), (.Icc (dP 966407288726915060 60) (dP 966407288726915255 60)))
theorem ts047 : qA                   te046 te047 = true := by decide +kernel
theorem tv047 : qB 47 te047 :=
  qC 46 te046 te047 tv046 ts047
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te048 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 640528868967736251 60) (dP 640528868967736457 60)), (.Icc (dP 958619196450722076 60) (dP 958619196450722276 60)))
theorem ts048 : qA                   te047 te048 = true := by decide +kernel
theorem tv048 : qB 48 te048 :=
  qC 47 te047 te048 tv047 ts048
def te049 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 652244370492599258 60) (dP 652244370492599470 60)), (.Icc (dP 950686739649622137 60) (dP 950686739649622343 60)))
theorem ts049 : qA                   te048 te049 = true := by decide +kernel
theorem tv049 : qB 49 te049 :=
  qC 48 te048 te049 tv048 ts049
def te050 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 663861646414409427 60) (dP 663861646414409644 60)), (.Icc (dP 942611112922431620 60) (dP 942611112922431832 60)))
theorem ts050 : qA                   te049 te050 = true := by decide +kernel
theorem tv050 : qB 50 te050 :=
  qC 49 te049 te050 tv049 ts050
def te051 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 675378947214144631 60) (dP 675378947214144854 60)), (.Icc (dP 934393532428831149 60) (dP 934393532428831367 60)))
theorem ts051 : qA                   te050 te051 = true := by decide +kernel
theorem tv051 : qB 51 te051 :=
  qC 50 te050 te051 tv050 ts051
def te052 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 686794538428668393 60) (dP 686794538428668621 60)), (.Icc (dP 926035235706216425 60) (dP 926035235706216649 60)))
theorem ts052 : qA                   te051 te052 = true := by decide +kernel
theorem tv052 : qB 52 te052 :=
  qC 51 te051 te052 tv051 ts052
def te053 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 698106700911933649 60) (dP 698106700911933883 60)), (.Icc (dP 917537481483329641 60) (dP 917537481483329872 60)))
theorem ts053 : qA                   te052 te053 = true := by decide +kernel
theorem tv053 : qB 53 te053 :=
  qC 52 te052 te053 tv052 ts053
def te054 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 709313731093879823 60) (dP 709313731093880064 60)), (.Icc (dP 908901549490699568 60) (dP 908901549490699806 60)))
theorem ts054 : qA                   te053 te054 = true := by decide +kernel
theorem tv054 : qB 54 te054 :=
  qC 53 te053 te054 tv053 ts054
def te055 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 720413941236984212 60) (dP 720413941236984460 60)), (.Icc (dP 900128740267918842 60) (dP 900128740267919086 60)))
theorem ts055 : qA                   te054 te055 = true := by decide +kernel
theorem tv055 : qB 55 te055 :=
  qC 54 te054 te055 tv054 ts055
def te056 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 731405659690429045 60) (dP 731405659690429300 60)), (.Icc (dP 891220374967787485 60) (dP 891220374967787735 60)))
theorem ts056 : qA                   te055 te056 = true := by decide +kernel
theorem tv056 : qB 56 te056 :=
  qC 55 te055 te056 tv055 ts056
def te057 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 742287231141845952 60) (dP 742287231141846214 60)), (.Icc (dP 882177795157352154 60) (dP 882177795157352411 60)))
theorem ts057 : qA                   te056 te057 = true := by decide +kernel
theorem tv057 : qB 57 te057 :=
  qC 56 te056 te057 tv056 ts057
def te058 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 753057016866599915 60) (dP 753057016866600184 60)), (.Icc (dP 873002362615871077 60) (dP 873002362615871341 60)))
theorem ts058 : qA                   te057 te058 = true := by decide +kernel
theorem tv058 : qB 58 te058 :=
  qC 57 te057 te058 tv057 ts058
def te059 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 763713394974575172 60) (dP 763713394974575447 60)), (.Icc (dP 863695459129735109 60) (dP 863695459129735380 60)))
theorem ts059 : qA                   te058 te059 = true := by decide +kernel
theorem tv059 : qB 59 te059 :=
  qC 58 te058 te059 tv058 ts059
def te060 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 774254760654425900 60) (dP 774254760654426181 60)), (.Icc (dP 854258486284375781 60) (dP 854258486284376058 60)))
theorem ts060 : qA                   te059 te060 = true := by decide +kernel
theorem tv060 : qB 60 te060 :=
  qC 59 te059 te060 tv059 ts060
def te061 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 784679526415254904 60) (dP 784679526415255192 60)), (.Icc (dP 844692865253191689 60) (dP 844692865253191973 60)))
theorem ts061 : qA                   te060 te061 = true := by decide +kernel
theorem tv061 : qB 61 te061 :=
  qC 60 te060 te061 tv060 ts061
def te062 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 794986122325683905 60) (dP 794986122325684200 60)), (.Icc (dP 835000036583525010 60) (dP 835000036583525300 60)))
theorem ts062 : qA                   te061 te062 = true := by decide +kernel
theorem tv062 : qB 62 te062 :=
  qC 61 te061 te062 tv061 ts062
def te063 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 805172996250279432 60) (dP 805172996250279734 60)), (.Icc (dP 825181459979720369 60) (dP 825181459979720667 60)))
theorem ts063 : qA                   te062 te063 = true := by decide +kernel
theorem tv063 : qB 63 te063 :=
  qC 62 te062 te063 tv062 ts063
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te064 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 815238614083298707 60) (dP 815238614083299017 60)), (.Icc (dP 815238614083298737 60) (dP 815238614083299043 60)))
theorem ts064 : qA                   te063 te064 = true := by decide +kernel
theorem tv064 : qB 64 te064 :=
  qC 63 te063 te064 tv063 ts064
def te065 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 825181459979720331 60) (dP 825181459979720649 60)), (.Icc (dP 805172996250279454 60) (dP 805172996250279767 60)))
theorem ts065 : qA                   te064 te065 = true := by decide +kernel
theorem tv065 : qB 65 te065 :=
  qC 64 te064 te065 tv064 ts065
def te066 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 835000036583524964 60) (dP 835000036583525289 60)), (.Icc (dP 794986122325683919 60) (dP 794986122325684240 60)))
theorem ts066 : qA                   te065 te066 = true := by decide +kernel
theorem tv066 : qB 66 te066 :=
  qC 65 te065 te066 tv065 ts066
def te067 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 844692865253191636 60) (dP 844692865253191968 60)), (.Icc (dP 784679526415254911 60) (dP 784679526415255240 60)))
theorem ts067 : qA                   te066 te067 = true := by decide +kernel
theorem tv067 : qB 67 te067 :=
  qC 66 te066 te067 tv066 ts067
def te068 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 854258486284375722 60) (dP 854258486284376060 60)), (.Icc (dP 774254760654425900 60) (dP 774254760654426236 60)))
theorem ts068 : qA                   te067 te068 = true := by decide +kernel
theorem tv068 : qB 68 te068 :=
  qC 67 te067 te068 tv067 ts068
def te069 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 863695459129735043 60) (dP 863695459129735389 60)), (.Icc (dP 763713394974575165 60) (dP 763713394974575509 60)))
theorem ts069 : qA                   te068 te069 = true := by decide +kernel
theorem tv069 : qB 69 te069 :=
  qC 68 te068 te069 tv068 ts069
def te070 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 873002362615871004 60) (dP 873002362615871357 60)), (.Icc (dP 753057016866599902 60) (dP 753057016866600253 60)))
theorem ts070 : qA                   te069 te070 = true := by decide +kernel
theorem tv070 : qB 70 te070 :=
  qC 69 te069 te070 tv069 ts070
def te071 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 882177795157352073 60) (dP 882177795157352434 60)), (.Icc (dP 742287231141845932 60) (dP 742287231141846290 60)))
theorem ts071 : qA                   te070 te071 = true := by decide +kernel
theorem tv071 : qB 71 te071 :=
  qC 70 te070 te071 tv070 ts071
def te072 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 891220374967787397 60) (dP 891220374967787766 60)), (.Icc (dP 731405659690429018 60) (dP 731405659690429384 60)))
theorem ts072 : qA                   te071 te072 = true := by decide +kernel
theorem tv072 : qB 72 te072 :=
  qC 71 te071 te072 tv071 ts072
def te073 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 900128740267918747 60) (dP 900128740267919124 60)), (.Icc (dP 720413941236984177 60) (dP 720413941236984552 60)))
theorem ts073 : qA                   te072 te073 = true := by decide +kernel
theorem tv073 : qB 73 te073 :=
  qC 72 te072 te073 tv072 ts073
def te074 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 908901549490699465 60) (dP 908901549490699851 60)), (.Icc (dP 709313731093879780 60) (dP 709313731093880164 60)))
theorem ts074 : qA                   te073 te074 = true := by decide +kernel
theorem tv074 : qB 74 te074 :=
  qC 73 te073 te074 tv073 ts074
def te075 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 917537481483329530 60) (dP 917537481483329924 60)), (.Icc (dP 698106700911933598 60) (dP 698106700911933990 60)))
theorem ts075 : qA                   te074 te075 = true := by decide +kernel
theorem tv075 : qB 75 te075 :=
  qC 74 te074 te075 tv074 ts075
def te076 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 926035235706216306 60) (dP 926035235706216708 60)), (.Icc (dP 686794538428668334 60) (dP 686794538428668735 60)))
theorem ts076 : qA                   te075 te076 = true := by decide +kernel
theorem tv076 : qB 76 te076 :=
  qC 75 te075 te076 tv075 ts076
def te077 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 934393532428831023 60) (dP 934393532428831433 60)), (.Icc (dP 675378947214144565 60) (dP 675378947214144975 60)))
theorem ts077 : qA                   te076 te077 = true := by decide +kernel
theorem tv077 : qB 77 te077 :=
  qC 76 te076 te077 tv076 ts077
def te078 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 942611112922431486 60) (dP 942611112922431905 60)), (.Icc (dP 663861646414409354 60) (dP 663861646414409772 60)))
theorem ts078 : qA                   te077 te078 = true := by decide +kernel
theorem tv078 : qB 78 te078 :=
  qC 77 te077 te078 tv077 ts078
def te079 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 950686739649621996 60) (dP 950686739649622423 60)), (.Icc (dP 652244370492599179 60) (dP 652244370492599606 60)))
theorem ts079 : qA                   te078 te079 = true := by decide +kernel
theorem tv079 : qB 79 te079 :=
  qC 78 te078 te079 tv078 ts079
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te080 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 958619196450721928 60) (dP 958619196450722364 60)), (.Icc (dP 640528868967736165 60) (dP 640528868967736600 60)))
theorem ts080 : qA                   te079 te080 = true := by decide +kernel
theorem tv080 : qB 80 te080 :=
  qC 79 te079 te080 tv079 ts080
def te081 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 966407288726914905 60) (dP 966407288726915349 60)), (.Icc (dP 628716906151256955 60) (dP 628716906151257399 60)))
theorem ts081 : qA                   te080 te081 = true := by decide +kernel
theorem tv081 : qB 81 te081 :=
  qC 80 te080 te081 tv080 ts081
def te082 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 974049843620150987 60) (dP 974049843620151439 60)), (.Icc (dP 616810260881313897 60) (dP 616810260881314350 60)))
theorem ts082 : qA                   te081 te082 = true := by decide +kernel
theorem tv082 : qB 82 te082 :=
  qC 81 te081 te082 tv081 ts082
def te083 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 981545710189774779 60) (dP 981545710189775240 60)), (.Icc (dP 604810726254888561 60) (dP 604810726254889023 60)))
theorem ts083 : qA                   te082 te083 = true := by decide +kernel
theorem tv083 : qB 83 te083 :=
  qC 82 te082 te083 tv082 ts083
def te084 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 988893759585852860 60) (dP 988893759585853330 60)), (.Icc (dP 592720109357757929 60) (dP 592720109357758401 60)))
theorem ts084 : qA                   te083 te084 = true := by decide +kernel
theorem tv084 : qB 84 te084 :=
  qC 83 te083 te084 tv083 ts084
def te085 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 996092885219174431 60) (dP 996092885219174909 60)), (.Icc (dP 580540230992353926 60) (dP 580540230992354408 60)))
theorem ts085 : qA                   te084 te085 = true := by decide +kernel
theorem tv085 : qB 85 te085 :=
  qC 84 te084 te085 tv084 ts085
def te086 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1003142002927899578 60) (dP 1003142002927900065 60)), (.Icc (dP 568272925403557268 60) (dP 568272925403557759 60)))
theorem ts086 : qA                   te085 te086 = true := by decide +kernel
theorem tv086 : qB 86 te086 :=
  qC 85 te085 te086 tv085 ts086
def te087 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1010040051140830060 60) (dP 1010040051140830556 60)), (.Icc (dP 555920040002466931 60) (dP 555920040002467431 60)))
theorem ts087 : qA                   te086 te087 = true := by decide +kernel
theorem tv087 : qB 87 te087 :=
  qC 86 te086 te087 tv086 ts087
def te088 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1016785991037278026 60) (dP 1016785991037278531 60)), (.Icc (dP 543483435088186836 60) (dP 543483435088187346 60)))
theorem ts088 : qA                   te087 te088 = true := by decide +kernel
theorem tv088 : qB 88 te088 :=
  qC 87 te087 te088 tv087 ts088
def te089 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1023378806703508587 60) (dP 1023378806703509101 60)), (.Icc (dP 530964983567671645 60) (dP 530964983567672165 60)))
theorem ts089 : qA                   te088 te089 = true := by decide +kernel
theorem tv089 : qB 89 te089 :=
  qC 88 te088 te089 tv088 ts089
def te090 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1029817505285732690 60) (dP 1029817505285733214 60)), (.Icc (dP 518366570673673865 60) (dP 518366570673674395 60)))
theorem ts090 : qA                   te089 te090 = true := by decide +kernel
theorem tv090 : qB 90 te090 :=
  qC 89 te089 te090 tv089 ts090
def te091 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1036101117139627248 60) (dP 1036101117139627782 60)), (.Icc (dP 505690093680834727 60) (dP 505690093680835267 60)))
theorem ts091 : qA                   te090 te091 = true := by decide +kernel
theorem tv091 : qB 91 te091 :=
  qC 90 te090 te091 tv090 ts091
def te092 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1042228695976360005 60) (dP 1042228695976360549 60)), (.Icc (dP 492937461619961606 60) (dP 492937461619962156 60)))
theorem ts092 : qA                   te091 te092 = true := by decide +kernel
theorem tv092 : qB 92 te092 :=
  qC 91 te091 te092 tv091 ts092
def te093 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1048199319005097156 60) (dP 1048199319005097709 60)), (.Icc (dP 480110594990535002 60) (dP 480110594990535561 60)))
theorem ts093 : qA                   te092 te093 = true := by decide +kernel
theorem tv093 : qB 93 te093 :=
  qC 92 te092 te093 tv092 ts093
def te094 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1054012087071972249 60) (dP 1054012087071972812 60)), (.Icc (dP 467211425471488383 60) (dP 467211425471488951 60)))
theorem ts094 : qA                   te093 te094 = true := by decide +kernel
theorem tv094 : qB 94 te094 :=
  qC 93 te093 te094 tv093 ts094
def te095 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1059666124795495455 60) (dP 1059666124795496028 60)), (.Icc (dP 454241895630304443 60) (dP 454241895630305020 60)))
theorem ts095 : qA                   te094 te095 = true := by decide +kernel
theorem tv095 : qB 95 te095 :=
  qC 94 te094 te095 tv094 ts095
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te096 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1065160580698382797 60) (dP 1065160580698383380 60)), (.Icc (dP 441203958630471584 60) (dP 441203958630472171 60)))
theorem ts096 : qA                   te095 te096 = true := by decide +kernel
theorem tv096 : qB 96 te096 :=
  qC 95 te095 te096 tv095 ts096
def te097 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1070494627335785497 60) (dP 1070494627335786090 60)), (.Icc (dP 428099577937344680 60) (dP 428099577937345277 60)))
theorem ts097 : qA                   te096 te097 = true := by decide +kernel
theorem tv097 : qB 97 te097 :=
  qC 96 te096 te097 tv096 ts097
def te098 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1075667461419900127 60) (dP 1075667461419900731 60)), (.Icc (dP 414930727022454415 60) (dP 414930727022455022 60)))
theorem ts098 : qA                   te097 te098 = true := by decide +kernel
theorem tv098 : qB 98 te098 :=
  qC 97 te097 te098 tv097 ts098
def te099 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1080678303940940799 60) (dP 1080678303940941414 60)), (.Icc (dP 401699389066309731 60) (dP 401699389066310348 60)))
theorem ts099 : qA                   te098 te099 = true := by decide +kernel
theorem tv099 : qB 99 te099 :=
  qC 98 te098 te099 tv098 ts099
def te100 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1085526400284455171 60) (dP 1085526400284455797 60)), (.Icc (dP 388407556659738138 60) (dP 388407556659738765 60)))
theorem ts100 : qA                   te099 te100 = true := by decide +kernel
theorem tv100 : qB 100 te100 :=
  qC 99 te099 te100 tv099 ts100
def te101 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1090211020344966610 60) (dP 1090211020344967247 60)), (.Icc (dP 375057231503808862 60) (dP 375057231503809501 60)))
theorem ts101 : qA                   te100 te101 = true := by decide +kernel
theorem tv101 : qB 101 te101 :=
  qC 100 te100 te101 tv100 ts101
def te102 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1094731458635925390 60) (dP 1094731458635926038 60)), (.Icc (dP 361650424108384032 60) (dP 361650424108384683 60)))
theorem ts102 : qA                   te101 te102 = true := by decide +kernel
theorem tv102 : qB 102 te102 :=
  qC 101 te101 te102 tv101 ts102
def te103 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1099087034395952372 60) (dP 1099087034395953031 60)), (.Icc (dP 348189153489343286 60) (dP 348189153489343948 60)))
theorem ts103 : qA                   te102 te103 = true := by decide +kernel
theorem tv103 : qB 103 te103 :=
  qC 102 te102 te103 tv102 ts103
def te104 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1103277091691359162 60) (dP 1103277091691359833 60)), (.Icc (dP 334675446864527407 60) (dP 334675446864528080 60)))
theorem ts104 : qA                   te103 te104 = true := by decide +kernel
theorem tv104 : qB 104 te104 :=
  qC 103 te103 te104 tv103 ts104
def te105 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1107300999514929314 60) (dP 1107300999514929997 60)), (.Icc (dP 321111339348446772 60) (dP 321111339348447457 60)))
theorem ts105 : qA                   te104 te105 = true := by decide +kernel
theorem tv105 : qB 105 te105 :=
  qC 104 te104 te105 tv104 ts105
def te106 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1111158151880945694 60) (dP 1111158151880946389 60)), (.Icc (dP 307498873645800595 60) (dP 307498873645801291 60)))
theorem ts106 : qA                   te105 te106 = true := by decide +kernel
theorem tv106 : qB 106 te106 :=
  qC 105 te105 te106 tv105 ts106
def te107 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1114847967916449702 60) (dP 1114847967916450409 60)), (.Icc (dP 293840099743853109 60) (dP 293840099743853818 60)))
theorem ts107 : qA                   te106 te107 = true := by decide +kernel
theorem tv107 : qB 107 te107 :=
  qC 106 te106 te107 tv106 ts107
def te108 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1118369891948718601 60) (dP 1118369891948719320 60)), (.Icc (dP 280137074603713030 60) (dP 280137074603713751 60)))
theorem ts108 : qA                   te107 te108 = true := by decide +kernel
theorem tv108 : qB 108 te108 :=
  qC 107 te107 te108 tv107 ts108
def te109 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1121723393588947786 60) (dP 1121723393588948517 60)), (.Icc (dP 266391861850562774 60) (dP 266391861850563507 60)))
theorem ts109 : qA                   te108 te109 = true := by decide +kernel
theorem tv109 : qB 109 te109 :=
  qC 108 te108 te109 tv108 ts109
def te110 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1124907967812125387 60) (dP 1124907967812126130 60)), (.Icc (dP 252606531462884100 60) (dP 252606531462884846 60)))
theorem ts110 : qA                   te109 te110 = true := by decide +kernel
theorem tv110 : qB 110 te110 :=
  qC 109 te109 te110 tv109 ts110
def te111 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1127923135033087178 60) (dP 1127923135033087933 60)), (.Icc (dP 238783159460726963 60) (dP 238783159460727721 60)))
theorem ts111 : qA                   te110 te111 = true := by decide +kernel
theorem tv111 : qB 111 te111 :=
  qC 110 te110 te111 tv110 ts111
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te112 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1130768441178740338 60) (dP 1130768441178741106 60)), (.Icc (dP 224923827593068529 60) (dP 224923827593069299 60)))
theorem ts112 : qA                   te111 te112 = true := by decide +kernel
theorem tv112 : qB 112 te112 :=
  qC 111 te111 te112 tv111 ts112
def te113 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1133443457756445191 60) (dP 1133443457756445971 60)), (.Icc (dP 211030623024309438 60) (dP 211030623024310220 60)))
theorem ts113 : qA                   te112 te113 = true := by decide +kernel
theorem tv113 : qB 113 te113 :=
  qC 112 te112 te113 tv112 ts113
def te114 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1135947781918544619 60) (dP 1135947781918545411 60)), (.Icc (dP 197105638019954522 60) (dP 197105638019955316 60)))
theorem ts114 : qA                   te113 te114 = true := by decide +kernel
theorem tv114 : qB 114 te114 :=
  qC 113 te113 te114 tv113 ts114
def te115 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1138281036523031437 60) (dP 1138281036523032242 60)), (.Icc (dP 183150969631525317 60) (dP 183150969631526124 60)))
theorem ts115 : qA                   te114 te115 = true := by decide +kernel
theorem tv115 : qB 115 te115 :=
  qC 114 te114 te115 tv114 ts115
def te116 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1140442870190344596 60) (dP 1140442870190345414 60)), (.Icc (dP 169168719380751816 60) (dP 169168719380752637 60)))
theorem ts116 : qA                   te115 te116 = true := by decide +kernel
theorem tv116 : qB 116 te116 :=
  qC 115 te115 te116 tv115 ts116
def te117 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1142432957356285647 60) (dP 1142432957356286478 60)), (.Icc (dP 155160992943091028 60) (dP 155160992943091862 60)))
theorem ts117 : qA                   te116 te117 = true := by decide +kernel
theorem tv117 : qB 117 te117 :=
  qC 116 te116 te117 tv116 ts117
def te118 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1144250998321047514 60) (dP 1144250998321048359 60)), (.Icc (dP 141129899830619996 60) (dP 141129899830620843 60)))
theorem ts118 : qA                   te117 te118 = true := by decide +kernel
theorem tv118 : qB 118 te118 :=
  qC 117 te117 te118 tv117 ts118
def te119 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1145896719294348186 60) (dP 1145896719294349044 60)), (.Icc (dP 127077553074351043 60) (dP 127077553074351903 60)))
theorem ts119 : qA                   te118 te119 = true := by decide +kernel
theorem tv119 : qB 119 te119 :=
  qC 118 te118 te119 tv118 ts119
def te120 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1147369872436662520 60) (dP 1147369872436663392 60)), (.Icc (dP 113006068906017068 60) (dP 113006068906017941 60)))
theorem ts120 : qA                   te119 te120 = true := by decide +kernel
theorem tv120 : qB 120 te120 :=
  qC 119 te119 te120 tv119 ts120
def te121 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1148670235896545967 60) (dP 1148670235896546853 60)), (.Icc (dP 98917566439374836 60) (dP 98917566439375722 60)))
theorem ts121 : qA                   te120 te121 = true := by decide +kernel
theorem tv121 : qB 121 te121 :=
  qC 120 te120 te121 tv120 ts121
def te122 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1149797613844044582 60) (dP 1149797613844045481 60)), (.Icc (dP 84814167351074239 60) (dP 84814167351075139 60)))
theorem ts122 : qA                   te121 te122 = true := by decide +kernel
theorem tv122 : qB 122 te122 :=
  qC 121 te121 te122 tv121 ts122
def te123 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1150751836500186293 60) (dP 1150751836500187206 60)), (.Icc (dP 70697995561141595 60) (dP 70697995561142509 60)))
theorem ts123 : qA                   te122 te123 = true := by decide +kernel
theorem tv123 : qB 123 te123 :=
  qC 122 te122 te123 tv122 ts123
def te124 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1151532760162548992 60) (dP 1151532760162549919 60)), (.Icc (dP 56571176913125108 60) (dP 56571176913126037 60)))
theorem ts124 : qA                   te123 te124 = true := by decide +kernel
theorem tv124 : qB 124 te124 :=
  qC 123 te123 te124 tv123 ts124
def te125 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152140267226901589 60) (dP 1152140267226902531 60)), (.Icc (dP 42435838853950647 60) (dP 42435838853951590 60)))
theorem ts125 : qA                   te124 te125 = true := by decide +kernel
theorem tv125 : qB 125 te125 :=
  qC 124 te124 te125 tv124 ts125
def te126 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152574266204914781 60) (dP 1152574266204915738 60)), (.Icc (dP 28294110113536063 60) (dP 28294110113537021 60)))
theorem ts126 : qA                   te125 te126 = true := by decide +kernel
theorem tv126 : qB 126 te126 :=
  qC 125 te125 te126 tv125 ts126
def te127 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152834691737938852 60) (dP 1152834691737939823 60)), (.Icc (dP 14148120384212297 60) (dP 14148120384213270 60)))
theorem ts127 : qA                   te126 te127 = true := by decide +kernel
theorem tv127 : qB 127 te127 :=
  qC 126 te126 te127 tv126 ts127
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te128 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152921504606846449 60) (dP 1152921504606847435 60)), (.Icc (dP (-454) 60) (dP 534 60)))
theorem ts128 : qA                   te127 te128 = true := by decide +kernel
theorem tv128 : qB 128 te128 :=
  qC 127 te127 te128 tv127 ts128
def te129 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152834691737938838 60) (dP 1152834691737939838 60)), (.Icc (dP (-14148120384213205) 60) (dP (-14148120384212203) 60)))
theorem ts129 : qA                   te128 te129 = true := by decide +kernel
theorem tv129 : qB 129 te129 :=
  qC 128 te128 te129 tv128 ts129
def te130 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152574266204914753 60) (dP 1152574266204915768 60)), (.Icc (dP (-28294110113536971) 60) (dP (-28294110113535954) 60)))
theorem ts130 : qA                   te129 te130 = true := by decide +kernel
theorem tv130 : qB 130 te130 :=
  qC 129 te129 te130 tv129 ts130
def te131 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1152140267226901546 60) (dP 1152140267226902577 60)), (.Icc (dP (-42435838853951554) 60) (dP (-42435838853950522) 60)))
theorem ts131 : qA                   te130 te131 = true := by decide +kernel
theorem tv131 : qB 131 te131 :=
  qC 130 te130 te131 tv130 ts131
def te132 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1151532760162548934 60) (dP 1151532760162549981 60)), (.Icc (dP (-56571176913126015) 60) (dP (-56571176913124968) 60)))
theorem ts132 : qA                   te131 te132 = true := by decide +kernel
theorem tv132 : qB 132 te132 :=
  qC 131 te131 te132 tv131 ts132
def te133 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1150751836500186220 60) (dP 1150751836500187283 60)), (.Icc (dP (-70697995561142502) 60) (dP (-70697995561141439) 60)))
theorem ts133 : qA                   te132 te133 = true := by decide +kernel
theorem tv133 : qB 133 te133 :=
  qC 132 te132 te133 tv132 ts133
def te134 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1149797613844044495 60) (dP 1149797613844045574 60)), (.Icc (dP (-84814167351075147) 60) (dP (-84814167351074068) 60)))
theorem ts134 : qA                   te133 te134 = true := by decide +kernel
theorem tv134 : qB 134 te134 :=
  qC 133 te133 te134 tv133 ts134
def te135 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1148670235896545866 60) (dP 1148670235896546961 60)), (.Icc (dP (-98917566439375745) 60) (dP (-98917566439374650) 60)))
theorem ts135 : qA                   te134 te135 = true := by decide +kernel
theorem tv135 : qB 135 te135 :=
  qC 134 te134 te135 tv134 ts135
def te136 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1147369872436662405 60) (dP 1147369872436663515 60)), (.Icc (dP (-113006068906017979) 60) (dP (-113006068906016867) 60)))
theorem ts136 : qA                   te135 te136 = true := by decide +kernel
theorem tv136 : qB 136 te136 :=
  qC 135 te135 te136 tv135 ts136
def te137 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1145896719294348056 60) (dP 1145896719294349183 60)), (.Icc (dP (-127077553074351956) 60) (dP (-127077553074350827) 60)))
theorem ts137 : qA                   te136 te137 = true := by decide +kernel
theorem tv137 : qB 137 te137 :=
  qC 136 te136 te137 tv136 ts137
def te138 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1144250998321047370 60) (dP 1144250998321048514 60)), (.Icc (dP (-141129899830620912) 60) (dP (-141129899830619766) 60)))
theorem ts138 : qA                   te137 te138 = true := by decide +kernel
theorem tv138 : qB 138 te138 :=
  qC 137 te137 te138 tv137 ts138
def te139 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1142432957356285488 60) (dP 1142432957356286649 60)), (.Icc (dP (-155160992943091946) 60) (dP (-155160992943090783) 60)))
theorem ts139 : qA                   te138 te139 = true := by decide +kernel
theorem tv139 : qB 139 te139 :=
  qC 138 te138 te139 tv138 ts139
def te140 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1140442870190344422 60) (dP 1140442870190345601 60)), (.Icc (dP (-169168719380752737) 60) (dP (-169168719380751557) 60)))
theorem ts140 : qA                   te139 te140 = true := by decide +kernel
theorem tv140 : qB 140 te140 :=
  qC 139 te139 te140 tv139 ts140
def te141 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1138281036523031249 60) (dP 1138281036523032445 60)), (.Icc (dP (-183150969631526241) 60) (dP (-183150969631525043) 60)))
theorem ts141 : qA                   te140 te141 = true := by decide +kernel
theorem tv141 : qB 141 te141 :=
  qC 140 te140 te141 tv140 ts141
def te142 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1135947781918544416 60) (dP 1135947781918545630 60)), (.Icc (dP (-197105638019955449) 60) (dP (-197105638019954233) 60)))
theorem ts142 : qA                   te141 te142 = true := by decide +kernel
theorem tv142 : qB 142 te142 :=
  qC 141 te141 te142 tv141 ts142
def te143 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1133443457756444973 60) (dP 1133443457756446205 60)), (.Icc (dP (-211030623024310368) 60) (dP (-211030623024309134) 60)))
theorem ts143 : qA                   te142 te143 = true := by decide +kernel
theorem tv143 : qB 143 te143 :=
  qC 142 te142 te143 tv142 ts143
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te144 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1130768441178740105 60) (dP 1130768441178741355 60)), (.Icc (dP (-224923827593069462) 60) (dP (-224923827593068210) 60)))
theorem ts144 : qA                   te143 te144 = true := by decide +kernel
theorem tv144 : qB 144 te144 :=
  qC 143 te143 te144 tv143 ts144
def te145 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1127923135033086930 60) (dP 1127923135033088198 60)), (.Icc (dP (-238783159460727899) 60) (dP (-238783159460726629) 60)))
theorem ts145 : qA                   te144 te145 = true := by decide +kernel
theorem tv145 : qB 145 te145 :=
  qC 144 te144 te145 tv144 ts145
def te146 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1124907967812125125 60) (dP 1124907967812126412 60)), (.Icc (dP (-252606531462885040) 60) (dP (-252606531462883751) 60)))
theorem ts146 : qA                   te145 te146 = true := by decide +kernel
theorem tv146 : qB 146 te146 :=
  qC 145 te145 te146 tv145 ts146
def te147 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1121723393588947510 60) (dP 1121723393588948816 60)), (.Icc (dP (-266391861850563717) 60) (dP (-266391861850562409) 60)))
theorem ts147 : qA                   te146 te147 = true := by decide +kernel
theorem tv147 : qB 147 te147 :=
  qC 146 te146 te147 tv146 ts147
def te148 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1118369891948718310 60) (dP 1118369891948719636 60)), (.Icc (dP (-280137074603713977) 60) (dP (-280137074603712649) 60)))
theorem ts148 : qA                   te147 te148 = true := by decide +kernel
theorem tv148 : qB 148 te148 :=
  qC 147 te147 te148 tv147 ts148
def te149 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1114847967916449396 60) (dP 1114847967916450742 60)), (.Icc (dP (-293840099743854060) 60) (dP (-293840099743852712) 60)))
theorem ts149 : qA                   te148 te149 = true := by decide +kernel
theorem tv149 : qB 149 te149 :=
  qC 148 te148 te149 tv148 ts149
def te150 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1111158151880945373 60) (dP 1111158151880946738 60)), (.Icc (dP (-307498873645801550) 60) (dP (-307498873645800182) 60)))
theorem ts150 : qA                   te149 te150 = true := by decide +kernel
theorem tv150 : qB 150 te150 :=
  qC 149 te149 te150 tv149 ts150
def te151 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1107300999514928978 60) (dP 1107300999514930363 60)), (.Icc (dP (-321111339348447732) 60) (dP (-321111339348446343) 60)))
theorem ts151 : qA                   te150 te151 = true := by decide +kernel
theorem tv151 : qB 151 te151 :=
  qC 150 te150 te151 tv150 ts151
def te152 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1103277091691358811 60) (dP 1103277091691360216 60)), (.Icc (dP (-334675446864528371) 60) (dP (-334675446864526962) 60)))
theorem ts152 : qA                   te151 te152 = true := by decide +kernel
theorem tv152 : qB 152 te152 :=
  qC 151 te151 te152 tv151 ts152
def te153 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1099087034395952006 60) (dP 1099087034395953431 60)), (.Icc (dP (-348189153489344255) 60) (dP (-348189153489342825) 60)))
theorem ts153 : qA                   te152 te153 = true := by decide +kernel
theorem tv153 : qB 153 te153 :=
  qC 152 te152 te153 tv152 ts153
def te154 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1094731458635925009 60) (dP 1094731458635926454 60)), (.Icc (dP (-361650424108385005) 60) (dP (-361650424108383555) 60)))
theorem ts154 : qA                   te153 te154 = true := by decide +kernel
theorem tv154 : qB 154 te154 :=
  qC 153 te153 te154 tv153 ts154
def te155 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1090211020344966213 60) (dP 1090211020344967678 60)), (.Icc (dP (-375057231503809839) 60) (dP (-375057231503808368) 60)))
theorem ts155 : qA                   te154 te155 = true := by decide +kernel
theorem tv155 : qB 155 te155 :=
  qC 154 te154 te155 tv154 ts155
def te156 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1085526400284454757 60) (dP 1085526400284456244 60)), (.Icc (dP (-388407556659739120) 60) (dP (-388407556659737627) 60)))
theorem ts156 : qA                   te155 te156 = true := by decide +kernel
theorem tv156 : qB 156 te156 :=
  qC 155 te155 te156 tv155 ts156
def te157 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1080678303940940368 60) (dP 1080678303940941877 60)), (.Icc (dP (-401699389066310719) 60) (dP (-401699389066309204) 60)))
theorem ts157 : qA                   te156 te157 = true := by decide +kernel
theorem tv157 : qB 157 te157 :=
  qC 156 te156 te157 tv156 ts157
def te158 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1075667461419899680 60) (dP 1075667461419901211 60)), (.Icc (dP (-414930727022455409) 60) (dP (-414930727022453872) 60)))
theorem ts158 : qA                   te157 te158 = true := by decide +kernel
theorem tv158 : qB 158 te158 :=
  qC 157 te157 te158 tv157 ts158
def te159 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1070494627335785034 60) (dP 1070494627335786588 60)), (.Icc (dP (-428099577937345680) 60) (dP (-428099577937344121) 60)))
theorem ts159 : qA                   te158 te159 = true := by decide +kernel
theorem tv159 : qB 159 te159 :=
  qC 158 te158 te159 tv158 ts159
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te160 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1065160580698382319 60) (dP 1065160580698383895 60)), (.Icc (dP (-441203958630472590) 60) (dP (-441203958630471009) 60)))
theorem ts160 : qA                   te159 te160 = true := by decide +kernel
theorem tv160 : qB 160 te160 :=
  qC 159 te159 te160 tv159 ts160
def te161 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1059666124795494962 60) (dP 1059666124795496560 60)), (.Icc (dP (-454241895630305456) 60) (dP (-454241895630303852) 60)))
theorem ts161 : qA                   te160 te161 = true := by decide +kernel
theorem tv161 : qB 161 te161 :=
  qC 160 te160 te161 tv160 ts161
def te162 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1054012087071971740 60) (dP 1054012087071973360 60)), (.Icc (dP (-467211425471489403) 60) (dP (-467211425471487776) 60)))
theorem ts162 : qA                   te161 te162 = true := by decide +kernel
theorem tv162 : qB 162 te162 :=
  qC 161 te161 te162 tv161 ts162
def te163 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1048199319005096630 60) (dP 1048199319005098274 60)), (.Icc (dP (-480110594990536029) 60) (dP (-480110594990534379) 60)))
theorem ts163 : qA                   te162 te163 = true := by decide +kernel
theorem tv163 : qB 163 te163 :=
  qC 162 te162 te163 tv162 ts163
def te164 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1042228695976359463 60) (dP 1042228695976361131 60)), (.Icc (dP (-492937461619962640) 60) (dP (-492937461619960967) 60)))
theorem ts164 : qA                   te163 te164 = true := by decide +kernel
theorem tv164 : qB 164 te164 :=
  qC 163 te163 te164 tv163 ts164
def te165 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1036101117139626690 60) (dP 1036101117139628381 60)), (.Icc (dP (-505690093680835768) 60) (dP (-505690093680834072) 60)))
theorem ts165 : qA                   te164 te165 = true := by decide +kernel
theorem tv165 : qB 165 te165 :=
  qC 164 te164 te165 tv164 ts165
def te166 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1029817505285732115 60) (dP 1029817505285733830 60)), (.Icc (dP (-518366570673674913) 60) (dP (-518366570673673194) 60)))
theorem ts166 : qA                   te165 te166 = true := by decide +kernel
theorem tv166 : qB 166 te166 :=
  qC 165 te165 te166 tv165 ts166
def te167 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1023378806703507995 60) (dP 1023378806703509734 60)), (.Icc (dP (-530964983567672701) 60) (dP (-530964983567670957) 60)))
theorem ts167 : qA                   te166 te167 = true := by decide +kernel
theorem tv167 : qB 167 te167 :=
  qC 166 te166 te167 tv166 ts167
def te168 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1016785991037277417 60) (dP 1016785991037279181 60)), (.Icc (dP (-543483435088187899) 60) (dP (-543483435088186130) 60)))
theorem ts168 : qA                   te167 te168 = true := by decide +kernel
theorem tv168 : qB 168 te168 :=
  qC 167 te167 te168 tv167 ts168
def te169 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1010040051140829435 60) (dP 1010040051140831224 60)), (.Icc (dP (-555920040002468002) 60) (dP (-555920040002466207) 60)))
theorem ts169 : qA                   te168 te169 = true := by decide +kernel
theorem tv169 : qB 169 te169 :=
  qC 168 te168 te169 tv168 ts169
def te170 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 1003142002927898936 60) (dP 1003142002927900750 60)), (.Icc (dP (-568272925403558347) 60) (dP (-568272925403556526) 60)))
theorem ts170 : qA                   te169 te170 = true := by decide +kernel
theorem tv170 : qB 170 te170 :=
  qC 169 te169 te170 tv169 ts170
def te171 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 996092885219173773 60) (dP 996092885219175611 60)), (.Icc (dP (-580540230992355013) 60) (dP (-580540230992353167) 60)))
theorem ts171 : qA                   te170 te171 = true := by decide +kernel
theorem tv171 : qB 171 te171 :=
  qC 170 te170 te171 tv170 ts171
def te172 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 988893759585852185 60) (dP 988893759585854049 60)), (.Icc (dP (-592720109357759024) 60) (dP (-592720109357757153) 60)))
theorem ts172 : qA                   te171 te172 = true := by decide +kernel
theorem tv172 : qB 172 te172 :=
  qC 171 te171 te172 tv171 ts172
def te173 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 981545710189774087 60) (dP 981545710189775977 60)), (.Icc (dP (-604810726254889664) 60) (dP (-604810726254887766) 60)))
theorem ts173 : qA                   te172 te173 = true := by decide +kernel
theorem tv173 : qB 173 te173 :=
  qC 172 te172 te173 tv172 ts173
def te174 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 974049843620150277 60) (dP 974049843620152194 60)), (.Icc (dP (-616810260881315009) 60) (dP (-616810260881313084) 60)))
theorem ts174 : qA                   te173 te174 = true := by decide +kernel
theorem tv174 : qB 174 te174 :=
  qC 173 te173 te174 tv173 ts174
def te175 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 966407288726914178 60) (dP 966407288726916122 60)), (.Icc (dP (-628716906151258076) 60) (dP (-628716906151256124) 60)))
theorem ts175 : qA                   te174 te175 = true := by decide +kernel
theorem tv175 : qB 175 te175 :=
  qC 174 te174 te175 tv174 ts175
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te176 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 958619196450721184 60) (dP 958619196450723155 60)), (.Icc (dP (-640528868967737296) 60) (dP (-640528868967735316) 60)))
theorem ts176 : qA                   te175 te176 = true := by decide +kernel
theorem tv176 : qB 176 te176 :=
  qC 175 te175 te176 tv175 ts176
def te177 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 950686739649621235 60) (dP 950686739649623233 60)), (.Icc (dP (-652244370492600320) 60) (dP (-652244370492598312) 60)))
theorem ts177 : qA                   te176 te177 = true := by decide +kernel
theorem tv177 : qB 177 te177 :=
  qC 176 te176 te177 tv176 ts177
def te178 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 942611112922430708 60) (dP 942611112922432733 60)), (.Icc (dP (-663861646414410505) 60) (dP (-663861646414408469) 60)))
theorem ts178 : qA                   te177 te178 = true := by decide +kernel
theorem tv178 : qB 178 te178 :=
  qC 177 te177 te178 tv177 ts178
def te179 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 934393532428830227 60) (dP 934393532428832280 60)), (.Icc (dP (-675378947214145726) 60) (dP (-675378947214143662) 60)))
theorem ts179 : qA                   te178 te179 = true := by decide +kernel
theorem tv179 : qB 179 te179 :=
  qC 178 te178 te179 tv178 ts179
def te180 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 926035235706215492 60) (dP 926035235706217574 60)), (.Icc (dP (-686794538428669504) 60) (dP (-686794538428667412) 60)))
theorem ts180 : qA                   te179 te180 = true := by decide +kernel
theorem tv180 : qB 180 te180 :=
  qC 179 te179 te180 tv179 ts180
def te181 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 917537481483328698 60) (dP 917537481483330809 60)), (.Icc (dP (-698106700911934778) 60) (dP (-698106700911932656) 60)))
theorem ts181 : qA                   te180 te181 = true := by decide +kernel
theorem tv181 : qB 181 te181 :=
  qC 180 te180 te181 tv180 ts181
def te182 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 908901549490698614 60) (dP 908901549490700755 60)), (.Icc (dP (-709313731093880970) 60) (dP (-709313731093878819) 60)))
theorem ts182 : qA                   te181 te182 = true := by decide +kernel
theorem tv182 : qB 182 te182 :=
  qC 181 te181 te182 tv181 ts182
def te183 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 900128740267917877 60) (dP 900128740267920048 60)), (.Icc (dP (-720413941236985377) 60) (dP (-720413941236983196) 60)))
theorem ts183 : qA                   te182 te183 = true := by decide +kernel
theorem tv183 : qB 183 te183 :=
  qC 182 te182 te183 tv182 ts183
def te184 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 891220374967786509 60) (dP 891220374967788710 60)), (.Icc (dP (-731405659690430229) 60) (dP (-731405659690428017) 60)))
theorem ts184 : qA                   te183 te184 = true := by decide +kernel
theorem tv184 : qB 184 te184 :=
  qC 183 te183 te184 tv183 ts184
def te185 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 882177795157351167 60) (dP 882177795157353398 60)), (.Icc (dP (-742287231141847154) 60) (dP (-742287231141844912) 60)))
theorem ts185 : qA                   te184 te185 = true := by decide +kernel
theorem tv185 : qB 185 te185 :=
  qC 184 te184 te185 tv184 ts185
def te186 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 873002362615870079 60) (dP 873002362615872341 60)), (.Icc (dP (-753057016866601136) 60) (dP (-753057016866598863) 60)))
theorem ts186 : qA                   te185 te186 = true := by decide +kernel
theorem tv186 : qB 186 te186 :=
  qC 185 te185 te186 tv185 ts186
def te187 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 863695459129734099 60) (dP 863695459129736393 60)), (.Icc (dP (-763713394974576411) 60) (dP (-763713394974574107) 60)))
theorem ts187 : qA                   te186 te187 = true := by decide +kernel
theorem tv187 : qB 187 te187 :=
  qC 186 te186 te187 tv186 ts187
def te188 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 854258486284374759 60) (dP 854258486284377084 60)), (.Icc (dP (-774254760654427157) 60) (dP (-774254760654424823) 60)))
theorem ts188 : qA                   te187 te188 = true := by decide +kernel
theorem tv188 : qB 188 te188 :=
  qC 187 te187 te188 tv187 ts188
def te189 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 844692865253190655 60) (dP 844692865253193012 60)), (.Icc (dP (-784679526415256180) 60) (dP (-784679526415253814) 60)))
theorem ts189 : qA                   te188 te189 = true := by decide +kernel
theorem tv189 : qB 189 te189 :=
  qC 188 te188 te189 tv188 ts189
def te190 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 835000036583523964 60) (dP 835000036583526353 60)), (.Icc (dP (-794986122325685200) 60) (dP (-794986122325682803) 60)))
theorem ts190 : qA                   te189 te190 = true := by decide +kernel
theorem tv190 : qB 190 te190 :=
  qC 189 te189 te190 tv189 ts190
def te191 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 825181459979719312 60) (dP 825181459979721733 60)), (.Icc (dP (-805172996250280747) 60) (dP (-805172996250278317) 60)))
theorem ts191 : qA                   te190 te191 = true := by decide +kernel
theorem tv191 : qB 191 te191 :=
  qC 190 te190 te191 tv190 ts191
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te192 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 815238614083297669 60) (dP 815238614083300122 60)), (.Icc (dP (-815238614083300043) 60) (dP (-815238614083297580) 60)))
theorem ts192 : qA                   te191 te192 = true := by decide +kernel
theorem tv192 : qB 192 te192 :=
  qC 191 te191 te192 tv191 ts192
def te193 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 805172996250278373 60) (dP 805172996250280860 60)), (.Icc (dP (-825181459979721688) 60) (dP (-825181459979719191) 60)))
theorem ts193 : qA                   te192 te193 = true := by decide +kernel
theorem tv193 : qB 193 te193 :=
  qC 192 te192 te193 tv192 ts193
def te194 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 794986122325682827 60) (dP 794986122325685347 60)), (.Icc (dP (-835000036583526342) 60) (dP (-835000036583523811) 60)))
theorem ts194 : qA                   te193 te194 = true := by decide +kernel
theorem tv194 : qB 194 te194 :=
  qC 193 te193 te194 tv193 ts194
def te195 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 784679526415253806 60) (dP 784679526415256361 60)), (.Icc (dP (-844692865253193035) 60) (dP (-844692865253190470) 60)))
theorem ts195 : qA                   te194 te195 = true := by decide +kernel
theorem tv195 : qB 195 te195 :=
  qC 194 te194 te195 tv194 ts195
def te196 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 774254760654424782 60) (dP 774254760654427372 60)), (.Icc (dP (-854258486284377141) 60) (dP (-854258486284374542) 60)))
theorem ts196 : qA                   te195 te196 = true := by decide +kernel
theorem tv196 : qB 196 te196 :=
  qC 195 te195 te196 tv195 ts196
def te197 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 763713394974574034 60) (dP 763713394974576660 60)), (.Icc (dP (-863695459129736484) 60) (dP (-863695459129733850) 60)))
theorem ts197 : qA                   te196 te197 = true := by decide +kernel
theorem tv197 : qB 197 te197 :=
  qC 196 te196 te197 tv196 ts197
def te198 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 753057016866598757 60) (dP 753057016866601418 60)), (.Icc (dP (-873002362615872466) 60) (dP (-873002362615869797) 60)))
theorem ts198 : qA                   te197 te198 = true := by decide +kernel
theorem tv198 : qB 198 te198 :=
  qC 197 te197 te198 tv197 ts198
def te199 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 742287231141844773 60) (dP 742287231141847470 60)), (.Icc (dP (-882177795157353557) 60) (dP (-882177795157350852) 60)))
theorem ts199 : qA                   te198 te199 = true := by decide +kernel
theorem tv199 : qB 199 te199 :=
  qC 198 te198 te199 tv198 ts199
def te200 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 731405659690427845 60) (dP 731405659690430579 60)), (.Icc (dP (-891220374967788903) 60) (dP (-891220374967786162) 60)))
theorem ts200 : qA                   te199 te200 = true := by decide +kernel
theorem tv200 : qB 200 te200 :=
  qC 199 te199 te200 tv199 ts200
def te201 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 720413941236982990 60) (dP 720413941236985761 60)), (.Icc (dP (-900128740267920276) 60) (dP (-900128740267917498) 60)))
theorem ts201 : qA                   te200 te201 = true := by decide +kernel
theorem tv201 : qB 201 te201 :=
  qC 200 te200 te201 tv200 ts201
def te202 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 709313731093878579 60) (dP 709313731093881388 60)), (.Icc (dP (-908901549490701017) 60) (dP (-908901549490698203) 60)))
theorem ts202 : qA                   te201 te202 = true := by decide +kernel
theorem tv202 : qB 202 te202 :=
  qC 201 te201 te202 tv201 ts202
def te203 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 698106700911932383 60) (dP 698106700911935230 60)), (.Icc (dP (-917537481483331105) 60) (dP (-917537481483328253) 60)))
theorem ts203 : qA                   te202 te203 = true := by decide +kernel
theorem tv203 : qB 203 te203 :=
  qC 202 te202 te203 tv202 ts203
def te204 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 686794538428667106 60) (dP 686794538428669991 60)), (.Icc (dP (-926035235706217904) 60) (dP (-926035235706215014) 60)))
theorem ts204 : qA                   te203 te204 = true := by decide +kernel
theorem tv204 : qB 204 te204 :=
  qC 203 te203 te204 tv203 ts204
def te205 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 675378947214143323 60) (dP 675378947214146247 60)), (.Icc (dP (-934393532428832644) 60) (dP (-934393532428829715) 60)))
theorem ts205 : qA                   te204 te205 = true := by decide +kernel
theorem tv205 : qB 205 te205 :=
  qC 204 te204 te205 tv204 ts205
def te206 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 663861646414408097 60) (dP 663861646414411060 60)), (.Icc (dP (-942611112922433131) 60) (dP (-942611112922430163) 60)))
theorem ts206 : qA                   te205 te206 = true := by decide +kernel
theorem tv206 : qB 206 te206 :=
  qC 205 te205 te206 tv205 ts206
def te207 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 652244370492597907 60) (dP 652244370492600909 60)), (.Icc (dP (-950686739649623665) 60) (dP (-950686739649620657) 60)))
theorem ts207 : qA                   te206 te207 = true := by decide +kernel
theorem tv207 : qB 207 te207 :=
  qC 206 te206 te207 tv206 ts207
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te208 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 640528868967734878 60) (dP 640528868967737920 60)), (.Icc (dP (-958619196450723621) 60) (dP (-958619196450720573) 60)))
theorem ts208 : qA                   te207 te208 = true := by decide +kernel
theorem tv208 : qB 208 te208 :=
  qC 207 te207 te208 tv207 ts208
def te209 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 628716906151255652 60) (dP 628716906151258736 60)), (.Icc (dP (-966407288726916622) 60) (dP (-966407288726913534) 60)))
theorem ts209 : qA                   te208 te209 = true := by decide +kernel
theorem tv209 : qB 209 te209 :=
  qC 208 te208 te209 tv208 ts209
def te210 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 616810260881312578 60) (dP 616810260881315704 60)), (.Icc (dP (-974049843620152729) 60) (dP (-974049843620149600) 60)))
theorem ts210 : qA                   te209 te210 = true := by decide +kernel
theorem tv210 : qB 210 te210 :=
  qC 209 te209 te210 tv209 ts210
def te211 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 604810726254887226 60) (dP 604810726254890394 60)), (.Icc (dP (-981545710189776547) 60) (dP (-981545710189773376) 60)))
theorem ts211 : qA                   te210 te211 = true := by decide +kernel
theorem tv211 : qB 211 te211 :=
  qC 210 te210 te211 tv210 ts211
def te212 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 592720109357756579 60) (dP 592720109357759789 60)), (.Icc (dP (-988893759585854654) 60) (dP (-988893759585851441) 60)))
theorem ts212 : qA                   te211 te212 = true := by decide +kernel
theorem tv212 : qB 212 te212 :=
  qC 211 te211 te212 tv211 ts212
def te213 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 580540230992352560 60) (dP 580540230992355813 60)), (.Icc (dP (-996092885219176250) 60) (dP (-996092885219172995) 60)))
theorem ts213 : qA                   te212 te213 = true := by decide +kernel
theorem tv213 : qB 213 te213 :=
  qC 212 te212 te213 tv212 ts213
def te214 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 568272925403555886 60) (dP 568272925403559182 60)), (.Icc (dP (-1003142002927901424) 60) (dP (-1003142002927898125) 60)))
theorem ts214 : qA                   te213 te214 = true := by decide +kernel
theorem tv214 : qB 214 te214 :=
  qC 213 te213 te214 tv213 ts214
def te215 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 555920040002465533 60) (dP 555920040002468872 60)), (.Icc (dP (-1010040051140831933) 60) (dP (-1010040051140828591) 60)))
theorem ts215 : qA                   te214 te215 = true := by decide +kernel
theorem tv215 : qB 215 te215 :=
  qC 214 te214 te215 tv214 ts215
def te216 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 543483435088185421 60) (dP 543483435088188804 60)), (.Icc (dP (-1016785991037279925) 60) (dP (-1016785991037276540) 60)))
theorem ts216 : qA                   te215 te216 = true := by decide +kernel
theorem tv216 : qB 216 te216 :=
  qC 215 te215 te216 tv215 ts216
def te217 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 530964983567670214 60) (dP 530964983567673642 60)), (.Icc (dP (-1023378806703510513) 60) (dP (-1023378806703507084) 60)))
theorem ts217 : qA                   te216 te217 = true := by decide +kernel
theorem tv217 : qB 217 te217 :=
  qC 216 te216 te217 tv216 ts217
def te218 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 518366570673672417 60) (dP 518366570673675890 60)), (.Icc (dP (-1029817505285734644) 60) (dP (-1029817505285731170) 60)))
theorem ts218 : qA                   te217 te218 = true := by decide +kernel
theorem tv218 : qB 218 te218 :=
  qC 217 te217 te218 tv217 ts218
def te219 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 505690093680833261 60) (dP 505690093680836780 60)), (.Icc (dP (-1036101117139629230) 60) (dP (-1036101117139625710) 60)))
theorem ts219 : qA                   te218 te219 = true := by decide +kernel
theorem tv219 : qB 219 te219 :=
  qC 218 te218 te219 tv218 ts219
def te220 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 492937461619960122 60) (dP 492937461619963687 60)), (.Icc (dP (-1042228695976362015) 60) (dP (-1042228695976358449) 60)))
theorem ts220 : qA                   te219 te220 = true := by decide +kernel
theorem tv220 : qB 220 te220 :=
  qC 219 te219 te220 tv219 ts220
def te221 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 480110594990533500 60) (dP 480110594990537111 60)), (.Icc (dP (-1048199319005099194) 60) (dP (-1048199319005095581) 60)))
theorem ts221 : qA                   te220 te221 = true := by decide +kernel
theorem tv221 : qB 221 te221 :=
  qC 220 te220 te221 tv220 ts221
def te222 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 467211425471486862 60) (dP 467211425471490521 60)), (.Icc (dP (-1054012087071974316) 60) (dP (-1054012087071970655) 60)))
theorem ts222 : qA                   te221 te222 = true := by decide +kernel
theorem tv222 : qB 222 te222 :=
  qC 221 te221 te222 tv221 ts222
def te223 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 454241895630302903 60) (dP 454241895630306610 60)), (.Icc (dP (-1059666124795497551) 60) (dP (-1059666124795493842) 60)))
theorem ts223 : qA                   te222 te223 = true := by decide +kernel
theorem tv223 : qB 223 te223 :=
  qC 222 te222 te223 tv222 ts223
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te224 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 441203958630470025 60) (dP 441203958630473780 60)), (.Icc (dP (-1065160580698384922) 60) (dP (-1065160580698381165) 60)))
theorem ts224 : qA                   te223 te224 = true := by decide +kernel
theorem tv224 : qB 224 te224 :=
  qC 223 te223 te224 tv223 ts224
def te225 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 428099577937343102 60) (dP 428099577937346906 60)), (.Icc (dP (-1070494627335787652) 60) (dP (-1070494627335783846) 60)))
theorem ts225 : qA                   te224 te225 = true := by decide +kernel
theorem tv225 : qB 225 te225 :=
  qC 224 te224 te225 tv224 ts225
def te226 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 414930727022452818 60) (dP 414930727022456671 60)), (.Icc (dP (-1075667461419902313) 60) (dP (-1075667461419898456) 60)))
theorem ts226 : qA                   te225 te226 = true := by decide +kernel
theorem tv226 : qB 226 te226 :=
  qC 225 te225 te226 tv225 ts226
def te227 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 401699389066308115 60) (dP 401699389066312018 60)), (.Icc (dP (-1080678303940943016) 60) (dP (-1080678303940939108) 60)))
theorem ts227 : qA                   te226 te227 = true := by decide +kernel
theorem tv227 : qB 227 te227 :=
  qC 226 te226 te227 tv226 ts227
def te228 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 388407556659736502 60) (dP 388407556659740456 60)), (.Icc (dP (-1085526400284457420) 60) (dP (-1085526400284453461) 60)))
theorem ts228 : qA                   te227 te228 = true := by decide +kernel
theorem tv228 : qB 228 te228 :=
  qC 227 te227 te228 tv227 ts228
def te229 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 375057231503807207 60) (dP 375057231503811213 60)), (.Icc (dP (-1090211020344968891) 60) (dP (-1090211020344964881) 60)))
theorem ts229 : qA                   te228 te229 = true := by decide +kernel
theorem tv229 : qB 229 te229 :=
  qC 228 te228 te229 tv228 ts229
def te230 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 361650424108382357 60) (dP 361650424108386415 60)), (.Icc (dP (-1094731458635927703) 60) (dP (-1094731458635923641) 60)))
theorem ts230 : qA                   te229 te230 = true := by decide +kernel
theorem tv230 : qB 230 te230 :=
  qC 229 te229 te230 tv229 ts230
def te231 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 348189153489341591 60) (dP 348189153489345702 60)), (.Icc (dP (-1099087034395954717) 60) (dP (-1099087034395950603) 60)))
theorem ts231 : qA                   te230 te231 = true := by decide +kernel
theorem tv231 : qB 231 te231 :=
  qC 230 te230 te231 tv230 ts231
def te232 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 334675446864525692 60) (dP 334675446864529856 60)), (.Icc (dP (-1103277091691361540) 60) (dP (-1103277091691357372) 60)))
theorem ts232 : qA                   te231 te232 = true := by decide +kernel
theorem tv232 : qB 232 te232 :=
  qC 231 te231 te232 tv231 ts232
def te233 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 321111339348445037 60) (dP 321111339348449255 60)), (.Icc (dP (-1107300999514931725) 60) (dP (-1107300999514927503) 60)))
theorem ts233 : qA                   te232 te233 = true := by decide +kernel
theorem tv233 : qB 233 te233 :=
  qC 232 te232 te233 tv232 ts233
def te234 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 307498873645798838 60) (dP 307498873645803111 60)), (.Icc (dP (-1111158151880948139) 60) (dP (-1111158151880943862) 60)))
theorem ts234 : qA                   te233 te234 = true := by decide +kernel
theorem tv234 : qB 234 te234 :=
  qC 233 te233 te234 tv233 ts234
def te235 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 293840099743851331 60) (dP 293840099743855659 60)), (.Icc (dP (-1114847967916452180) 60) (dP (-1114847967916447849) 60)))
theorem ts235 : qA                   te234 te235 = true := by decide +kernel
theorem tv235 : qB 235 te235 :=
  qC 234 te234 te235 tv234 ts235
def te236 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 280137074603711231 60) (dP 280137074603715615 60)), (.Icc (dP (-1118369891948721113) 60) (dP (-1118369891948716726) 60)))
theorem ts236 : qA                   te235 te236 = true := by decide +kernel
theorem tv236 : qB 236 te236 :=
  qC 235 te235 te236 tv235 ts236
def te237 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 266391861850560953 60) (dP 266391861850565394 60)), (.Icc (dP (-1121723393588950333) 60) (dP (-1121723393588945889) 60)))
theorem ts237 : qA                   te236 te237 = true := by decide +kernel
theorem tv237 : qB 237 te237 :=
  qC 236 te236 te237 tv236 ts237
def te238 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 252606531462882258 60) (dP 252606531462886755 60)), (.Icc (dP (-1124907967812127969) 60) (dP (-1124907967812123467) 60)))
theorem ts238 : qA                   te237 te238 = true := by decide +kernel
theorem tv238 : qB 238 te238 :=
  qC 237 te237 te238 tv237 ts238
def te239 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 238783159460725099 60) (dP 238783159460729654 60)), (.Icc (dP (-1127923135033089795) 60) (dP (-1127923135033085235) 60)))
theorem ts239 : qA                   te238 te239 = true := by decide +kernel
theorem tv239 : qB 239 te239 :=
  qC 238 te238 te239 tv238 ts239
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te240 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 224923827593066642 60) (dP 224923827593071256 60)), (.Icc (dP (-1130768441178742991) 60) (dP (-1130768441178738373) 60)))
theorem ts240 : qA                   te239 te240 = true := by decide +kernel
theorem tv240 : qB 240 te240 :=
  qC 239 te239 te240 tv239 ts240
def te241 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 211030623024307527 60) (dP 211030623024312201 60)), (.Icc (dP (-1133443457756447880) 60) (dP (-1133443457756443203) 60)))
theorem ts241 : qA                   te240 te241 = true := by decide +kernel
theorem tv241 : qB 241 te241 :=
  qC 240 te240 te241 tv240 ts241
def te242 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 197105638019952587 60) (dP 197105638019957322 60)), (.Icc (dP (-1135947781918547345) 60) (dP (-1135947781918542607) 60)))
theorem ts242 : qA                   te241 te242 = true := by decide +kernel
theorem tv242 : qB 242 te242 :=
  qC 241 te241 te242 tv241 ts242
def te243 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 183150969631523358 60) (dP 183150969631528154 60)), (.Icc (dP (-1138281036523034201) 60) (dP (-1138281036523029402) 60)))
theorem ts243 : qA                   te242 te243 = true := by decide +kernel
theorem tv243 : qB 243 te243 :=
  qC 242 te242 te243 tv242 ts243
def te244 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 169168719380749834 60) (dP 169168719380754690 60)), (.Icc (dP (-1140442870190347398) 60) (dP (-1140442870190342537) 60)))
theorem ts244 : qA                   te243 te244 = true := by decide +kernel
theorem tv244 : qB 244 te244 :=
  qC 243 te243 te244 tv243 ts244
def te245 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 155160992943089021 60) (dP 155160992943093939 60)), (.Icc (dP (-1142432957356288487) 60) (dP (-1142432957356283563) 60)))
theorem ts245 : qA                   te244 te245 = true := by decide +kernel
theorem tv245 : qB 245 te245 :=
  qC 244 te244 te245 tv244 ts245
def te246 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 141129899830617964 60) (dP 141129899830622946 60)), (.Icc (dP (-1144250998321050393) 60) (dP (-1144250998321045407) 60)))
theorem ts246 : qA                   te245 te246 = true := by decide +kernel
theorem tv246 : qB 246 te246 :=
  qC 245 te245 te246 tv245 ts246
def te247 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 127077553074348986 60) (dP 127077553074354031 60)), (.Icc (dP (-1145896719294351104) 60) (dP (-1145896719294346054) 60)))
theorem ts247 : qA                   te246 te247 = true := by decide +kernel
theorem tv247 : qB 247 te247 :=
  qC 246 te246 te247 tv246 ts247
def te248 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 113006068906014986 60) (dP 113006068906020096 60)), (.Icc (dP (-1147369872436665478) 60) (dP (-1147369872436660363) 60)))
theorem ts248 : qA                   te247 te248 = true := by decide +kernel
theorem tv248 : qB 248 te248 :=
  qC 247 te247 te248 tv247 ts248
def te249 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 98917566439372728 60) (dP 98917566439377904 60)), (.Icc (dP (-1148670235896548965) 60) (dP (-1148670235896543785) 60)))
theorem ts249 : qA                   te248 te249 = true := by decide +kernel
theorem tv249 : qB 249 te249 :=
  qC 248 te248 te249 tv248 ts249
def te250 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 84814167351072105 60) (dP 84814167351077347 60)), (.Icc (dP (-1149797613844047620) 60) (dP (-1149797613844042374) 60)))
theorem ts250 : qA                   te249 te250 = true := by decide +kernel
theorem tv250 : qB 250 te250 :=
  qC 249 te249 te250 tv249 ts250
def te251 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 70697995561139436 60) (dP 70697995561144744 60)), (.Icc (dP (-1150751836500189372) 60) (dP (-1150751836500184059) 60)))
theorem ts251 : qA                   te250 te251 = true := by decide +kernel
theorem tv251 : qB 251 te251 :=
  qC 250 te250 te251 tv250 ts251
def te252 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 56571176913122923 60) (dP 56571176913128299 60)), (.Icc (dP (-1151532760162552113) 60) (dP (-1151532760162546731) 60)))
theorem ts252 : qA                   te251 te252 = true := by decide +kernel
theorem tv252 : qB 252 te252 :=
  qC 251 te251 te252 tv251 ts252
def te253 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 42435838853948436 60) (dP 42435838853953880 60)), (.Icc (dP (-1152140267226904753) 60) (dP (-1152140267226899303) 60)))
theorem ts253 : qA                   te252 te253 = true := by decide +kernel
theorem tv253 : qB 253 te253 :=
  qC 252 te252 te253 tv252 ts253
def te254 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 28294110113533826 60) (dP 28294110113539339 60)), (.Icc (dP (-1152574266204917988) 60) (dP (-1152574266204912468) 60)))
theorem ts254 : qA                   te253 te254 = true := by decide +kernel
theorem tv254 : qB 254 te254 :=
  qC 253 te253 te254 tv253 ts254
def te255 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 14148120384210033 60) (dP 14148120384215616 60)), (.Icc (dP (-1152834691737942102) 60) (dP (-1152834691737936512) 60)))
theorem ts255 : qA                   te254 te255 = true := by decide +kernel
theorem tv255 : qB 255 te255 :=
  qC 254 te254 te255 tv254 ts255
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te256 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-2746) 60) (dP 2907 60)), (.Icc (dP (-1152921504606849743) 60) (dP (-1152921504606844081) 60)))
theorem ts256 : qA                   te255 te256 = true := by decide +kernel
theorem tv256 : qB 256 te256 :=
  qC 255 te255 te256 tv255 ts256
def te257 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-14148120384215525) 60) (dP (-14148120384209801) 60)), (.Icc (dP (-1152834691737942175) 60) (dP (-1152834691737936442) 60)))
theorem ts257 : qA                   te256 te257 = true := by decide +kernel
theorem tv257 : qB 257 te257 :=
  qC 256 te256 te257 tv256 ts257
def te258 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-28294110113539319) 60) (dP (-28294110113533523) 60)), (.Icc (dP (-1152574266204918134) 60) (dP (-1152574266204912328) 60)))
theorem ts258 : qA                   te257 te258 = true := by decide +kernel
theorem tv258 : qB 258 te258 :=
  qC 257 te257 te258 tv257 ts258
def te259 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-42435838853953932) 60) (dP (-42435838853948062) 60)), (.Icc (dP (-1152140267226904973) 60) (dP (-1152140267226899093) 60)))
theorem ts259 : qA                   te258 te259 = true := by decide +kernel
theorem tv259 : qB 259 te259 :=
  qC 258 te258 te259 tv258 ts259
def te260 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-56571176913128423) 60) (dP (-56571176913122479) 60)), (.Icc (dP (-1151532760162552407) 60) (dP (-1151532760162546452) 60)))
theorem ts260 : qA                   te259 te260 = true := by decide +kernel
theorem tv260 : qB 260 te260 :=
  qC 259 te259 te260 tv259 ts260
def te261 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-70697995561144940) 60) (dP (-70697995561138921) 60)), (.Icc (dP (-1150751836500189740) 60) (dP (-1150751836500183710) 60)))
theorem ts261 : qA                   te260 te261 = true := by decide +kernel
theorem tv261 : qB 261 te261 :=
  qC 260 te260 te261 tv260 ts261
def te262 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-84814167351077615) 60) (dP (-84814167351071519) 60)), (.Icc (dP (-1149797613844048062) 60) (dP (-1149797613844041955) 60)))
theorem ts262 : qA                   te261 te262 = true := by decide +kernel
theorem tv262 : qB 262 te262 :=
  qC 261 te261 te262 tv261 ts262
def te263 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-98917566439378244) 60) (dP (-98917566439372071) 60)), (.Icc (dP (-1148670235896549480) 60) (dP (-1148670235896543296) 60)))
theorem ts263 : qA                   te262 te263 = true := by decide +kernel
theorem tv263 : qB 263 te263 :=
  qC 262 te262 te263 tv262 ts263
def te264 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-113006068906020509) 60) (dP (-113006068906014257) 60)), (.Icc (dP (-1147369872436666066) 60) (dP (-1147369872436659804) 60)))
theorem ts264 : qA                   te263 te264 = true := by decide +kernel
theorem tv264 : qB 264 te264 :=
  qC 263 te263 te264 tv263 ts264
def te265 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-127077553074354517) 60) (dP (-127077553074348185) 60)), (.Icc (dP (-1145896719294351766) 60) (dP (-1145896719294345425) 60)))
theorem ts265 : qA                   te264 te265 = true := by decide +kernel
theorem tv265 : qB 265 te265 :=
  qC 264 te264 te265 tv264 ts265
def te266 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-141129899830623505) 60) (dP (-141129899830617092) 60)), (.Icc (dP (-1144250998321051129) 60) (dP (-1144250998321044707) 60)))
theorem ts266 : qA                   te265 te266 = true := by decide +kernel
theorem tv266 : qB 266 te266 :=
  qC 265 te265 te266 tv265 ts266
def te267 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-155160992943094570) 60) (dP (-155160992943088077) 60)), (.Icc (dP (-1142432957356289297) 60) (dP (-1142432957356282793) 60)))
theorem ts267 : qA                   te266 te267 = true := by decide +kernel
theorem tv267 : qB 267 te267 :=
  qC 266 te266 te267 tv266 ts267
def te268 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-169168719380755393) 60) (dP (-169168719380748818) 60)), (.Icc (dP (-1140442870190348282) 60) (dP (-1140442870190341696) 60)))
theorem ts268 : qA                   te267 te268 = true := by decide +kernel
theorem tv268 : qB 268 te268 :=
  qC 267 te267 te268 tv267 ts268
def te269 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-183150969631528928) 60) (dP (-183150969631522271) 60)), (.Icc (dP (-1138281036523035159) 60) (dP (-1138281036523028490) 60)))
theorem ts269 : qA                   te268 te269 = true := by decide +kernel
theorem tv269 : qB 269 te269 :=
  qC 268 te268 te269 tv268 ts269
def te270 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-197105638019958168) 60) (dP (-197105638019951427) 60)), (.Icc (dP (-1135947781918548378) 60) (dP (-1135947781918541624) 60)))
theorem ts270 : qA                   te269 te270 = true := by decide +kernel
theorem tv270 : qB 270 te270 :=
  qC 269 te269 te270 tv269 ts270
def te271 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-211030623024313120) 60) (dP (-211030623024306293) 60)), (.Icc (dP (-1133443457756448988) 60) (dP (-1133443457756442148) 60)))
theorem ts271 : qA                   te270 te271 = true := by decide +kernel
theorem tv271 : qB 271 te271 :=
  qC 270 te270 te271 tv270 ts271
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te272 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-224923827593072248) 60) (dP (-224923827593065334) 60)), (.Icc (dP (-1130768441178744173) 60) (dP (-1130768441178737246) 60)))
theorem ts272 : qA                   te271 te272 = true := by decide +kernel
theorem tv272 : qB 272 te272 :=
  qC 271 te271 te272 tv271 ts272
def te273 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-238783159460730720) 60) (dP (-238783159460723718) 60)), (.Icc (dP (-1127923135033091051) 60) (dP (-1127923135033084037) 60)))
theorem ts273 : qA                   te272 te273 = true := by decide +kernel
theorem tv273 : qB 273 te273 :=
  qC 272 te272 te273 tv272 ts273
def te274 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-252606531462887896) 60) (dP (-252606531462880805) 60)), (.Icc (dP (-1124907967812129299) 60) (dP (-1124907967812122197) 60)))
theorem ts274 : qA                   te273 te274 = true := by decide +kernel
theorem tv274 : qB 274 te274 :=
  qC 273 te273 te274 tv273 ts274
def te275 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-266391861850566608) 60) (dP (-266391861850559428) 60)), (.Icc (dP (-1121723393588951738) 60) (dP (-1121723393588944547) 60)))
theorem ts275 : qA                   te274 te275 = true := by decide +kernel
theorem tv275 : qB 275 te275 :=
  qC 274 te274 te275 tv274 ts275
def te276 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-280137074603716902) 60) (dP (-280137074603709632) 60)), (.Icc (dP (-1118369891948722593) 60) (dP (-1118369891948715312) 60)))
theorem ts276 : qA                   te275 te276 = true := by decide +kernel
theorem tv276 : qB 276 te276 :=
  qC 275 te275 te276 tv275 ts276
def te277 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-293840099743857021) 60) (dP (-293840099743849659) 60)), (.Icc (dP (-1114847967916453735) 60) (dP (-1114847967916446362) 60)))
theorem ts277 : qA                   te276 te277 = true := by decide +kernel
theorem tv277 : qB 277 te277 :=
  qC 276 te276 te277 tv276 ts277
def te278 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-307498873645804547) 60) (dP (-307498873645797092) 60)), (.Icc (dP (-1111158151880949769) 60) (dP (-1111158151880942303) 60)))
theorem ts278 : qA                   te277 te278 = true := by decide +kernel
theorem tv278 : qB 278 te278 :=
  qC 277 te277 te278 tv277 ts278
def te279 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-321111339348450765) 60) (dP (-321111339348443217) 60)), (.Icc (dP (-1107300999514933431) 60) (dP (-1107300999514925871) 60)))
theorem ts279 : qA                   te278 te279 = true := by decide +kernel
theorem tv279 : qB 279 te279 :=
  qC 278 te278 te279 tv278 ts279
def te280 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-334675446864531442) 60) (dP (-334675446864523798) 60)), (.Icc (dP (-1103277091691363322) 60) (dP (-1103277091691355666) 60)))
theorem ts280 : qA                   te279 te280 = true := by decide +kernel
theorem tv280 : qB 280 te280 :=
  qC 279 te279 te280 tv279 ts280
def te281 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-348189153489347363) 60) (dP (-348189153489339623) 60)), (.Icc (dP (-1099087034395956575) 60) (dP (-1099087034395948823) 60)))
theorem ts281 : qA                   te280 te281 = true := by decide +kernel
theorem tv281 : qB 281 te281 :=
  qC 280 te280 te281 tv280 ts281
def te282 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-361650424108388152) 60) (dP (-361650424108380314) 60)), (.Icc (dP (-1094731458635929638) 60) (dP (-1094731458635921787) 60)))
theorem ts282 : qA                   te281 te282 = true := by decide +kernel
theorem tv282 : qB 282 te282 :=
  qC 281 te281 te282 tv281 ts282
def te283 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-375057231503813025) 60) (dP (-375057231503805088) 60)), (.Icc (dP (-1090211020344970902) 60) (dP (-1090211020344962953) 60)))
theorem ts283 : qA                   te282 te283 = true := by decide +kernel
theorem tv283 : qB 283 te283 :=
  qC 282 te282 te283 tv282 ts283
def te284 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-388407556659742344) 60) (dP (-388407556659734308) 60)), (.Icc (dP (-1085526400284459508) 60) (dP (-1085526400284451459) 60)))
theorem ts284 : qA                   te283 te284 = true := by decide +kernel
theorem tv284 : qB 284 te284 :=
  qC 283 te283 te284 tv283 ts284
def te285 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-401699389066313982) 60) (dP (-401699389066305845) 60)), (.Icc (dP (-1080678303940945182) 60) (dP (-1080678303940937032) 60)))
theorem ts285 : qA                   te284 te285 = true := by decide +kernel
theorem tv285 : qB 285 te285 :=
  qC 284 te284 te285 tv284 ts285
def te286 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-414930727022458712) 60) (dP (-414930727022450472) 60)), (.Icc (dP (-1075667461419904557) 60) (dP (-1075667461419896304) 60)))
theorem ts286 : qA                   te285 te286 = true := by decide +kernel
theorem tv286 : qB 286 te286 :=
  qC 285 te285 te286 tv285 ts286
def te287 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-428099577937349024) 60) (dP (-428099577937340680) 60)), (.Icc (dP (-1070494627335789974) 60) (dP (-1070494627335781618) 60)))
theorem ts287 : qA                   te286 te287 = true := by decide +kernel
theorem tv287 : qB 287 te287 :=
  qC 286 te286 te287 tv286 ts287
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te288 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-441203958630475976) 60) (dP (-441203958630467526) 60)), (.Icc (dP (-1065160580698387323) 60) (dP (-1065160580698378861) 60)))
theorem ts288 : qA                   te287 te288 = true := by decide +kernel
theorem tv288 : qB 288 te288 :=
  qC 287 te287 te288 tv287 ts288
def te289 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-454241895630308884) 60) (dP (-454241895630300327) 60)), (.Icc (dP (-1059666124795500030) 60) (dP (-1059666124795491462) 60)))
theorem ts289 : qA                   te288 te289 = true := by decide +kernel
theorem tv289 : qB 289 te289 :=
  qC 288 te288 te289 tv288 ts289
def te290 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-467211425471492873) 60) (dP (-467211425471484208) 60)), (.Icc (dP (-1054012087071976874) 60) (dP (-1054012087071968198) 60)))
theorem ts290 : qA                   te289 te290 = true := by decide +kernel
theorem tv290 : qB 290 te290 :=
  qC 289 te289 te290 tv289 ts290
def te291 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-480110594990539542) 60) (dP (-480110594990530768) 60)), (.Icc (dP (-1048199319005101831) 60) (dP (-1048199319005093047) 60)))
theorem ts291 : qA                   te290 te291 = true := by decide +kernel
theorem tv291 : qB 291 te291 :=
  qC 290 te290 te291 tv290 ts291
def te292 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-492937461619966197) 60) (dP (-492937461619957312) 60)), (.Icc (dP (-1042228695976364732) 60) (dP (-1042228695976355838) 60)))
theorem ts292 : qA                   te291 te292 = true := by decide +kernel
theorem tv292 : qB 292 te292 :=
  qC 291 te291 te292 tv291 ts292
def te293 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-505690093680839370) 60) (dP (-505690093680830373) 60)), (.Icc (dP (-1036101117139632027) 60) (dP (-1036101117139623022) 60)))
theorem ts293 : qA                   te292 te293 = true := by decide +kernel
theorem tv293 : qB 293 te293 :=
  qC 292 te292 te293 tv292 ts293
def te294 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-518366570673678560) 60) (dP (-518366570673669450) 60)), (.Icc (dP (-1029817505285737522) 60) (dP (-1029817505285728404) 60)))
theorem ts294 : qA                   te293 te294 = true := by decide +kernel
theorem tv294 : qB 294 te294 :=
  qC 293 te293 te294 tv293 ts294
def te295 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-530964983567676392) 60) (dP (-530964983567667168) 60)), (.Icc (dP (-1023378806703513472) 60) (dP (-1023378806703504239) 60)))
theorem ts295 : qA                   te294 te295 = true := by decide +kernel
theorem tv295 : qB 295 te295 :=
  qC 294 te294 te295 tv294 ts295
def te296 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-543483435088191636) 60) (dP (-543483435088182296) 60)), (.Icc (dP (-1016785991037282966) 60) (dP (-1016785991037273617) 60)))
theorem ts296 : qA                   te295 te296 = true := by decide +kernel
theorem tv296 : qB 296 te296 :=
  qC 295 te295 te296 tv295 ts296
def te297 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-555920040002471785) 60) (dP (-555920040002462328) 60)), (.Icc (dP (-1010040051140835056) 60) (dP (-1010040051140825589) 60)))
theorem ts297 : qA                   te296 te297 = true := by decide +kernel
theorem tv297 : qB 297 te297 :=
  qC 296 te296 te297 tv296 ts297
def te298 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-568272925403562176) 60) (dP (-568272925403552600) 60)), (.Icc (dP (-1003142002927904630) 60) (dP (-1003142002927895044) 60)))
theorem ts298 : qA                   te297 te298 = true := by decide +kernel
theorem tv298 : qB 298 te298 :=
  qC 297 te297 te298 tv297 ts298
def te299 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-580540230992358890) 60) (dP (-580540230992349193) 60)), (.Icc (dP (-996092885219179540) 60) (dP (-996092885219169834) 60)))
theorem ts299 : qA                   te298 te299 = true := by decide +kernel
theorem tv299 : qB 299 te299 :=
  qC 298 te298 te299 tv298 ts299
def te300 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-592720109357762949) 60) (dP (-592720109357753130) 60)), (.Icc (dP (-988893759585858027) 60) (dP (-988893759585848199) 60)))
theorem ts300 : qA                   te299 te300 = true := by decide +kernel
theorem tv300 : qB 300 te300 :=
  qC 299 te299 te300 tv299 ts300
def te301 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-604810726254893638) 60) (dP (-604810726254883695) 60)), (.Icc (dP (-981545710189780004) 60) (dP (-981545710189770053) 60)))
theorem ts301 : qA                   te300 te301 = true := by decide +kernel
theorem tv301 : qB 301 te301 :=
  qC 300 te300 te301 tv300 ts301
def te302 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-616810260881319032) 60) (dP (-616810260881308964) 60)), (.Icc (dP (-974049843620156271) 60) (dP (-974049843620146195) 60)))
theorem ts302 : qA                   te301 te302 = true := by decide +kernel
theorem tv302 : qB 302 te302 :=
  qC 301 te301 te302 tv301 ts302
def te303 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-628716906151262148) 60) (dP (-628716906151251955) 60)), (.Icc (dP (-966407288726920248) 60) (dP (-966407288726910046) 60)))
theorem ts303 : qA                   te302 te303 = true := by decide +kernel
theorem tv303 : qB 303 te303 :=
  qC 302 te302 te303 tv302 ts303
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te304 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-640528868967741417) 60) (dP (-640528868967731097) 60)), (.Icc (dP (-958619196450727332) 60) (dP (-958619196450717002) 60)))
theorem ts304 : qA                   te303 te304 = true := by decide +kernel
theorem tv304 : qB 304 te304 :=
  qC 303 te303 te304 tv303 ts304
def te305 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-652244370492604491) 60) (dP (-652244370492594043) 60)), (.Icc (dP (-950686739649627462) 60) (dP (-950686739649617003) 60)))
theorem ts305 : qA                   te304 te305 = true := by decide +kernel
theorem tv305 : qB 305 te305 :=
  qC 304 te304 te305 tv304 ts305
def te306 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-663861646414414728) 60) (dP (-663861646414404149) 60)), (.Icc (dP (-942611112922437014) 60) (dP (-942611112922426424) 60)))
theorem ts306 : qA                   te305 te306 = true := by decide +kernel
theorem tv306 : qB 306 te306 :=
  qC 305 te305 te306 tv305 ts306
def te307 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-675378947214150001) 60) (dP (-675378947214139289) 60)), (.Icc (dP (-934393532428836614) 60) (dP (-934393532428825892) 60)))
theorem ts307 : qA                   te306 te307 = true := by decide +kernel
theorem tv307 : qB 307 te307 :=
  qC 306 te306 te307 tv306 ts307
def te308 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-686794538428673832) 60) (dP (-686794538428662986) 60)), (.Icc (dP (-926035235706221962) 60) (dP (-926035235706211106) 60)))
theorem ts308 : qA                   te307 te308 = true := by decide +kernel
theorem tv308 : qB 308 te308 :=
  qC 307 te307 te308 tv307 ts308
def te309 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-698106700911939159) 60) (dP (-698106700911928177) 60)), (.Icc (dP (-917537481483335251) 60) (dP (-917537481483324259) 60)))
theorem ts309 : qA                   te308 te309 = true := by decide +kernel
theorem tv309 : qB 309 te309 :=
  qC 308 te308 te309 tv308 ts309
def te310 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-709313731093885406) 60) (dP (-709313731093874286) 60)), (.Icc (dP (-908901549490705252) 60) (dP (-908901549490694122) 60)))
theorem ts310 : qA                   te309 te310 = true := by decide +kernel
theorem tv310 : qB 310 te310 :=
  qC 309 te309 te310 tv309 ts310
def te311 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-720413941236989867) 60) (dP (-720413941236978609) 60)), (.Icc (dP (-900128740267924600) 60) (dP (-900128740267913331) 60)))
theorem ts311 : qA                   te310 te311 = true := by decide +kernel
theorem tv311 : qB 311 te311 :=
  qC 310 te310 te311 tv310 ts311
def te312 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-731405659690434775) 60) (dP (-731405659690423376) 60)), (.Icc (dP (-891220374967793318) 60) (dP (-891220374967781908) 60)))
theorem ts312 : qA                   te311 te312 = true := by decide +kernel
theorem tv312 : qB 312 te312 :=
  qC 311 te311 te312 tv311 ts312
def te313 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-742287231141851757) 60) (dP (-742287231141840215) 60)), (.Icc (dP (-882177795157358062) 60) (dP (-882177795157346510) 60)))
theorem ts313 : qA                   te312 te313 = true := by decide +kernel
theorem tv313 : qB 313 te313 :=
  qC 312 te312 te313 tv312 ts313
def te314 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-753057016866605796) 60) (dP (-753057016866594109) 60)), (.Icc (dP (-873002362615877063) 60) (dP (-873002362615865366) 60)))
theorem ts314 : qA                   te313 te314 = true := by decide +kernel
theorem tv314 : qB 314 te314 :=
  qC 313 te313 te314 tv313 ts314
def te315 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-763713394974581129) 60) (dP (-763713394974569296) 60)), (.Icc (dP (-863695459129741173) 60) (dP (-863695459129729330) 60)))
theorem ts315 : qA                   te314 te315 = true := by decide +kernel
theorem tv315 : qB 315 te315 :=
  qC 314 te314 te315 tv314 ts315
def te316 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-774254760654431934) 60) (dP (-774254760654419953) 60)), (.Icc (dP (-854258486284381923) 60) (dP (-854258486284369932) 60)))
theorem ts316 : qA                   te315 te316 = true := by decide +kernel
theorem tv316 : qB 316 te316 :=
  qC 315 te315 te316 tv315 ts316
def te317 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-784679526415261016) 60) (dP (-784679526415248886) 60)), (.Icc (dP (-844692865253197910) 60) (dP (-844692865253185769) 60)))
theorem ts317 : qA                   te316 te317 = true := by decide +kernel
theorem tv317 : qB 317 te317 :=
  qC 316 te316 te317 tv316 ts317
def te318 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-794986122325690096) 60) (dP (-794986122325677815) 60)), (.Icc (dP (-835000036583531311) 60) (dP (-835000036583519019) 60)))
theorem ts318 : qA                   te317 te318 = true := by decide +kernel
theorem tv318 : qB 318 te318 :=
  qC 317 te317 te318 tv317 ts318
def te319 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-805172996250285703) 60) (dP (-805172996250273268) 60)), (.Icc (dP (-825181459979726752) 60) (dP (-825181459979714307) 60)))
theorem ts319 : qA                   te318 te319 = true := by decide +kernel
theorem tv319 : qB 319 te319 :=
  qC 318 te318 te319 tv318 ts319
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te320 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-815238614083305060) 60) (dP (-815238614083292470) 60)), (.Icc (dP (-815238614083305203) 60) (dP (-815238614083292603) 60)))
theorem ts320 : qA                   te319 te320 = true := by decide +kernel
theorem tv320 : qB 320 te320 :=
  qC 319 te319 te320 tv319 ts320
def te321 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-825181459979726766) 60) (dP (-825181459979714020) 60)), (.Icc (dP (-805172996250286003) 60) (dP (-805172996250273247) 60)))
theorem ts321 : qA                   te320 te321 = true := by decide +kernel
theorem tv321 : qB 321 te321 :=
  qC 320 te320 te321 tv320 ts321
def te322 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-835000036583531483) 60) (dP (-835000036583518578) 60)), (.Icc (dP (-794986122325690553) 60) (dP (-794986122325677638) 60)))
theorem ts322 : qA                   te321 te322 = true := by decide +kernel
theorem tv322 : qB 322 te322 :=
  qC 321 te321 te322 tv321 ts322
def te323 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-844692865253198240) 60) (dP (-844692865253185174) 60)), (.Icc (dP (-784679526415261630) 60) (dP (-784679526415248554) 60)))
theorem ts323 : qA                   te322 te323 = true := by decide +kernel
theorem tv323 : qB 323 te323 :=
  qC 322 te322 te323 tv322 ts323
def te324 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-854258486284382411) 60) (dP (-854258486284369182) 60)), (.Icc (dP (-774254760654432706) 60) (dP (-774254760654419467) 60)))
theorem ts324 : qA                   te323 te324 = true := by decide +kernel
theorem tv324 : qB 324 te324 :=
  qC 323 te323 te324 tv323 ts324
def te325 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-863695459129741818) 60) (dP (-863695459129728425) 60)), (.Icc (dP (-763713394974582058) 60) (dP (-763713394974568655) 60)))
theorem ts325 : qA                   te324 te325 = true := by decide +kernel
theorem tv325 : qB 325 te325 :=
  qC 324 te324 te325 tv324 ts325
def te326 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-873002362615877866) 60) (dP (-873002362615864306) 60)), (.Icc (dP (-753057016866606883) 60) (dP (-753057016866593313) 60)))
theorem ts326 : qA                   te325 te326 = true := by decide +kernel
theorem tv326 : qB 326 te326 :=
  qC 325 te325 te326 tv325 ts326
def te327 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-882177795157359024) 60) (dP (-882177795157345295) 60)), (.Icc (dP (-742287231141853002) 60) (dP (-742287231141839263) 60)))
theorem ts327 : qA                   te326 te327 = true := by decide +kernel
theorem tv327 : qB 327 te327 :=
  qC 326 te326 te327 tv326 ts327
def te328 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-891220374967794438) 60) (dP (-891220374967780538) 60)), (.Icc (dP (-731405659690436178) 60) (dP (-731405659690422268) 60)))
theorem ts328 : qA                   te327 te328 = true := by decide +kernel
theorem tv328 : qB 328 te328 :=
  qC 327 te327 te328 tv327 ts328
def te329 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-900128740267925878) 60) (dP (-900128740267911805) 60)), (.Icc (dP (-720413941236991429) 60) (dP (-720413941236977345) 60)))
theorem ts329 : qA                   te328 te329 = true := by decide +kernel
theorem tv329 : qB 329 te329 :=
  qC 328 te328 te329 tv328 ts329
def te330 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-908901549490706689) 60) (dP (-908901549490692441) 60)), (.Icc (dP (-709313731093887125) 60) (dP (-709313731093872867) 60)))
theorem ts330 : qA                   te329 te330 = true := by decide +kernel
theorem tv330 : qB 330 te330 :=
  qC 329 te329 te330 tv329 ts330
def te331 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-917537481483336847) 60) (dP (-917537481483322422) 60)), (.Icc (dP (-698106700911941037) 60) (dP (-698106700911926602) 60)))
theorem ts331 : qA                   te330 te331 = true := by decide +kernel
theorem tv331 : qB 331 te331 :=
  qC 330 te330 te331 tv330 ts331
def te332 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-926035235706223718) 60) (dP (-926035235706209113) 60)), (.Icc (dP (-686794538428675868) 60) (dP (-686794538428661254) 60)))
theorem ts332 : qA                   te331 te332 = true := by decide +kernel
theorem tv332 : qB 332 te332 :=
  qC 331 te331 te332 tv331 ts332
def te333 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-934393532428838531) 60) (dP (-934393532428823744) 60)), (.Icc (dP (-675378947214152195) 60) (dP (-675378947214137400) 60)))
theorem ts333 : qA                   te332 te333 = true := by decide +kernel
theorem tv333 : qB 333 te333 :=
  qC 332 te332 te333 tv332 ts333
def te334 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-942611112922439090) 60) (dP (-942611112922424120) 60)), (.Icc (dP (-663861646414417081) 60) (dP (-663861646414402102) 60)))
theorem ts334 : qA                   te333 te334 = true := by decide +kernel
theorem tv334 : qB 334 te334 :=
  qC 333 te333 te334 tv333 ts334
def te335 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-950686739649629698) 60) (dP (-950686739649614542) 60)), (.Icc (dP (-652244370492607004) 60) (dP (-652244370492591839) 60)))
theorem ts335 : qA                   te334 te335 = true := by decide +kernel
theorem tv335 : qB 335 te335 :=
  qC 334 te334 te335 tv334 ts335
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te336 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-958619196450729729) 60) (dP (-958619196450714384) 60)), (.Icc (dP (-640528868967744090) 60) (dP (-640528868967728736) 60)))
theorem ts336 : qA                   te335 te336 = true := by decide +kernel
theorem tv336 : qB 336 te336 :=
  qC 335 te335 te336 tv335 ts336
def te337 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-966407288726922806) 60) (dP (-966407288726907270) 60)), (.Icc (dP (-628716906151264981) 60) (dP (-628716906151249436) 60)))
theorem ts337 : qA                   te336 te337 = true := by decide +kernel
theorem tv337 : qB 337 te337 :=
  qC 336 te336 te337 tv336 ts337
def te338 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-974049843620158990) 60) (dP (-974049843620143260) 60)), (.Icc (dP (-616810260881322025) 60) (dP (-616810260881306287) 60)))
theorem ts338 : qA                   te337 te338 = true := by decide +kernel
theorem tv338 : qB 338 te338 :=
  qC 337 te337 te338 tv337 ts338
def te339 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-981545710189782884) 60) (dP (-981545710189766960) 60)), (.Icc (dP (-604810726254896792) 60) (dP (-604810726254880859) 60)))
theorem ts339 : qA                   te338 te339 = true := by decide +kernel
theorem tv339 : qB 339 te339 :=
  qC 338 te338 te339 tv338 ts339
def te340 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-988893759585861069) 60) (dP (-988893759585844947) 60)), (.Icc (dP (-592720109357766265) 60) (dP (-592720109357750135) 60)))
theorem ts340 : qA                   te339 te340 = true := by decide +kernel
theorem tv340 : qB 340 te340 :=
  qC 339 te339 te340 tv339 ts340
def te341 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-996092885219182745) 60) (dP (-996092885219166422) 60)), (.Icc (dP (-580540230992362368) 60) (dP (-580540230992346038) 60)))
theorem ts341 : qA                   te340 te341 = true := by decide +kernel
theorem tv341 : qB 341 te341 :=
  qC 340 te340 te341 tv340 ts341
def te342 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1003142002927907998) 60) (dP (-1003142002927891473) 60)), (.Icc (dP (-568272925403565817) 60) (dP (-568272925403549284) 60)))
theorem ts342 : qA                   te341 te342 = true := by decide +kernel
theorem tv342 : qB 342 te342 :=
  qC 341 te341 te342 tv341 ts342
def te343 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1010040051140838588) 60) (dP (-1010040051140821858) 60)), (.Icc (dP (-555920040002475589) 60) (dP (-555920040002458850) 60)))
theorem ts343 : qA                   te342 te343 = true := by decide +kernel
theorem tv343 : qB 343 te343 :=
  qC 342 te342 te343 tv342 ts343
def te344 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1016785991037286663) 60) (dP (-1016785991037269725) 60)), (.Icc (dP (-543483435088195604) 60) (dP (-543483435088178657) 60)))
theorem ts344 : qA                   te343 te344 = true := by decide +kernel
theorem tv344 : qB 344 te344 :=
  qC 343 te343 te344 tv343 ts344
def te345 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1023378806703517334) 60) (dP (-1023378806703500186) 60)), (.Icc (dP (-530964983567680524) 60) (dP (-530964983567663367) 60)))
theorem ts345 : qA                   te344 te345 = true := by decide +kernel
theorem tv345 : qB 345 te345 :=
  qC 344 te344 te345 tv344 ts345
def te346 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1029817505285741550) 60) (dP (-1029817505285724189) 60)), (.Icc (dP (-518366570673682856) 60) (dP (-518366570673665487) 60)))
theorem ts346 : qA                   te345 te346 = true := by decide +kernel
theorem tv346 : qB 346 te346 :=
  qC 345 te345 te346 tv345 ts346
def te347 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1036101117139636221) 60) (dP (-1036101117139618645) 60)), (.Icc (dP (-505690093680843831) 60) (dP (-505690093680826248) 60)))
theorem ts347 : qA                   te346 te347 = true := by decide +kernel
theorem tv347 : qB 347 te347 :=
  qC 346 te346 te347 tv346 ts347
def te348 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1042228695976369093) 60) (dP (-1042228695976351299) 60)), (.Icc (dP (-492937461619970824) 60) (dP (-492937461619953024) 60)))
theorem ts348 : qA                   te347 te348 = true := by decide +kernel
theorem tv348 : qB 348 te348 :=
  qC 347 te347 te348 tv347 ts348
def te349 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1048199319005106359) 60) (dP (-1048199319005088344) 60)), (.Icc (dP (-480110594990544335) 60) (dP (-480110594990526315) 60)))
theorem ts349 : qA                   te348 te349 = true := by decide +kernel
theorem tv349 : qB 349 te349 :=
  qC 348 te348 te349 tv348 ts349
def te350 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1054012087071981570) 60) (dP (-1054012087071963331) 60)), (.Icc (dP (-467211425471497832) 60) (dP (-467211425471479589) 60)))
theorem ts350 : qA                   te349 te350 = true := by decide +kernel
theorem tv350 : qB 350 te350 :=
  qC 349 te349 te350 tv349 ts350
def te351 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1059666124795504895) 60) (dP (-1059666124795486430) 60)), (.Icc (dP (-454241895630314010) 60) (dP (-454241895630295541) 60)))
theorem ts351 : qA                   te350 te351 = true := by decide +kernel
theorem tv351 : qB 351 te351 :=
  qC 350 te350 te351 tv350 ts351
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te352 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1065160580698392357) 60) (dP (-1065160580698373663) 60)), (.Icc (dP (-441203958630481271) 60) (dP (-441203958630462574) 60)))
theorem ts352 : qA                   te351 te352 = true := by decide +kernel
theorem tv352 : qB 352 te352 :=
  qC 351 te351 te352 tv351 ts352
def te353 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1070494627335795178) 60) (dP (-1070494627335776252) 60)), (.Icc (dP (-428099577937354488) 60) (dP (-428099577937335560) 60)))
theorem ts353 : qA                   te352 te353 = true := by decide +kernel
theorem tv353 : qB 353 te353 :=
  qC 352 te352 te353 tv352 ts353
def te354 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1075667461419909931) 60) (dP (-1075667461419890771) 60)), (.Icc (dP (-414930727022464346) 60) (dP (-414930727022445184) 60)))
theorem ts354 : qA                   te353 te354 = true := by decide +kernel
theorem tv354 : qB 354 te354 :=
  qC 353 te353 te354 tv353 ts354
def te355 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1080678303940950727) 60) (dP (-1080678303940931331) 60)), (.Icc (dP (-401699389066319786) 60) (dP (-401699389066300388) 60)))
theorem ts355 : qA                   te354 te355 = true := by decide +kernel
theorem tv355 : qB 355 te355 :=
  qC 354 te354 te355 tv354 ts355
def te356 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1085526400284465225) 60) (dP (-1085526400284445590) 60)), (.Icc (dP (-388407556659748319) 60) (dP (-388407556659728681) 60)))
theorem ts356 : qA                   te355 te356 = true := by decide +kernel
theorem tv356 : qB 356 te356 :=
  qC 355 te355 te356 tv355 ts356
def te357 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1090211020344976793) 60) (dP (-1090211020344956914) 60)), (.Icc (dP (-375057231503819172) 60) (dP (-375057231503799291) 60)))
theorem ts357 : qA                   te356 te357 = true := by decide +kernel
theorem tv357 : qB 357 te357 :=
  qC 356 te356 te357 tv356 ts357
def te358 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1094731458635935703) 60) (dP (-1094731458635915578) 60)), (.Icc (dP (-361650424108394472) 60) (dP (-361650424108374345) 60)))
theorem ts358 : qA                   te357 te358 = true := by decide +kernel
theorem tv358 : qB 358 te358 :=
  qC 357 te357 te358 tv357 ts358
def te359 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1099087034395962816) 60) (dP (-1099087034395942442) 60)), (.Icc (dP (-348189153489353858) 60) (dP (-348189153489333482) 60)))
theorem ts359 : qA                   te358 te359 = true := by decide +kernel
theorem tv359 : qB 359 te359 :=
  qC 358 te358 te359 tv358 ts359
def te360 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1103277091691369738) 60) (dP (-1103277091691349113) 60)), (.Icc (dP (-334675446864538111) 60) (dP (-334675446864517483) 60)))
theorem ts360 : qA                   te359 te360 = true := by decide +kernel
theorem tv360 : qB 360 te360 :=
  qC 359 te359 te360 tv359 ts360
def te361 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1107300999514940024) 60) (dP (-1107300999514919144) 60)), (.Icc (dP (-321111339348457610) 60) (dP (-321111339348436727) 60)))
theorem ts361 : qA                   te360 te361 = true := by decide +kernel
theorem tv361 : qB 361 te361 :=
  qC 360 te360 te361 tv360 ts361
def te362 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1111158151880956540) 60) (dP (-1111158151880935402) 60)), (.Icc (dP (-307498873645811569) 60) (dP (-307498873645790428) 60)))
theorem ts362 : qA                   te361 te362 = true := by decide +kernel
theorem tv362 : qB 362 te362 :=
  qC 361 te361 te362 tv361 ts362
def te363 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1114847967916460685) 60) (dP (-1114847967916439286) 60)), (.Icc (dP (-293840099743864221) 60) (dP (-293840099743842819) 60)))
theorem ts363 : qA                   te362 te363 = true := by decide +kernel
theorem tv363 : qB 363 te363 :=
  qC 362 te362 te363 tv362 ts363
def te364 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1118369891948729722) 60) (dP (-1118369891948708059) 60)), (.Icc (dP (-280137074603724281) 60) (dP (-280137074603702614) 60)))
theorem ts364 : qA                   te363 te364 = true := by decide +kernel
theorem tv364 : qB 364 te364 :=
  qC 363 te363 te364 tv363 ts364
def te365 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1121723393588959047) 60) (dP (-1121723393588937117) 60)), (.Icc (dP (-266391861850574166) 60) (dP (-266391861850552232) 60)))
theorem ts365 : qA                   te364 te365 = true := by decide +kernel
theorem tv365 : qB 365 te365 :=
  qC 364 te364 te365 tv364 ts365
def te366 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1124907967812136790) 60) (dP (-1124907967812114589) 60)), (.Icc (dP (-252606531462895635) 60) (dP (-252606531462873430) 60)))
theorem ts366 : qA                   te365 te366 = true := by decide +kernel
theorem tv366 : qB 366 te366 :=
  qC 365 te365 te366 tv365 ts366
def te367 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1127923135033098724) 60) (dP (-1127923135033076250) 60)), (.Icc (dP (-238783159460738642) 60) (dP (-238783159460716162) 60)))
theorem ts367 : qA                   te366 te367 = true := by decide +kernel
theorem tv367 : qB 367 te367 :=
  qC 366 te366 te367 tv366 ts367
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te368 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1130768441178752030) 60) (dP (-1130768441178729279) 60)), (.Icc (dP (-224923827593080353) 60) (dP (-224923827593057596) 60)))
theorem ts368 : qA                   te367 te368 = true := by decide +kernel
theorem tv368 : qB 368 te368 :=
  qC 367 te367 te368 tv367 ts368
def te369 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1133443457756457030) 60) (dP (-1133443457756433999) 60)), (.Icc (dP (-211030623024321409) 60) (dP (-211030623024298372) 60)))
theorem ts369 : qA                   te368 te369 = true := by decide +kernel
theorem tv369 : qB 369 te369 :=
  qC 368 te368 te369 tv368 ts369
def te370 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1135947781918556607) 60) (dP (-1135947781918533292) 60)), (.Icc (dP (-197105638019966642) 60) (dP (-197105638019943321) 60)))
theorem ts370 : qA                   te369 te370 = true := by decide +kernel
theorem tv370 : qB 370 te370 :=
  qC 369 te369 te370 tv369 ts370
def te371 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1138281036523043576) 60) (dP (-1138281036523019974) 60)), (.Icc (dP (-183150969631537588) 60) (dP (-183150969631513980) 60)))
theorem ts371 : qA                   te370 te371 = true := by decide +kernel
theorem tv371 : qB 371 te371 :=
  qC 370 te370 te371 tv370 ts371
def te372 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1140442870190356888) 60) (dP (-1140442870190332995) 60)), (.Icc (dP (-169168719380764240) 60) (dP (-169168719380740341) 60)))
theorem ts372 : qA                   te371 te372 = true := by decide +kernel
theorem tv372 : qB 372 te372 :=
  qC 371 te371 te372 tv371 ts372
def te373 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1142432957356298093) 60) (dP (-1142432957356273906) 60)), (.Icc (dP (-155160992943103606) 60) (dP (-155160992943079412) 60)))
theorem ts373 : qA                   te372 te373 = true := by decide +kernel
theorem tv373 : qB 373 te373 :=
  qC 372 te372 te373 tv372 ts373
def te374 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1144250998321060117) 60) (dP (-1144250998321035632) 60)), (.Icc (dP (-141129899830632730) 60) (dP (-141129899830608239) 60)))
theorem ts374 : qA                   te373 te374 = true := by decide +kernel
theorem tv374 : qB 374 te374 :=
  qC 373 te373 te374 tv373 ts374
def te375 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1145896719294360947) 60) (dP (-1145896719294336161) 60)), (.Icc (dP (-127077553074363935) 60) (dP (-127077553074339141) 60)))
theorem ts375 : qA                   te374 te375 = true := by decide +kernel
theorem tv375 : qB 375 te375 :=
  qC 374 te374 te375 tv374 ts375
def te376 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1147369872436675441) 60) (dP (-1147369872436650350) 60)), (.Icc (dP (-113006068906030120) 60) (dP (-113006068906005021) 60)))
theorem ts376 : qA                   te375 te376 = true := by decide +kernel
theorem tv376 : qB 376 te376 :=
  qC 375 te375 te376 tv375 ts376
def te377 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1148670235896559050) 60) (dP (-1148670235896533650) 60)), (.Icc (dP (-98917566439388050) 60) (dP (-98917566439362642) 60)))
theorem ts377 : qA                   te376 te377 = true := by decide +kernel
theorem tv377 : qB 377 te377 :=
  qC 376 te376 te377 tv376 ts377
def te378 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1149797613844057829) 60) (dP (-1149797613844032116) 60)), (.Icc (dP (-84814167351087617) 60) (dP (-84814167351061896) 60)))
theorem ts378 : qA                   te377 te378 = true := by decide +kernel
theorem tv378 : qB 378 te378 :=
  qC 377 te377 te378 tv377 ts378
def te379 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1150751836500199706) 60) (dP (-1150751836500173676) 60)), (.Icc (dP (-70697995561155139) 60) (dP (-70697995561129101) 60)))
theorem ts379 : qA                   te378 te379 = true := by decide +kernel
theorem tv379 : qB 379 te379 :=
  qC 378 te378 te379 tv378 ts379
def te380 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1151532760162562573) 60) (dP (-1151532760162536223) 60)), (.Icc (dP (-56571176913138820) 60) (dP (-56571176913112462) 60)))
theorem ts380 : qA                   te379 te380 = true := by decide +kernel
theorem tv380 : qB 380 te380 :=
  qC 379 te379 te380 tv379 ts380
def te381 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152140267226915341) 60) (dP (-1152140267226888666) 60)), (.Icc (dP (-42435838853964529) 60) (dP (-42435838853937846) 60)))
theorem ts381 : qA                   te380 te381 = true := by decide +kernel
theorem tv381 : qB 381 te381 :=
  qC 380 te380 te381 tv380 ts381
def te382 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152574266204928705) 60) (dP (-1152574266204901702) 60)), (.Icc (dP (-28294110113550117) 60) (dP (-28294110113523106) 60)))
theorem ts382 : qA                   te381 te382 = true := by decide +kernel
theorem tv382 : qB 382 te382 :=
  qC 381 te381 te382 tv381 ts382
def te383 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152834691737952950) 60) (dP (-1152834691737925615) 60)), (.Icc (dP (-14148120384226525) 60) (dP (-14148120384199182) 60)))
theorem ts383 : qA                   te382 te383 = true := by decide +kernel
theorem tv383 : qB 383 te383 :=
  qC 382 te382 te383 tv382 ts383
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te384 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152921504606860724) 60) (dP (-1152921504606833052) 60)), (.Icc (dP (-13950) 60) (dP 13729 60)))
theorem ts384 : qA                   te383 te384 = true := by decide +kernel
theorem tv384 : qB 384 te384 :=
  qC 383 te383 te384 tv383 ts384
def te385 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152834691737953291) 60) (dP (-1152834691737925279) 60)), (.Icc (dP 14148120384198624 60) (dP 14148120384226642 60)))
theorem ts385 : qA                   te384 te385 = true := by decide +kernel
theorem tv385 : qB 385 te385 :=
  qC 384 te384 te385 tv384 ts385
def te386 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152574266204929387) 60) (dP (-1152574266204901030) 60)), (.Icc (dP 28294110113522210 60) (dP 28294110113550572 60)))
theorem ts386 : qA                   te385 te386 = true := by decide +kernel
theorem tv386 : qB 386 te386 :=
  qC 385 te385 te386 tv385 ts386
def te387 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1152140267226916363) 60) (dP (-1152140267226887657) 60)), (.Icc (dP 42435838853936611 60) (dP 42435838853965322 60)))
theorem ts387 : qA                   te386 te387 = true := by decide +kernel
theorem tv387 : qB 387 te387 :=
  qC 386 te386 te387 tv386 ts387
def te388 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1151532760162563936) 60) (dP (-1151532760162534877) 60)), (.Icc (dP 56571176913110887 60) (dP 56571176913139951 60)))
theorem ts388 : qA                   te387 te388 = true := by decide +kernel
theorem tv388 : qB 388 te388 :=
  qC 387 te387 te388 tv387 ts388
def te389 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1150751836500201410) 60) (dP (-1150751836500171993) 60)), (.Icc (dP 70697995561127187 60) (dP 70697995561156608 60)))
theorem ts389 : qA                   te388 te389 = true := by decide +kernel
theorem tv389 : qB 389 te389 :=
  qC 388 te388 te389 tv388 ts389
def te390 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1149797613844059875) 60) (dP (-1149797613844030096) 60)), (.Icc (dP 84814167351059642 60) (dP 84814167351089425 60)))
theorem ts390 : qA                   te389 te390 = true := by decide +kernel
theorem tv390 : qB 390 te390 :=
  qC 389 te389 te390 tv389 ts390
def te391 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1148670235896561438) 60) (dP (-1148670235896531293) 60)), (.Icc (dP 98917566439360049 60) (dP 98917566439390198 60)))
theorem ts391 : qA                   te390 te391 = true := by decide +kernel
theorem tv391 : qB 391 te391 :=
  qC 390 te390 te391 tv390 ts391
def te392 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1147369872436678170) 60) (dP (-1147369872436647655) 60)), (.Icc (dP 113006068906002088 60) (dP 113006068906032608 60)))
theorem ts392 : qA                   te391 te392 = true := by decide +kernel
theorem tv392 : qB 392 te392 :=
  qC 391 te391 te392 tv391 ts392
def te393 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1145896719294364018) 60) (dP (-1145896719294333128) 60)), (.Icc (dP 127077553074335868 60) (dP 127077553074366764 60)))
theorem ts393 : qA                   te392 te393 = true := by decide +kernel
theorem tv393 : qB 393 te393 :=
  qC 392 te392 te393 tv392 ts393
def te394 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1144250998321063531) 60) (dP (-1144250998321032261) 60)), (.Icc (dP 141129899830604625 60) (dP 141129899830635901 60)))
theorem ts394 : qA                   te393 te394 = true := by decide +kernel
theorem tv394 : qB 394 te394 :=
  qC 393 te393 te394 tv393 ts394
def te395 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1142432957356301851) 60) (dP (-1142432957356270196) 60)), (.Icc (dP 155160992943075458 60) (dP 155160992943107118 60)))
theorem ts395 : qA                   te394 te395 = true := by decide +kernel
theorem tv395 : qB 395 te395 :=
  qC 394 te394 te395 tv394 ts395
def te396 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1140442870190360990) 60) (dP (-1140442870190328946) 60)), (.Icc (dP 169168719380736045 60) (dP 169168719380768095 60)))
theorem ts396 : qA                   te395 te396 = true := by decide +kernel
theorem tv396 : qB 396 te396 :=
  qC 395 te395 te396 tv395 ts396
def te397 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1138281036523048024) 60) (dP (-1138281036523015585) 60)), (.Icc (dP 183150969631509342 60) (dP 183150969631541785 60)))
theorem ts397 : qA                   te396 te397 = true := by decide +kernel
theorem tv397 : qB 397 te397 :=
  qC 396 te396 te397 tv396 ts397
def te398 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1135947781918561400) 60) (dP (-1135947781918528562) 60)), (.Icc (dP 197105638019938341 60) (dP 197105638019971182 60)))
theorem ts398 : qA                   te397 te398 = true := by decide +kernel
theorem tv398 : qB 398 te398 :=
  qC 397 te397 te398 tv397 ts398
def te399 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1133443457756462169) 60) (dP (-1133443457756428927) 60)), (.Icc (dP 211030623024293048 60) (dP 211030623024326293 60)))
theorem ts399 : qA                   te398 te399 = true := by decide +kernel
theorem tv399 : qB 399 te399 :=
  qC 398 te398 te399 tv398 ts399
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te400 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1130768441178757516) 60) (dP (-1130768441178723864) 60)), (.Icc (dP 224923827593051928 60) (dP 224923827593085582 60)))
theorem ts400 : qA                   te399 te400 = true := by decide +kernel
theorem tv400 : qB 400 te400 :=
  qC 399 te399 te400 tv399 ts400
def te401 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1127923135033104558) 60) (dP (-1127923135033070493) 60)), (.Icc (dP 238783159460710149 60) (dP 238783159460744217 60)))
theorem ts401 : qA                   te400 te401 = true := by decide +kernel
theorem tv401 : qB 401 te401 :=
  qC 400 te400 te401 tv400 ts401
def te402 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1124907967812142972) 60) (dP (-1124907967812108489) 60)), (.Icc (dP 252606531462867070 60) (dP 252606531462901557 60)))
theorem ts402 : qA                   te401 te402 = true := by decide +kernel
theorem tv402 : qB 402 te402 :=
  qC 401 te401 te402 tv401 ts402
def te403 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1121723393588965578) 60) (dP (-1121723393588930672) 60)), (.Icc (dP 266391861850545525 60) (dP 266391861850580435 60)))
theorem ts403 : qA                   te402 te403 = true := by decide +kernel
theorem tv403 : qB 403 te403 :=
  qC 402 te402 te403 tv402 ts403
def te404 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1118369891948736603) 60) (dP (-1118369891948701268) 60)), (.Icc (dP 280137074603695560 60) (dP 280137074603730898 60)))
theorem ts404 : qA                   te403 te404 = true := by decide +kernel
theorem tv404 : qB 404 te404 :=
  qC 403 te403 te404 tv403 ts404
def te405 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1114847967916467916) 60) (dP (-1114847967916432148) 60)), (.Icc (dP 293840099743835416 60) (dP 293840099743871188 60)))
theorem ts405 : qA                   te404 te405 = true := by decide +kernel
theorem tv405 : qB 405 te405 :=
  qC 404 te404 te405 tv404 ts405
def te406 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1111158151880964124) 60) (dP (-1111158151880927916) 60)), (.Icc (dP 307498873645782676 60) (dP 307498873645818887 60)))
theorem ts406 : qA                   te405 te406 = true := by decide +kernel
theorem tv406 : qB 406 te406 :=
  qC 405 te405 te406 tv405 ts406
def te407 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1107300999514947962) 60) (dP (-1107300999514911309) 60)), (.Icc (dP 321111339348428625 60) (dP 321111339348465280 60)))
theorem ts407 : qA                   te406 te407 = true := by decide +kernel
theorem tv407 : qB 407 te407 :=
  qC 406 te406 te407 tv406 ts407
def te408 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1103277091691378031) 60) (dP (-1103277091691340927) 60)), (.Icc (dP 334675446864509028 60) (dP 334675446864546134 60)))
theorem ts408 : qA                   te407 te408 = true := by decide +kernel
theorem tv408 : qB 408 te408 :=
  qC 407 te407 te408 tv407 ts408
def te409 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1099087034395971464) 60) (dP (-1099087034395933905) 60)), (.Icc (dP 348189153489324673 60) (dP 348189153489362235 60)))
theorem ts409 : qA                   te408 te409 = true := by decide +kernel
theorem tv409 : qB 409 te409 :=
  qC 408 te408 te409 tv408 ts409
def te410 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1094731458635944708) 60) (dP (-1094731458635906688) 60)), (.Icc (dP 361650424108365182 60) (dP 361650424108403205 60)))
theorem ts410 : qA                   te409 te410 = true := by decide +kernel
theorem tv410 : qB 410 te410 :=
  qC 409 te409 te410 tv409 ts410
def te411 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1090211020344986157) 60) (dP (-1090211020344947670) 60)), (.Icc (dP 375057231503789772 60) (dP 375057231503828262 60)))
theorem ts411 : qA                   te410 te411 = true := by decide +kernel
theorem tv411 : qB 411 te411 :=
  qC 410 te410 te411 tv410 ts411
def te412 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1085526400284474950) 60) (dP (-1085526400284435990) 60)), (.Icc (dP 388407556659718805 60) (dP 388407556659757768 60)))
theorem ts412 : qA                   te411 te412 = true := by decide +kernel
theorem tv412 : qB 412 te412 :=
  qC 411 te411 te412 tv411 ts412
def te413 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1080678303940960813) 60) (dP (-1080678303940921375) 60)), (.Icc (dP 401699389066290154 60) (dP 401699389066329595 60)))
theorem ts413 : qA                   te412 te413 = true := by decide +kernel
theorem tv413 : qB 413 te413 :=
  qC 412 te412 te413 tv412 ts413
def te414 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1075667461419920380) 60) (dP (-1075667461419880458) 60)), (.Icc (dP 414930727022434590 60) (dP 414930727022474515 60)))
theorem ts414 : qA                   te413 te414 = true := by decide +kernel
theorem tv414 : qB 414 te414 :=
  qC 413 te413 te414 tv413 ts414
def te415 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1070494627335805991) 60) (dP (-1070494627335765579) 60)), (.Icc (dP 428099577937324604 60) (dP 428099577937365020 60)))
theorem ts415 : qA                   te414 te415 = true := by decide +kernel
theorem tv415 : qB 415 te415 :=
  qC 414 te414 te415 tv414 ts415
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te416 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1065160580698403537) 60) (dP (-1065160580698362628) 60)), (.Icc (dP 441203958630451255 60) (dP 441203958630492167 60)))
theorem ts416 : qA                   te415 te416 = true := by decide +kernel
theorem tv416 : qB 416 te416 :=
  qC 415 te415 te416 tv415 ts416
def te417 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1059666124795516443) 60) (dP (-1059666124795475031) 60)), (.Icc (dP 454241895630283858 60) (dP 454241895630325272 60)))
theorem ts417 : qA                   te416 te417 = true := by decide +kernel
theorem tv417 : qB 417 te417 :=
  qC 416 te416 te417 tv416 ts417
def te418 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1054012087071993488) 60) (dP (-1054012087071951567) 60)), (.Icc (dP 467211425471467539 60) (dP 467211425471509462 60)))
theorem ts418 : qA                   te417 te418 = true := by decide +kernel
theorem tv418 : qB 418 te418 :=
  qC 417 te417 te418 tv417 ts418
def te419 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1048199319005118649) 60) (dP (-1048199319005076213) 60)), (.Icc (dP 480110594990513896 60) (dP 480110594990556334 60)))
theorem ts419 : qA                   te418 te419 = true := by decide +kernel
theorem tv419 : qB 419 te419 :=
  qC 418 te418 te419 tv418 ts419
def te420 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1042228695976381756) 60) (dP (-1042228695976338799) 60)), (.Icc (dP 492937461619940235 60) (dP 492937461619983194 60)))
theorem ts420 : qA                   te419 te420 = true := by decide +kernel
theorem tv420 : qB 420 te420 :=
  qC 419 te419 te420 tv419 ts420
def te421 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1036101117139649260) 60) (dP (-1036101117139605775) 60)), (.Icc (dP 505690093680813087 60) (dP 505690093680856573 60)))
theorem ts421 : qA                   te420 te421 = true := by decide +kernel
theorem tv421 : qB 421 te421 :=
  qC 420 te420 te421 tv420 ts421
def te422 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1029817505285754966) 60) (dP (-1029817505285710947) 60)), (.Icc (dP 518366570673651953 60) (dP 518366570673695972 60)))
theorem ts422 : qA                   te421 te422 = true := by decide +kernel
theorem tv422 : qB 422 te422 :=
  qC 421 te421 te422 tv421 ts422
def te423 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1023378806703531129) 60) (dP (-1023378806703486570) 60)), (.Icc (dP 530964983567649458 60) (dP 530964983567694017 60)))
theorem ts423 : qA                   te422 te423 = true := by decide +kernel
theorem tv423 : qB 423 te423 :=
  qC 422 te422 te423 tv422 ts423
def te424 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1016785991037300838) 60) (dP (-1016785991037255733) 60)), (.Icc (dP 543483435088164370 60) (dP 543483435088209476 60)))
theorem ts424 : qA                   te423 te424 = true := by decide +kernel
theorem tv424 : qB 424 te424 :=
  qC 423 te423 te424 tv423 ts424
def te425 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1010040051140853147) 60) (dP (-1010040051140807488) 60)), (.Icc (dP 555920040002444183 60) (dP 555920040002489843 60)))
theorem ts425 : qA                   te424 te425 = true := by decide +kernel
theorem tv425 : qB 425 te425 :=
  qC 424 te424 te425 tv424 ts425
def te426 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-1003142002927922942) 60) (dP (-1003142002927876722) 60)), (.Icc (dP 568272925403534235 60) (dP 568272925403580455 60)))
theorem ts426 : qA                   te425 te426 = true := by decide +kernel
theorem tv426 : qB 426 te426 :=
  qC 425 te425 te426 tv425 ts426
def te427 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-996092885219198076) 60) (dP (-996092885219151288) 60)), (.Icc (dP 580540230992330605 60) (dP 580540230992377392 60)))
theorem ts427 : qA                   te426 te427 = true := by decide +kernel
theorem tv427 : qB 427 te427 :=
  qC 426 te426 te427 tv426 ts427
def te428 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-988893759585876789) 60) (dP (-988893759585829428) 60)), (.Icc (dP 592720109357734316 60) (dP 592720109357781677 60)))
theorem ts428 : qA                   te427 te428 = true := by decide +kernel
theorem tv428 : qB 428 te428 :=
  qC 427 te427 te428 tv427 ts428
def te429 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-981545710189798996) 60) (dP (-981545710189751053) 60)), (.Icc (dP 604810726254864652 60) (dP 604810726254912594 60)))
theorem ts429 : qA                   te428 te429 = true := by decide +kernel
theorem tv429 : qB 429 te429 :=
  qC 428 te428 te429 tv428 ts429
def te430 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-974049843620175495) 60) (dP (-974049843620126964) 60)), (.Icc (dP 616810260881289689 60) (dP 616810260881338219 60)))
theorem ts430 : qA                   te429 te430 = true := by decide +kernel
theorem tv430 : qB 430 te430 :=
  qC 429 te429 te430 tv429 ts430
def te431 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-966407288726939708) 60) (dP (-966407288726890582) 60)), (.Icc (dP 628716906151232445 60) (dP 628716906151281570 60)))
theorem ts431 : qA                   te430 te431 = true := by decide +kernel
theorem tv431 : qB 431 te431 :=
  qC 430 te430 te431 tv430 ts431
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te432 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-958619196450747030) 60) (dP (-958619196450697301) 60)), (.Icc (dP 640528868967711349 60) (dP 640528868967761077 60)))
theorem ts432 : qA                   te431 te432 = true := by decide +kernel
theorem tv432 : qB 432 te432 :=
  qC 431 te431 te432 tv431 ts432
def te433 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-950686739649647400) 60) (dP (-950686739649597061) 60)), (.Icc (dP 652244370492574054 60) (dP 652244370492624392 60)))
theorem ts433 : qA                   te432 te433 = true := by decide +kernel
theorem tv433 : qB 433 te433 :=
  qC 432 te432 te433 tv432 ts433
def te434 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-942611112922457196) 60) (dP (-942611112922406240) 60)), (.Icc (dP 663861646414383917 60) (dP 663861646414434871 60)))
theorem ts434 : qA                   te433 te434 = true := by decide +kernel
theorem tv434 : qB 434 te434 :=
  qC 433 te433 te434 tv433 ts434
def te435 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-934393532428857042) 60) (dP (-934393532428805462) 60)), (.Icc (dP 675378947214118812 60) (dP 675378947214170391 60)))
theorem ts435 : qA                   te434 te435 = true := by decide +kernel
theorem tv435 : qB 435 te435 :=
  qC 434 te434 te435 tv434 ts435
def te436 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-926035235706242639) 60) (dP (-926035235706190426) 60)), (.Icc (dP 686794538428642260 60) (dP 686794538428694471 60)))
theorem ts436 : qA                   te435 te436 = true := by decide +kernel
theorem tv436 : qB 436 te436 :=
  qC 435 te435 te436 tv435 ts436
def te437 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-917537481483356180) 60) (dP (-917537481483303327) 60)), (.Icc (dP 698106700911907199 60) (dP 698106700911960050 60)))
theorem ts437 : qA                   te436 te437 = true := by decide +kernel
theorem tv437 : qB 437 te437 :=
  qC 436 te436 te437 tv436 ts437
def te438 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-908901549490726436) 60) (dP (-908901549490672935) 60)), (.Icc (dP 709313731093853052 60) (dP 709313731093906552 60)))
theorem ts438 : qA                   te437 te438 = true := by decide +kernel
theorem tv438 : qB 438 te438 :=
  qC 437 te437 te438 tv437 ts438
def te439 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-900128740267946043) 60) (dP (-900128740267891886) 60)), (.Icc (dP 720413941236957116 60) (dP 720413941237011272 60)))
theorem ts439 : qA                   te438 te439 = true := by decide +kernel
theorem tv439 : qB 439 te439 :=
  qC 438 te438 te439 tv438 ts439
def te440 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-891220374967815023) 60) (dP (-891220374967760202) 60)), (.Icc (dP 731405659690401620 60) (dP 731405659690456441 60)))
theorem ts440 : qA                   te439 te440 = true := by decide +kernel
theorem tv440 : qB 440 te440 :=
  qC 439 te439 te440 tv439 ts440
def te441 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-882177795157380033) 60) (dP (-882177795157324540) 60)), (.Icc (dP 742287231141818195 60) (dP 742287231141873688 60)))
theorem ts441 : qA                   te440 te441 = true := by decide +kernel
theorem tv441 : qB 441 te441 :=
  qC 440 te440 te441 tv440 ts441
def te442 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-873002362615899302) 60) (dP (-873002362615843128) 60)), (.Icc (dP 753057016866571821 60) (dP 753057016866627995 60)))
theorem ts442 : qA                   te441 te442 = true := by decide +kernel
theorem tv442 : qB 442 te442 :=
  qC 441 te441 te442 tv441 ts442
def te443 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-863695459129763684) 60) (dP (-863695459129706821) 60)), (.Icc (dP 763713394974546737 60) (dP 763713394974603599 60)))
theorem ts443 : qA                   te442 te443 = true := by decide +kernel
theorem tv443 : qB 443 te443 :=
  qC 442 te442 te443 tv442 ts443
def te444 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-854258486284404709) 60) (dP (-854258486284347150) 60)), (.Icc (dP 774254760654397120 60) (dP 774254760654454678 60)))
theorem ts444 : qA                   te443 te444 = true := by decide +kernel
theorem tv444 : qB 444 te444 :=
  qC 443 te443 te444 tv443 ts444
def te445 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-844692865253220975) 60) (dP (-844692865253162710) 60)), (.Icc (dP 784679526415225774 60) (dP 784679526415284038 60)))
theorem ts445 : qA                   te444 te445 = true := by decide +kernel
theorem tv445 : qB 445 te445 :=
  qC 444 te444 te445 tv444 ts445
def te446 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-835000036583554658) 60) (dP (-835000036583495679) 60)), (.Icc (dP 794986122325654422 60) (dP 794986122325713399 60)))
theorem ts446 : qA                   te445 te446 = true := by decide +kernel
theorem tv446 : qB 446 te446 :=
  qC 445 te445 te446 tv445 ts446
def te447 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-825181459979750384) 60) (dP (-825181459979690683) 60)), (.Icc (dP 805172996250249591 60) (dP 805172996250309291 60)))
theorem ts447 : qA                   te446 te447 = true := by decide +kernel
theorem tv447 : qB 447 te447 :=
  qC 446 te446 te447 tv446 ts447
end EHP.TrigTable
end
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def affineLineDeficit (p : ℂ[X]) (w₀ u : ℂ) : ℝ :=
  limUnder atTop (fun R : ℝ => 2 * p.natDegree * R -
    (μH[1] (affineLineTruncation p w₀ u R)).toReal)
end EHP
end
section
namespace EHP
def zt (t : ℝ) : ℝ := Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2)
def zp (t : ℝ) : ℝ := Real.sqrt (2 * zt t + 3 - t ^ 2)
def zh (t : ℝ) : ℝ := Real.sqrt 3 * (1 - t ^ 2) / zp t
end EHP
end
section
open Polynomial
namespace EHP
def zq (ζ : ℂ) : ℂ[X] :=
  X ^ 4 - C ((4 / 3 : ℂ) * ζ) * X ^ 3 - C 2 * X ^ 2 + C (4 * ζ) * X
end EHP
end
section
open Inclusion
namespace EHP
def zj (T : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  let S := (DInterval.singleton 1).sub (T.pow 2)
  qX (((DInterval.singleton 1).add S).add (S.pow 2)) prec
def zF (T : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  qX
    ((((DInterval.singleton 2).mul (zj T prec)).add (DInterval.singleton 3)).sub (T.pow 2)) prec
def zE (T : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  ((qX (DInterval.singleton 3) prec).mul
    ((DInterval.singleton 1).sub (T.pow 2))).mul
      (qa (zF T prec) prec)
theorem quarticRInterval_correct (T : DInterval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    zt       t ∈ zj               T prec := by
  have h1 : (1 : ℝ) ∈ DInterval.singleton (1 : Dyadic) := by
    change (1 : ℝ) ∈ (DInterval.singleton (1 : Dyadic)).map Dyadic.toReal
    convert DInterval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
    change (1 : ℝ) = ((1 : ℚ) : ℝ)
    norm_num
  have hS := IntervalDyadicReal.sub_mem h1 (IntervalDyadicReal.pow_mem 2 ht)
  exact qL _ prec _
    (IntervalDyadicReal.add_mem (IntervalDyadicReal.add_mem h1 hS) (IntervalDyadicReal.pow_mem 2 hS))
theorem zK (T : DInterval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    zp       t ∈ zF               T prec := by
  have h2 : (2 : ℝ) ∈ DInterval.singleton (2 : Dyadic) := IntervalDyadicReal.natCast_mem 2
  have h3 : (3 : ℝ) ∈ DInterval.singleton (3 : Dyadic) := IntervalDyadicReal.natCast_mem 3
  exact qL _ prec _
    (IntervalDyadicReal.sub_mem
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.mul_mem h2 (quarticRInterval_correct T prec t ht)) h3)
      (IntervalDyadicReal.pow_mem 2 ht))
theorem quarticVInterval_correct (T : DInterval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    zh       t ∈ zE               T prec := by
  have h1 : (1 : ℝ) ∈ DInterval.singleton (1 : Dyadic) := by
    change (1 : ℝ) ∈ (DInterval.singleton (1 : Dyadic)).map Dyadic.toReal
    convert DInterval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
    change (1 : ℝ) = ((1 : ℚ) : ℝ)
    norm_num
  have h3 : (3 : ℝ) ∈ DInterval.singleton (3 : Dyadic) := IntervalDyadicReal.natCast_mem 3
  have H := IntervalDyadicReal.mul_mem
    (IntervalDyadicReal.mul_mem (qL _ prec _ h3)
      (IntervalDyadicReal.sub_mem h1 (IntervalDyadicReal.pow_mem 2 ht)))
    (qh _ prec _ (zK T prec t ht))
  simpa only [zh, div_eq_mul_inv, zE] using H
noncomputable def quarticChartValue (sheet : Fin 4) (t : ℝ) : ℂ :=
  match sheet.val with
  | 0 => (t : ℂ) + zp t
  | 1 => (t : ℂ) - zp t
  | 2 => -(t : ℂ) + Complex.I * (zh t : ℂ)
  | _ => -(t : ℂ) - Complex.I * (zh t : ℂ)
def qq (sheet : Fin 4) (T : DInterval Dyadic) (prec : ℕ) : ComplexDyadicInterval :=
  match sheet.val with
  | 0 => ComplexDyadicInterval.real (T.add (zF T prec))
  | 1 => ComplexDyadicInterval.real (T.sub (zF T prec))
  | 2 => ⟨T.neg, zE T prec⟩
  | _ => ⟨T.neg, (zE T prec).neg⟩
theorem quarticChartBox_correct (sheet : Fin 4) (T : DInterval Dyadic) (prec : ℕ)
    (t : ℝ) (ht : t ∈ T) : (qq              sheet T prec).Contains (quarticChartValue sheet t) := by
  have hu := zK T prec t ht
  have hv := quarticVInterval_correct T prec t ht
  fin_cases sheet
  · simpa only [qq, quarticChartValue, Complex.ofReal_add] using
      ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.add_mem ht hu)
  · simpa only [qq, quarticChartValue, Complex.ofReal_sub] using
      ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.sub_mem ht hu)
  · simpa only [qq, quarticChartValue, Complex.ofReal_neg] using
      ComplexDyadicInterval.parts_correct _ _ (-t) (zh t) (IntervalDyadicReal.neg_mem ht) hv
  · simpa only [qq, quarticChartValue, Complex.ofReal_neg, mul_neg, sub_eq_add_neg] using
      ComplexDyadicInterval.parts_correct _ _ (-t) (-zh t)
        (IntervalDyadicReal.neg_mem ht) (IntervalDyadicReal.neg_mem hv)
def quarticParameterCell (j : ℕ) : DInterval Dyadic :=
  .Icc (IntervalDyadicReal.rat ((j : ℚ) / 128) 60).lb
    (IntervalDyadicReal.rat (((j : ℚ) + 1) / 128) 60).ub
theorem quarticParameterCell_correct (j : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc ((j : ℝ) / 128) (((j : ℝ) + 1) / 128)) : t ∈ quarticParameterCell j := by
  have hl := IntervalDyadicReal.ratCast_mem ((j : ℚ) / 128) 60
  have hu := IntervalDyadicReal.ratCast_mem (((j : ℚ) + 1) / 128) 60
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat] at hl hu
  exact DInterval.mem_Icc_of_le hl ht.1 ht.2 hu
end EHP
end
section
open Polynomial
namespace EHP
def qS (ζ : ℂ) : ℂ[X] :=
  (zq ζ).comp (X + C (ζ / 3)) - C ((zq ζ).eval (-1))
theorem qo (ζ : ℂ) :
    qS ζ = X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 +
      C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
        C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) := by
  apply Polynomial.funext
  intro z
  simp only [qS, zq, eval_comp, eval_sub, eval_add, eval_mul,
    eval_pow, eval_C, eval_X]
  ring
theorem quarticCentered_normalization (ζ : ℂ) :
    (qS ζ).Monic ∧ (qS ζ).natDegree = 4 ∧
      zs         (qS              ζ) := by
  have hlow : (C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 +
      C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
        C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) : ℂ[X]).degree < 4 := by
    apply (degree_add_le _ _).trans_lt
    apply max_lt_iff.mpr
    constructor
    · apply (degree_add_le _ _).trans_lt
      apply max_lt_iff.mpr
      constructor
      · exact (degree_C_mul_X_pow_le _ _).trans_lt (by norm_num)
      · exact (degree_C_mul_X_le _).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)
  have he : qS ζ = X ^ 4 +
      (C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
        C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27)) := by
    rw [qo]
    ring
  have hm : (qS              ζ).Monic := by
    rw [he]
    exact (monic_X_pow 4).add_of_left (by simpa using hlow)
  have hd : (qS              ζ).natDegree = 4 := by
    rw [he, natDegree_add_eq_left_of_degree_lt (by simpa using hlow), natDegree_X_pow]
  refine ⟨hm, hd, ?_⟩
  unfold zs
  rw [hd, qo]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
  norm_num
theorem quarticCentered_coefficients (ζ : ℂ) :
    3 * (qS ζ).coeff 2 / (Nat.choose 4 2 : ℂ) = -1 - ζ ^ 2 / 3 ∧
      (qS              ζ).coeff 1 / (Nat.choose 4 3 : ℂ) = 2 * ζ / 3 - 2 * ζ ^ 3 / 27 := by
  rw [qo]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow, coeff_C]
  norm_num [Nat.choose]
  constructor <;> ring
end EHP
end
section
open Inclusion
namespace EHP
def zQ (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  ((ComplexDyadicInterval.real (IntervalDyadicReal.rat 1 prec)).add
    ((Z.mul Z).scale (IntervalDyadicReal.rat (1 / 3) prec))).neg
def zg (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  (Z.scale (IntervalDyadicReal.rat (2 / 3) prec)).sub
    (((Z.mul Z).mul Z).scale (IntervalDyadicReal.rat (2 / 27) prec))
def qn (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  Z.conjugate.scale (qa (Z.norm prec) prec)
theorem zc (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (zQ          Z prec).Contains (-1 - ζ ^ 2 / 3) := by
  have H := ComplexDyadicInterval.neg_correct _ _
    (ComplexDyadicInterval.add_correct _ _ _ _
      (ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.ratCast_mem 1 prec))
      (ComplexDyadicInterval.scale_correct _ _ _ _
        (ComplexDyadicInterval.mul_correct Z Z ζ ζ hζ hζ)
        (IntervalDyadicReal.ratCast_mem (1 / 3) prec)))
  convert H using 1 <;> first | rfl | (norm_num; ring)
theorem zb (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (zg          Z prec).Contains (2 * ζ / 3 - 2 * ζ ^ 3 / 27) := by
  have H := ComplexDyadicInterval.sub_correct _ _ _ _
    (ComplexDyadicInterval.scale_correct _ _ _ _ hζ
      (IntervalDyadicReal.ratCast_mem (2 / 3) prec))
    (ComplexDyadicInterval.scale_correct _ _ _ _
      (ComplexDyadicInterval.mul_correct _ _ _ _
        (ComplexDyadicInterval.mul_correct Z Z ζ ζ hζ hζ) hζ)
      (IntervalDyadicReal.ratCast_mem (2 / 27) prec))
  convert H using 1 <;> first | rfl | (norm_num; ring)
theorem quarticUnitBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (qn             Z prec).Contains ((‖ζ‖⁻¹ : ℝ) * star ζ) := by
  exact ComplexDyadicInterval.scale_correct _ _ _ _
    (ComplexDyadicInterval.conjugate_correct Z ζ hζ)
    (qh _ prec _ (ComplexDyadicInterval.norm_correct Z ζ hζ prec))
theorem zV (ζ : ℂ) (hζ : ζ ≠ 0) :
    ‖ζ / (‖ζ‖ : ℂ)‖ = 1 ∧
      (ζ / (‖ζ‖ : ℂ))⁻¹ = (‖ζ‖⁻¹ : ℝ) * star ζ := by
  have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  constructor
  · simp [norm_div, Complex.norm_real, abs_of_nonneg (norm_nonneg ζ), hn]
  · have H : ζ / (‖ζ‖ : ℂ) * ((‖ζ‖⁻¹ : ℝ) * star ζ) = 1 := by
      rw [Complex.ofReal_inv, div_eq_mul_inv]
      calc
        ζ * (‖ζ‖ : ℂ)⁻¹ * ((‖ζ‖ : ℂ)⁻¹ * star ζ) =
            (ζ * star ζ) / (‖ζ‖ : ℂ) ^ 2 := by ring
        _ = 1 := by
          rw [Complex.star_def, Complex.mul_conj']
          exact div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hn))
    exact inv_eq_of_mul_eq_one_right H
theorem quartic_coefficient_boxes_correct (Z : ComplexDyadicInterval) (prec : ℕ)
    (ζ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    let A := -1 - ζ ^ 2 / 3
    let B := 2 * ζ / 3 - 2 * ζ ^ 3 / 27
    let u := ζ / (‖ζ‖ : ℂ)
    (qn Z prec).Contains u⁻¹ ∧
    ((qn Z prec).mul (zQ Z prec)).Contains (u⁻¹ * A) ∧
    ((qn Z prec).mul (zg Z prec)).Contains (u⁻¹ * B) ∧
    (zQ          Z prec).conjugate.Contains (star A) := by
  dsimp only
  have hA := zc Z prec ζ hζ
  have hB := zb Z prec ζ hζ
  have hE := quarticUnitBox_correct Z prec ζ hζ
  rw [← (zV ζ hζ0).2] at hE
  exact ⟨hE, ComplexDyadicInterval.mul_correct _ _ _ _ hE hA,
    ComplexDyadicInterval.mul_correct _ _ _ _ hE hB,
    ComplexDyadicInterval.conjugate_correct _ _ hA⟩
end EHP
end
section
open Inclusion
namespace EHP
def zZ (er ei ji zr zi c h : DInterval Dyadic) : DInterval Dyadic :=
  let nat (k : ℕ) := DInterval.singleton (k : Dyadic)
  ((nat 27).mul (((h.mul zi).add (ei.mul c)).pow 2)).add
    (((nat 4).mul ei).mul (ji.pow 3)) |>.add
      ((h.pow 2).mul
        (((((nat 108).mul h).mul er).mul c).sub ((nat 36).mul (ji.pow 2)) |>.add
          (((nat 108).mul (h.pow 2)).mul (zr.sub (h.pow 2)))))
theorem scaledCubicInterval_correct (E J : ℂ) (c h : ℝ)
    (er ei ji zr zi ci hi : DInterval Dyadic)
    (her : E.re ∈ er) (hei : E.im ∈ ei) (hji : J.im ∈ ji)
    (hzr : (E * star J).re ∈ zr) (hzi : (E * star J).im ∈ zi)
    (hc : c ∈ ci) (hh : h ∈ hi) :
    27 * qV             E J c h ∈ zZ                  er ei ji zr zi ci hi := by
  have hnat (k : ℕ) := IntervalDyadicReal.natCast_mem k
  have hmain := IntervalDyadicReal.add_mem
    (IntervalDyadicReal.add_mem
      (IntervalDyadicReal.mul_mem (hnat 27)
        (IntervalDyadicReal.pow_mem 2 (IntervalDyadicReal.add_mem
          (IntervalDyadicReal.mul_mem hh hzi) (IntervalDyadicReal.mul_mem hei hc))))
      (IntervalDyadicReal.mul_mem (IntervalDyadicReal.mul_mem (hnat 4) hei)
        (IntervalDyadicReal.pow_mem 3 hji)))
    (IntervalDyadicReal.mul_mem (IntervalDyadicReal.pow_mem 2 hh)
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.sub_mem
          (IntervalDyadicReal.mul_mem
            (IntervalDyadicReal.mul_mem (IntervalDyadicReal.mul_mem (hnat 108) hh) her) hc)
          (IntervalDyadicReal.mul_mem (hnat 36) (IntervalDyadicReal.pow_mem 2 hji)))
        (IntervalDyadicReal.mul_mem
          (IntervalDyadicReal.mul_mem (hnat 108) (IntervalDyadicReal.pow_mem 2 hh))
          (IntervalDyadicReal.sub_mem hzr (IntervalDyadicReal.pow_mem 2 hh)))))
  convert hmain using 1 <;> first | rfl | (norm_num [qV]; ring)
def zk (er ei ji zr zi c h bound : DInterval Dyadic) : Bool :=
  (bound.lt (zZ er ei ji zr zi c h)).isTrue
theorem cubicVertexCheck_sound (E J : ℂ) (c h m : ℝ)
    (er ei ji zr zi ci hi bound : DInterval Dyadic)
    (her : E.re ∈ er) (hei : E.im ∈ ei) (hji : J.im ∈ ji)
    (hzr : (E * star J).re ∈ zr) (hzi : (E * star J).im ∈ zi)
    (hc : c ∈ ci) (hh : h ∈ hi) (hm : 27 * m ∈ bound)
    (hcheck : zk er ei ji zr zi ci hi bound = true) :
    m < qV             E J c h := by
  have hD := scaledCubicInterval_correct E J c h er ei ji zr zi ci hi her hei hji hzr hzi hc hh
  have hlt : 27 * m < 27 * qV E J c h :=
    qr (IntervalDyadicReal.lt_mem hm hD)
      (IntervalBool.eq_true_of_isTrue_eq_true hcheck)
  linarith
end EHP
end
section
open Polynomial MeasureTheory
open scoped Topology ENNReal NNReal
namespace EHP
def cubicLineTest (p : ℂ[X]) (u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  let A := 3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)
  let B := p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)
  qV (u⁻¹ * v ^ p.natDegree) (u⁻¹ * A * v ^ (p.natDegree - 2))
    (u⁻¹ * B * v ^ (p.natDegree - 3)).im h
end EHP
end
section
open MeasureTheory Polynomial
open scoped ENNReal NNReal
namespace EHP
def qF                      (a b c d θ h : ℝ) : ℝ≥0∞ := by
  classical
  exact if θ ∈ Set.Ioo a b then if h ∈ Set.Ioo c d then 1 else 0 else 0
theorem sliceRectangleIndicator_measurable (a b c d θ : ℝ) :
    Measurable (qF                      a b c d θ) := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : qF                      a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [qF, ht, Set.indicator]
    rw [heq]
    exact measurable_const.indicator measurableSet_Ioo
  · have heq : qF                      a b c d θ = fun _ => 0 := by
      funext h
      simp [qF, ht]
    rw [heq]
    exact measurable_const
theorem qj (a b c d θ : ℝ) :
    (∫⁻ h : ℝ, qF a b c d θ h) =
      (Set.Ioo a b).indicator (fun _ => ENNReal.ofReal (d - c)) θ := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : qF                      a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [qF, ht, Set.indicator]
    rw [heq, lintegral_indicator_const measurableSet_Ioo]
    simp [ht, Real.volume_Ioo]
  · simp [qF, ht]
theorem lintegral_sliceRectangleIndicator (a b c d : ℝ) (ha : 0 ≤ a) (hb : b ≤ Real.pi) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, qF a b c d θ h) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  simp_rw [qj]
  rw [lintegral_indicator_const measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo]
  have hs : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun _ hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [Set.inter_eq_left.mpr hs, Real.volume_Ioo, mul_comm]
theorem rectangle_area_le_region {ι : Type*} (I : Finset ι) (a b c d : ι → ℝ)
    (F : ℝ → ℝ → Prop) [∀ θ h, Decidable (F θ h)]
    (hangle : ∀ i ∈ I, 0 ≤ a i ∧ b i ≤ Real.pi)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint ((Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)))
        ((Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j))))
    (hF : ∀ i ∈ I, ∀ θ ∈ Set.Ioo (a i) (b i), ∀ h ∈ Set.Ioo (c i) (d i), F θ h) :
    (∑ i ∈ I, ENNReal.ofReal (b i - a i) * ENNReal.ofReal (d i - c i)) ≤
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, if F θ h then (1 : ℝ≥0∞) else 0 := by
  classical
  have hsum (θ h : ℝ) : (∑ i ∈ I, qF (a i) (b i) (c i) (d i) θ h) ≤
      if F θ h then (1 : ℝ≥0∞) else 0 := by
    by_cases hex : ∃ i ∈ I, θ ∈ Set.Ioo (a i) (b i) ∧ h ∈ Set.Ioo (c i) (d i)
    · obtain ⟨i, hi, hθ, hh⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp [qF, hθ, hh, hF i hi θ hθ h hh]
      · intro j hj hji
        have hnot : ¬ (θ ∈ Set.Ioo (a j) (b j) ∧ h ∈ Set.Ioo (c j) (d j)) := by
          intro hm
          have hmj : (θ, h) ∈ (Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j)) := hm
          have hmi : (θ, h) ∈ (Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)) := ⟨hθ, hh⟩
          exact Set.disjoint_left.mp (hdis j hj i hi hji) hmj hmi
        by_cases htj : θ ∈ Set.Ioo (a j) (b j)
        · have hhj : h ∉ Set.Ioo (c j) (d j) := fun hhj => hnot ⟨htj, hhj⟩
          simp only [qF, if_pos htj, if_neg hhj]
        · simp [qF, htj]
      · exact fun hni => (hni hi).elim
    · have hz (i : ι) (hi : i ∈ I) : qF                      (a i) (b i) (c i) (d i) θ h = 0 := by
        by_cases hθ : θ ∈ Set.Ioo (a i) (b i)
        · have hh : h ∉ Set.Ioo (c i) (d i) := fun hh => hex ⟨i, hi, hθ, hh⟩
          simp [qF, hθ, hh]
        · simp [qF, hθ]
      rw [Finset.sum_eq_zero hz]
      exact zero_le
  have hi (θ : ℝ) :
      (∫⁻ h : ℝ, ∑ i ∈ I, qF (a i) (b i) (c i) (d i) θ h) =
      ∑ i ∈ I, ∫⁻ h : ℝ, qF (a i) (b i) (c i) (d i) θ h :=
    lintegral_finsetSum I (fun i _ => sliceRectangleIndicator_measurable _ _ _ _ θ)
  have ho (i : ι) : Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      qF                      (a i) (b i) (c i) (d i) θ h) := by
    simp_rw [qj]
    exact measurable_const.indicator measurableSet_Ioo
  calc
    _ = ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        ∑ i ∈ I, qF                      (a i) (b i) (c i) (d i) θ h := by
      simp_rw [hi]
      rw [lintegral_finsetSum I (fun i _ => ho i)]
      apply Finset.sum_congr rfl
      intro i hii
      exact (lintegral_sliceRectangleIndicator _ _ _ _ (hangle i hii).1 (hangle i hii).2).symm
    _ ≤ _ := lintegral_mono (fun θ => lintegral_mono (hsum θ))
end EHP
end
section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def qG (n : ℕ) (A B u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  qV (u⁻¹ * v ^ n) (u⁻¹ * A * v ^ (n - 2))
    (u⁻¹ * B * v ^ (n - 3)).im h
theorem qp (k : ℕ) (z u : ℂ) (hu : ‖u‖ = 1) (θ a : ℝ) :
    u⁻¹ * z * Complex.exp ((((θ + a : ℝ) : ℂ)) * Complex.I) ^ k =
      (‖z‖ : ℂ) * Complex.exp
        ((((k : ℝ) * θ + (k : ℝ) * a + z.arg - u.arg : ℝ) : ℂ) * Complex.I) := by
  have hu' : u = Complex.exp ((u.arg : ℂ) * Complex.I) := by
    simpa only [hu, Complex.ofReal_one, one_mul] using (Complex.norm_mul_exp_arg_mul_I u).symm
  conv_lhs => rw [hu', ← Complex.norm_mul_exp_arg_mul_I z]
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
  rw [show Complex.exp (-((u.arg : ℂ) * Complex.I)) *
      ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) =
      (‖z‖ : ℂ) * (Complex.exp (-((u.arg : ℂ) * Complex.I)) *
        Complex.exp ((z.arg : ℂ) * Complex.I)) from by ring]
  rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring
theorem cubicCoordinate_phase (n : ℕ) (hn : 3 ≤ n) (A B u : ℂ)
    (hu : ‖u‖ = 1) (θ h : ℝ) :
    qG n A B u (θ + A.arg / 2) h =
      qH n ((n : ℝ) * (A.arg / 2) - u.arg)
        (B.arg - 3 * (A.arg / 2)) ‖A‖ ‖B‖ θ h := by
  let a := A.arg / 2
  let α := (n : ℝ) * a - u.arg
  let β := B.arg - 3 * a
  have hnat₂ : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hnat₃ : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub hn]; norm_num
  have hE := qp n 1 u hu θ a
  have hJ := qp (n - 2) A u hu θ a
  have hB := qp (n - 3) B u hu θ a
  simp only [mul_one, norm_one, Complex.ofReal_one, one_mul, Complex.arg_one, add_zero] at hE
  rw [hnat₂] at hJ
  rw [hnat₃] at hB
  have he : (n : ℝ) * θ + n * a - u.arg = n * θ + α := by dsimp [α]; ring
  have hj : ((n : ℝ) - 2) * θ + (n - 2) * a + A.arg - u.arg = (n - 2) * θ + α := by
    dsimp [a, α]; ring
  have hb : ((n : ℝ) - 3) * θ + (n - 3) * a + B.arg - u.arg = (n - 3) * θ + α + β := by
    dsimp [α, β]; ring
  rw [he] at hE
  rw [hj] at hJ
  rw [hb] at hB
  change qV _ _ _ h = qH n α β ‖A‖ ‖B‖ θ h
  rw [hE, hJ, hB]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  exact cubicSliceTest_phase_expansion n α β ‖A‖ ‖B‖ θ h
end EHP
end
section
namespace EHP
theorem cubicCoordinate_product (n : ℕ) (hn : 2 ≤ n) (A u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (u⁻¹ * v ^ n) * star (u⁻¹ * A * v ^ (n - 2)) = star A * v ^ 2 := by
  have hu' : u⁻¹ * star (u⁻¹) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_inv, hu]
    norm_num
  have hv' : v ^ (n - 2) * star (v ^ (n - 2)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_pow, hv]
    norm_num
  have hp : v ^ n = v ^ (n - 2) * v ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  calc
    _ = (u⁻¹ * star (u⁻¹)) * (v ^ (n - 2) * star (v ^ (n - 2))) *
        star A * v ^ 2 := by simp only [hp, star_mul]; ring
    _ = _ := by rw [hu', hv', one_mul, one_mul]
end EHP
end
section
open MeasureTheory
open scoped ENNReal
namespace EHP
def qK (k : ℕ) : ℝ := (k : ℝ) * Real.pi / 256
def qJ (j : ℕ) : ℝ := -3 + 3 * (j : ℝ) / 128
end EHP
end
section
namespace EHP
def qE (f : ℝ → ℝ) (A B C : ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ,
    (∀ x, HasDerivAt f (f₁ x) x) ∧ (∀ x, HasDerivAt f₁ (f₂ x) x) ∧
    ∀ x, |f x| ≤ A ∧ |f₁ x| ≤ B ∧ |f₂ x| ≤ C
theorem qE.nonneg {f : ℝ → ℝ} {A B C : ℝ}
    (hf : qE              f A B C) : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C := by
  obtain ⟨f₁, f₂, _, _, hb⟩ := hf
  exact ⟨(abs_nonneg _).trans (hb 0).1,
    (abs_nonneg _).trans (hb 0).2.1, (abs_nonneg _).trans (hb 0).2.2⟩
theorem qE.mono {f : ℝ → ℝ} {A B C A' B' C' : ℝ}
    (hf : qE f A B C) (hA : A ≤ A') (hB : B ≤ B') (hC : C ≤ C') :
    qE              f A' B' C' := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact ⟨f₁, f₂, h₁, h₂, fun x => ⟨(hb x).1.trans hA, (hb x).2.1.trans hB,
    (hb x).2.2.trans hC⟩⟩
theorem qE.add {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : qE f A B C) (hg : qE g D E F) :
    qE              (fun x => f x + g x) (A + D) (B + E) (C + F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x + g₁ x, fun x => f₂ x + g₂ x,
    fun x => (hf₁ x).fun_add (hg₁ x), fun x => (hf₂ x).fun_add (hg₂ x), ?_⟩
  intro x
  exact ⟨(abs_add_le _ _).trans (add_le_add (hfb x).1 (hgb x).1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.1 (hgb x).2.1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.2 (hgb x).2.2)⟩
theorem qE.const_mul {f : ℝ → ℝ} {A B C : ℝ}
    (hf : qE f A B C) (c : ℝ) :
    qE              (fun x => c * f x) (|c| * A) (|c| * B) (|c| * C) := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  refine ⟨fun x => c * f₁ x, fun x => c * f₂ x,
    fun x => (h₁ x).const_mul c, fun x => (h₂ x).const_mul c, ?_⟩
  intro x
  simp only [abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hb x).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.2 (abs_nonneg _)⟩
theorem qE.mul {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : qE f A B C) (hg : qE g D E F) :
    qE (fun x => f x * g x) (A * D) (B * D + A * E)
      (C * D + 2 * B * E + A * F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x * g x + f x * g₁ x,
    fun x => (f₂ x * g x + f₁ x * g₁ x) + (f₁ x * g₁ x + f x * g₂ x),
    fun x => (hf₁ x).fun_mul (hg₁ x),
    fun x => ((hf₂ x).fun_mul (hg₁ x)).fun_add ((hf₁ x).fun_mul (hg₂ x)), ?_⟩
  intro x
  have hm {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine ⟨hm (hfb x).1 (hgb x).1, ?_, ?_⟩
  · exact (abs_add_le _ _).trans
      (add_le_add (hm (hfb x).2.1 (hgb x).1) (hm (hfb x).1 (hgb x).2.1))
  · calc
      _ ≤ (|f₂ x * g x| + |f₁ x * g₁ x|) + (|f₁ x * g₁ x| + |f x * g₂ x|) :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ (C * D + B * E) + (B * E + A * F) :=
        add_le_add (add_le_add (hm (hfb x).2.2 (hgb x).1) (hm (hfb x).2.1 (hgb x).2.1))
          (add_le_add (hm (hfb x).2.1 (hgb x).2.1) (hm (hfb x).1 (hgb x).2.2))
      _ = _ := by ring
theorem hasSecondBounds_const (c : ℝ) : qE              (fun _ : ℝ => c) |c| 0 0 := by
  exact ⟨fun _ => 0, fun _ => 0, fun _ => hasDerivAt_const _ _,
    fun _ => hasDerivAt_const _ _, fun _ => by simp⟩
theorem qe (k b : ℝ) :
    qE              (fun x : ℝ => Real.sin (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.cos (k * x + b), fun x => -k ^ 2 * Real.sin (k * x + b), ?_, ?_, ?_⟩
  · intro x
    refine ((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def]; ring) | ring
  · intro x
    refine (((Real.hasDerivAt_cos (k * x + b)).comp x (ha x)).const_mul k).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def, neg_mul]; ring) | ring
  · intro x
    refine ⟨Real.abs_sin_le_one _, ?_, ?_⟩
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (sq_nonneg k)
theorem zD (k b : ℝ) :
    qE              (fun x : ℝ => Real.cos (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => -k * Real.sin (k * x + b), fun x => -k ^ 2 * Real.cos (k * x + b), ?_, ?_, ?_⟩
  · intro x
    refine ((Real.hasDerivAt_cos (k * x + b)).comp x (ha x)).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def, neg_mul]; ring) | ring
  · intro x
    refine (((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).const_mul (-k)).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def, neg_mul]; ring) | ring
  · intro x
    refine ⟨Real.abs_cos_le_one _, ?_, ?_⟩
    · rw [abs_mul, abs_neg]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (sq_nonneg k)
theorem qE.mul_frequency {f g : ℝ → ℝ} {k l : ℝ}
    (hf : qE f 1 k (k ^ 2)) (hg : qE g 1 l (l ^ 2)) :
    qE              (fun x => f x * g x) 1 (k + l) ((k + l) ^ 2) := by
  convert hf.mul hg using 1 <;> ring
theorem qv (k b : ℝ) :
    qE              (fun x : ℝ => Real.sin (k * x + b) ^ 2) 1 |k| (2 * k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.sin (2 * (k * x + b)),
    fun x => 2 * k ^ 2 * Real.cos (2 * (k * x + b)), ?_, ?_, ?_⟩
  · intro x
    refine (((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).fun_pow 2).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def, Real.sin_two_mul]; ring) | ring
  · intro x
    refine (((Real.hasDerivAt_sin (2 * (k * x + b))).comp x ((ha x).const_mul 2)).const_mul k).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def]; ring) | ring
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.sin_sq_add_cos_sq (k * x + b), sq_nonneg (Real.cos (k * x + b))]
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * (k * x + b))) (abs_nonneg k)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k ^ 2)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * (k * x + b)))
        (show 0 ≤ 2 * k ^ 2 by positivity)
theorem qE.interpolation {f : ℝ → ℝ} {A B C : ℝ}
    (hf : qE f A B C) (a b t : ℝ) (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * f a + t * f b - C * (b - a) ^ 2 / 8 ≤ f ((1 - t) * a + t * b) := by
  have hC := hf.nonneg.2.2
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact zG f f₁ f₂ a b C t hab hC ht
    (continuous_iff_continuousAt.mpr (fun x => (h₁ x).continuousAt)).continuousOn
    (fun x _ => h₁ x) (fun x _ => h₂ x)
    (fun x _ => (le_abs_self _).trans (hb x).2.2)
end EHP
end
section
namespace EHP
def qI (n f g r : ℝ) : ℝ :=
  (4 * n - 6) ^ 2 * (g ^ 2 + 4 * f ^ 3 / 27) +
  2 * (2 * n - 1) ^ 2 * f * g * r +
  (8 + 8 / 3 * (n - 2) ^ 2) * f ^ 2 * r ^ 2 +
  (4 * n - 6) ^ 2 * g * r ^ 3 + 16 * f * r ^ 4
theorem zL (n f g r : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r) :
    0 ≤ qI                n f g r := by unfold qI; positivity
theorem cubicAngularError_mono (n f g r F G R : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r) (hF : f ≤ F) (hG : g ≤ G) (hR : r ≤ R) :
    qI                n f g r ≤ qI                n F G R := by
  have hF0 : 0 ≤ F := hf.trans hF
  have hG0 : 0 ≤ G := hg.trans hG
  have hR0 : 0 ≤ R := hr.trans hR
  unfold qI
  gcongr
theorem cubicPhase_angular_bounds (n α β f g h : ℝ) (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ∃ A B : ℝ, qE (fun θ : ℝ => qH n α β f g θ h)
      A B (qI                n f g |h|) := by
  have s₀ : qE              (fun θ : ℝ => Real.sin (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n by linarith)] using qe n α
  have s₁ : qE              (fun θ : ℝ => Real.sin ((n - 2) * θ + α)) 1 (n - 2) ((n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n - 2 by linarith)] using qe (n - 2) α
  have s₂ : qE              (fun θ : ℝ => Real.sin ((n - 3) * θ + (α + β))) 1 (n - 3) ((n - 3) ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n - 3 by linarith)] using qe (n - 3) (α + β)
  have s : qE              (fun θ : ℝ => Real.sin (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using qe 2 0
  have c₀ : qE              (fun θ : ℝ => Real.cos (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n by linarith)] using zD n α
  have c : qE              (fun θ : ℝ => Real.cos (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using zD 2 0
  have sqs : qE              (fun θ : ℝ => Real.sin (2 * θ) ^ 2) 1 2 (2 * 2 ^ 2) := by
    simpa using qv 2 0
  have sqs₁ : qE (fun θ : ℝ => Real.sin ((n - 2) * θ + α) ^ 2)
      1 (n - 2) (2 * (n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n - 2 by linarith)] using
      qv (n - 2) α
  have t₀ := ((s₀.mul_frequency s₀).mul_frequency (s₂.mul_frequency s₂)).const_mul (g ^ 2)
  have t₁ := (s₀.mul_frequency (s₁.mul_frequency (s₁.mul_frequency s₁))).const_mul (4 / 27 * f ^ 3)
  have t₂ := ((s.mul_frequency s₀).mul_frequency s₂).const_mul (2 * h * f * g)
  have t₃ := sqs.const_mul (h ^ 2 * f ^ 2)
  have t₄ := sqs₁.const_mul (-4 / 3 * h ^ 2 * f ^ 2)
  have t₅ := (c₀.mul_frequency s₂).const_mul (4 * h ^ 3 * g)
  have t₆ := c.const_mul (4 * h ^ 4 * f)
  have t₇ := hasSecondBounds_const (-4 * h ^ 6)
  have H := ((((((t₀.add t₁).add t₂).add t₃).add t₄).add t₅).add t₆).add t₇
  have HC : (|g ^ 2| * (n + n + (n - 3 + (n - 3))) ^ 2 +
      |4 / 27 * f ^ 3| * (n + (n - 2 + (n - 2 + (n - 2)))) ^ 2 +
      |2 * h * f * g| * (2 + n + (n - 3)) ^ 2 + |h ^ 2 * f ^ 2| * (2 * 2 ^ 2) +
      |-4 / 3 * h ^ 2 * f ^ 2| * (2 * (n - 2) ^ 2) +
      |4 * h ^ 3 * g| * (n + (n - 3)) ^ 2 + |4 * h ^ 4 * f| * 2 ^ 2 + 0) =
      qI                n f g |h| := by
    simp only [qI, abs_mul, abs_div, abs_pow, abs_of_nonneg hf,
      abs_of_nonneg hg, abs_neg]
    norm_num
    ring
  rw [HC] at H
  have HF : (fun x : ℝ =>
      g ^ 2 * (Real.sin (n * x + α) * Real.sin (n * x + α) *
        (Real.sin ((n - 3) * x + (α + β)) * Real.sin ((n - 3) * x + (α + β)))) +
      4 / 27 * f ^ 3 * (Real.sin (n * x + α) * (Real.sin ((n - 2) * x + α) *
        (Real.sin ((n - 2) * x + α) * Real.sin ((n - 2) * x + α)))) +
      2 * h * f * g * (Real.sin (2 * x) * Real.sin (n * x + α) * Real.sin ((n - 3) * x + (α + β))) +
      h ^ 2 * f ^ 2 * Real.sin (2 * x) ^ 2 + -4 / 3 * h ^ 2 * f ^ 2 * Real.sin ((n - 2) * x + α) ^ 2 +
      4 * h ^ 3 * g * (Real.cos (n * x + α) * Real.sin ((n - 3) * x + (α + β))) +
      4 * h ^ 4 * f * Real.cos (2 * x) + -4 * h ^ 6) =
      (fun θ : ℝ => qH             n α β f g θ h) := by
    funext θ
    dsimp [qH]
    simp only [add_assoc]
    ring
  rw [HF] at H
  exact ⟨_, _, H⟩
theorem cubicPhase_angular_interpolation (n α β f g F G h r a b t : ℝ)
    (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G)
    (hr : |h| ≤ r) (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * qH n α β f g a h + t * qH n α β f g b h -
      qI n F G r * (b - a) ^ 2 / 8 ≤
    qH             n α β f g ((1 - t) * a + t * b) h := by
  obtain ⟨A, B, H⟩ := cubicPhase_angular_bounds n α β f g h hn hf hg
  exact (H.mono le_rfl le_rfl
    (cubicAngularError_mono n f g |h| F G r hf hg (abs_nonneg h) hF hG hr)).interpolation a b t hab ht
end EHP
end
section
namespace EHP
theorem sexticDeficit_interpolation (a₀ a₁ a₂ a₃ a₄ f g r v a b t : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : 0 ≤ v)
    (h₂ : a₂ ≤ f ^ 2) (h₃ : |a₃| ≤ 4 * g) (h₄ : a₄ ≤ 4 * f)
    (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcell : ∀ h ∈ Set.Icc a b, v ≤ |h| ∧ |h| ≤ r) :
    (1 - t) * qk a₀ a₁ a₂ a₃ a₄ a + t * qk a₀ a₁ a₂ a₃ a₄ b -
      max 0 (48 * f * r ^ 2 + 24 * g * r + 2 * f ^ 2 - 120 * v ^ 4) * (b - a) ^ 2 / 8 ≤
    qk            a₀ a₁ a₂ a₃ a₄ ((1 - t) * a + t * b) := by
  apply zG _ (qY a₁ a₂ a₃ a₄)
    (qf a₂ a₃ a₄) a b _ t hab (le_max_left _ _) ht
  · exact (show Continuous (qk a₀ a₁ a₂ a₃ a₄) from
      continuous_iff_continuousAt.mpr (fun h => (zJ a₀ a₁ a₂ a₃ a₄ h).continuousAt)).continuousOn
  · exact fun h _ => zJ a₀ a₁ a₂ a₃ a₄ h
  · exact fun h _ => sexticDeficitFirst_hasDerivAt a₁ a₂ a₃ a₄ h
  · intro h hh
    exact sexticDeficitSecond_upper_bound a₂ a₃ a₄ f g r v h hf hg hv h₂ h₃ h₄
      (hcell h ⟨hh.1.le, hh.2.le⟩).1 (hcell h ⟨hh.1.le, hh.2.le⟩).2
theorem cubicPhase_height_interpolation (n α β f g F G θ r v a b t : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcell : ∀ h ∈ Set.Icc a b, v ≤ |h| ∧ |h| ≤ r) :
    (1 - t) * qH n α β f g θ a + t * qH n α β f g θ b -
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (b - a) ^ 2 / 8 ≤
    qH             n α β f g θ ((1 - t) * a + t * b) := by
  have hc := cubicPhase_height_coeff_bounds n α β f g θ hf hg
  rw [cubicPhaseTest_as_sextic]
  apply sexticDeficit_interpolation _ _ _ _ _ F G r v a b t (hf.trans hF) (hg.trans hG) hv
  · exact hc.1.trans (by nlinarith)
  · exact hc.2.1.trans (by linarith)
  · exact hc.2.2.trans (by linarith)
  · exact hab
  · exact ht
  · exact hcell
end EHP
end
section
namespace EHP
theorem qQ (f : ℝ → ℝ) (a b E m : ℝ)
    (hab : a ≤ b) (hE : 0 ≤ E)
    (hinterp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * f a + t * f b - E ≤ f ((1 - t) * a + t * b))
    (ha : m ≤ f a) (hb : m ≤ f b) :
    ∀ x ∈ Set.Icc a b, m - E ≤ f x := by
  intro x hx
  rcases hab.eq_or_lt with heq | hlt
  · have hxa : x = a := by linarith [hx.1, hx.2]
    rw [hxa]
    linarith
  · let t := (x - a) / (b - a)
    have hw : 0 < b - a := sub_pos.mpr hlt
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hw.le,
        (div_le_one hw).mpr (by linarith [hx.2])⟩
    have heq : (1 - t) * a + t * b = x := by
      dsimp [t]
      field_simp
      ring
    have hh := hinterp t ht
    rw [heq] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]
end EHP
end
section
namespace EHP
theorem rectangle_lower_bound (F : ℝ → ℝ → ℝ) (a b c d Eθ Eh m : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hEθ : 0 ≤ Eθ) (hEh : 0 ≤ Eh)
    (hθ : ∀ h ∈ Set.Icc c d, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * F a h + t * F b h - Eθ ≤ F ((1 - t) * a + t * b) h)
    (hh : ∀ θ ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * F θ c + t * F θ d - Eh ≤ F θ ((1 - t) * c + t * d))
    (hac : m ≤ F a c) (had : m ≤ F a d) (hbc : m ≤ F b c) (hbd : m ≤ F b d) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, m - Eh - Eθ ≤ F θ h := by
  intro θ hθmem h hhmem
  have hleft : m - Eh ≤ F a h := qQ
    (F a) c d Eh m hcd hEh (hh a ⟨le_rfl, hab⟩) hac had h hhmem
  have hright : m - Eh ≤ F b h := qQ
    (F b) c d Eh m hcd hEh (hh b ⟨hab, le_rfl⟩) hbc hbd h hhmem
  exact qQ (fun θ => F θ h) a b Eθ (m - Eh)
    hab hEθ (hθ h hhmem) hleft hright θ hθmem
theorem cubicPhase_positive_on_rectangle
    (n α β f g F G r v a b c d m : ℝ)
    (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (hac : m ≤ qH n α β f g a c) (had : m ≤ qH n α β f g a d)
    (hbc : m ≤ qH n α β f g b c) (hbd : m ≤ qH n α β f g b d)
    (hm : (qI n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < qH             n α β f g θ h := by
  have hr : 0 ≤ r := (abs_nonneg c).trans (hcell c ⟨le_rfl, hcd⟩).2
  have haerr := zL n F G r (hf.trans hF) (hg.trans hG) hr
  have H := rectangle_lower_bound (qH n α β f g) a b c d
    (qI n F G r * (b - a) ^ 2 / 8)
    (max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2 / 8) m
    hab hcd (by positivity) (by positivity)
    (fun h hh t ht => cubicPhase_angular_interpolation n α β f g F G h r a b t
      hn hf hg hF hG (hcell h hh).2 hab ht)
    (fun θ _ t ht => cubicPhase_height_interpolation n α β f g F G θ r v c d t
      hf hg hF hG hv hcd ht hcell) hac had hbc hbd
  intro θ hθ h hh
  have H' := H θ hθ h hh
  linarith
end EHP
end
section
namespace EHP
theorem cubicCoordinate_positive_on_rectangle
    (n : ℕ) (A B u : ℂ) (F G r v a b c d m : ℝ)
    (hn : 4 ≤ n) (hu : ‖u‖ = 1) (hF : ‖A‖ ≤ F) (hG : ‖B‖ ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (hac : m ≤ qG n A B u a c)
    (had : m ≤ qG n A B u a d)
    (hbc : m ≤ qG n A B u b c)
    (hbd : m ≤ qG n A B u b d)
    (hm : (qI n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < qG                  n A B u θ h := by
  let s := A.arg / 2
  let α := (n : ℝ) * s - u.arg
  let β := B.arg - 3 * s
  have he (x h : ℝ) : qG n A B u x h =
      qH             n α β ‖A‖ ‖B‖ (x - s) h := by
    simpa only [s, α, β, sub_add_cancel] using cubicCoordinate_phase n (by omega) A B u hu (x - s) h
  rw [he] at hac had hbc hbd
  have herror : (qI n F G r * ((b - s) - (a - s)) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m := by
    simpa only [sub_sub_sub_cancel_right] using hm
  have H := cubicPhase_positive_on_rectangle n α β ‖A‖ ‖B‖ F G r v
    (a - s) (b - s) c d m (by exact_mod_cast hn) (norm_nonneg _) (norm_nonneg _)
    hF hG hv (sub_le_sub_right hab s) hcd hcell hac had hbc hbd herror
  intro θ hθ h hh
  rw [he]
  exact H (θ - s) ⟨sub_le_sub_right hθ.1 s, sub_le_sub_right hθ.2 s⟩ h hh
theorem cubicCoordinate_positive_of_strict_vertices
    (n : ℕ) (A B u : ℂ) (F G r v a b c d e : ℝ)
    (hn : 4 ≤ n) (hu : ‖u‖ = 1) (hF : ‖A‖ ≤ F) (hG : ‖B‖ ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (he : (qI n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 ≤ e)
    (hac : e < qG n A B u a c)
    (had : e < qG n A B u a d)
    (hbc : e < qG n A B u b c)
    (hbd : e < qG n A B u b d) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < qG                  n A B u θ h := by
  let m := min (min (qG n A B u a c) (qG n A B u a d))
    (min (qG n A B u b c) (qG n A B u b d))
  have hm : e < m := lt_min (lt_min hac had) (lt_min hbc hbd)
  exact cubicCoordinate_positive_on_rectangle n A B u F G r v a b c d m
    hn hu hF hG hv hab hcd hcell
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (he.trans_lt hm)
end EHP
end
section
open Inclusion
namespace EHP
def qM (j : ℕ) : ℚ := -3 + 3 * (j : ℚ) / 128
def zC (n : ℕ) (F G r : ℚ) : ℚ :=
  (4 * (n : ℚ) - 6) ^ 2 * (G ^ 2 + 4 * F ^ 3 / 27) +
  2 * (2 * (n : ℚ) - 1) ^ 2 * F * G * r +
  (8 + 8 / 3 * ((n : ℚ) - 2) ^ 2) * F ^ 2 * r ^ 2 +
  (4 * (n : ℚ) - 6) ^ 2 * G * r ^ 3 + 16 * F * r ^ 4
theorem qu                      (j : ℕ) : (qM                 j : ℝ) = qJ         j := by
  norm_num [qM, qJ]
theorem rationalAngularError_cast (n : ℕ) (F G r : ℚ) :
    (zC                   n F G r : ℝ) = qI                n F G r := by
  norm_num [zC, qI]
def qg (j : ℕ) : DInterval Dyadic :=
  IntervalDyadicReal.rat (qM j) 60
theorem gridHeightEnclosure_correct (j : ℕ) : qJ         j ∈ qg                  j := by
  rw [← qu]
  exact IntervalDyadicReal.ratCast_mem _ _
end EHP
end
section
open Inclusion
open scoped ENNReal
namespace EHP
def zY (Z : ComplexDyadicInterval) (prec : ℕ) : DInterval Dyadic :=
  qX (qX
    ((IntervalDyadicReal.rat (3 / 8) prec).mul
      (qa (Z.norm prec) prec)) prec) prec
theorem quarticGammaBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) :
    Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) ∈ zY              Z prec := by
  have H := qL _ prec _ (qL _ prec _
    (IntervalDyadicReal.mul_mem (IntervalDyadicReal.ratCast_mem (3 / 8) prec)
      (qh _ prec _ (ComplexDyadicInterval.norm_correct Z ζ hζ prec))))
  have he : (3 : ℝ) / (8 * ‖ζ‖) = (3 / 8 : ℝ) * ‖ζ‖⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at H
  simpa only [he, zY] using H
end EHP
end
section
open Inclusion
namespace EHP
def qN (I J : ComplexDyadicInterval) : Bool :=
  qd I.re J.re && qd I.im J.im
theorem qU (I J : ComplexDyadicInterval)
    (hcheck : qN                       I J = true) (z : ℂ) (hz : I.Contains z) : J.Contains z := by
  simp only [qN, Bool.and_eq_true] at hcheck
  exact ⟨qW I.re J.re hcheck.1 z.re hz.1,
    qW I.im J.im hcheck.2 z.im hz.2⟩
structure QuarticInput where
  E : ComplexDyadicInterval
  J : ComplexDyadicInterval
  C : ComplexDyadicInterval
  Z : ComplexDyadicInterval
  F : ℚ
  G : ℚ
  gamma : ℚ
def zN (I J : DInterval Dyadic) : Bool := (I.le J).isTrue
theorem qy (I J : DInterval Dyadic) (x y : ℝ)
    (hx : x ∈ I) (hy : y ∈ J) (hc : zN I J = true) : x ≤ y :=
  qr (IntervalDyadicReal.le_mem hx hy)
    (IntervalBool.eq_true_of_isTrue_eq_true hc)
def qt (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput) : Bool :=
  qN (qn Z prec) a.E &&
  qN ((qn Z prec).mul (zQ Z prec)) a.J &&
  qN ((qn Z prec).mul (zg Z prec)) a.C &&
  qN (zQ Z prec).conjugate a.Z &&
  zN ((zQ Z prec).norm prec) (IntervalDyadicReal.rat a.F prec) &&
  zN ((zg Z prec).norm prec) (IntervalDyadicReal.rat a.G prec) &&
  zN (IntervalDyadicReal.rat a.gamma prec) (zY Z prec) &&
  decide (0 ≤ a.gamma)
theorem zP (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (hcheck : qt Z prec a = true) (ζ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    let A := -1 - ζ ^ 2 / 3
    let B := 2 * ζ / 3 - 2 * ζ ^ 3 / 27
    let u := ζ / (‖ζ‖ : ℂ)
    a.E.Contains u⁻¹ ∧ a.J.Contains (u⁻¹ * A) ∧ a.C.Contains (u⁻¹ * B) ∧
      a.Z.Contains (star A) ∧ ‖A‖ ≤ (a.F : ℝ) ∧ ‖B‖ ≤ (a.G : ℝ) ∧
      (a.gamma : ℝ) ≤ Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) ∧ 0 ≤ (a.gamma : ℝ) := by
  dsimp only
  simp only [qt, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hE, hJ⟩, hC⟩, hZ⟩, hF⟩, hG⟩, hgamma⟩, hpos⟩
  obtain ⟨hE', hJ', hC', hZ'⟩ := quartic_coefficient_boxes_correct Z prec ζ hζ hζ0
  exact ⟨qU _ _ hE _ hE',
    qU _ _ hJ _ hJ',
    qU _ _ hC _ hC',
    qU _ _ hZ _ hZ',
    qy _ _ _ _
      (ComplexDyadicInterval.norm_correct _ _ (zc Z prec ζ hζ) prec)
      (IntervalDyadicReal.ratCast_mem a.F prec) hF,
    qy _ _ _ _
      (ComplexDyadicInterval.norm_correct _ _ (zb Z prec ζ hζ) prec)
      (IntervalDyadicReal.ratCast_mem a.G prec) hG,
    qy _ _ _ _ (IntervalDyadicReal.ratCast_mem a.gamma prec)
      (quarticGammaBox_correct Z prec ζ hζ) hgamma,
    Rat.cast_nonneg.mpr hpos⟩
end EHP
end
section
open Inclusion
namespace EHP
def qO (j₀ j₁ : ℕ) : ℚ :=
  max |qM j₀| |qM j₁|
def qP (j₀ j₁ : ℕ) : ℚ :=
  max 0 (max (qM j₀) (-qM j₁))
def qZ (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ) : ℚ :=
  let r := qO j₀ j₁
  let v := qP j₀ j₁
  (10 * zC n F G r * (((k₁ : ℚ) - k₀) / 256) ^ 2 +
    max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) *
      (qM j₁ - qM j₀) ^ 2) / 8
theorem gridRectangle_height_bounds (j₀ j₁ : ℕ) (h : ℝ)
    (hh : h ∈ Set.Icc (qJ j₀) (qJ j₁)) :
    (qP                    j₀ j₁ : ℝ) ≤ |h| ∧ |h| ≤ (qO                  j₀ j₁ : ℝ) := by
  simp only [qP, qO, Rat.cast_max, Rat.cast_zero,
    Rat.cast_abs, Rat.cast_neg, qu]
  constructor
  · exact max_le (abs_nonneg _) (max_le (hh.1.trans (le_abs_self _))
      ((neg_le_neg hh.2).trans (neg_le_abs _)))
  · apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hh.1),
      hh.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
theorem gridRectangleError_bounds (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ)
    (hF : 0 ≤ F) (hG : 0 ≤ G) :
    let r : ℝ := qO j₀ j₁
    let v : ℝ := qP j₀ j₁
    (qI n F G r * (qK k₁ - qK k₀) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) *
        (qJ j₁ - qJ j₀) ^ 2) / 8 ≤
      (qZ                 n k₀ k₁ j₀ j₁ F G : ℝ) := by
  dsimp only
  have hr : (0 : ℝ) ≤ qO                  j₀ j₁ := by
    simp only [qO, Rat.cast_max, Rat.cast_abs]
    exact (abs_nonneg _).trans (le_max_left _ _)
  have hA := zL n F G (qO j₀ j₁)
    (Rat.cast_nonneg.mpr hF) (Rat.cast_nonneg.mpr hG) hr
  have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have H := mul_le_mul_of_nonneg_left hp
    (mul_nonneg hA (sq_nonneg (((k₁ : ℝ) - k₀) / 256)))
  have hw : qK        k₁ - qK        k₀ = (((k₁ : ℝ) - k₀) / 256) * Real.pi := by
    unfold qK
    ring
  rw [hw]
  simp only [qZ, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_max, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_zero, rationalAngularError_cast, qu]
  nlinarith
end EHP
end
section
open Inclusion
namespace EHP
def qm (T : ℕ → DInterval Dyadic × DInterval Dyadic) (k : ℕ) : ComplexDyadicInterval :=
  ⟨(T (k % 512)).2, (T (k % 512)).1⟩
theorem witnessExpGrid_correct (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, qB k (T k)) (k : ℕ) :
    (qm T k).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I)) :=
  complex_exp_from_trigWitness k (T (k % 512)) (hT _ (Nat.mod_lt _ (by norm_num)))
theorem witnessExpGrid_pow_correct (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, qB k (T k)) (j k : ℕ) :
    (qm T (j * k)).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I) ^ j) := by
  rw [← Complex.exp_nat_mul]
  have he : (j : ℂ) * ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I) =
      ((((j * k : ℕ) : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he]
  exact witnessExpGrid_correct T hT (j * k)
def qT (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (n k : ℕ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) (height bound : DInterval Dyadic) : Bool :=
  let E := E₀.mul (qm T (n * k))
  let J := J₀.mul (qm T ((n - 2) * k))
  let C := C₀.mul (qm T ((n - 3) * k))
  let Z := Z₀.mul (qm T (2 * k))
  zk E.re E.im J.im Z.re Z.im C.im height bound
theorem witnessGridVertexCheck_sound (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, qB k (T k)) (n k : ℕ) (hn : 3 ≤ n)
    (A B u : ℂ) (hu : ‖u‖ = 1) (h m : ℝ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (height bound : DInterval Dyadic) (hE₀ : E₀.Contains u⁻¹) (hJ₀ : J₀.Contains (u⁻¹ * A))
    (hC₀ : C₀.Contains (u⁻¹ * B)) (hZ₀ : Z₀.Contains (star A))
    (hh : h ∈ height) (hm : 27 * m ∈ bound)
    (hcheck : qT T n k E₀ J₀ C₀ Z₀ height bound = true) :
    m < qG                  n A B u (qK        k) h := by
  let θ := qK k
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  have hpow (j : ℕ) : (qm T (j * k)).Contains (v ^ j) :=
    witnessExpGrid_pow_correct T hT j k
  have hE := E₀.mul_correct _ u⁻¹ (v ^ n) hE₀ (hpow n)
  have hJ := J₀.mul_correct _ (u⁻¹ * A) (v ^ (n - 2)) hJ₀ (hpow (n - 2))
  have hC := C₀.mul_correct _ (u⁻¹ * B) (v ^ (n - 3)) hC₀ (hpow (n - 3))
  have hZ := Z₀.mul_correct _ (star A) (v ^ 2) hZ₀ (hpow 2)
  have heq : (u⁻¹ * v ^ n) * star (u⁻¹ * A * v ^ (n - 2)) = star A * v ^ 2 :=
    cubicCoordinate_product n (by omega) A u v hu (Complex.norm_exp_ofReal_mul_I θ)
  rw [← heq] at hZ
  exact cubicVertexCheck_sound _ _ _ _ m _ _ _ _ _ _ _ _
    hE.1 hE.2 hJ.2 hZ.1 hZ.2 hC.2 hh hm hcheck
def qw (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) : Bool :=
  let bound := IntervalDyadicReal.rat (27 * qZ n k₀ k₁ j₀ j₁ F G) 60
  qT T n k₀ E₀ J₀ C₀ Z₀ (qg j₀) bound &&
  qT T n k₀ E₀ J₀ C₀ Z₀ (qg j₁) bound &&
  qT T n k₁ E₀ J₀ C₀ Z₀ (qg j₀) bound &&
  qT T n k₁ E₀ J₀ C₀ Z₀ (qg j₁) bound
theorem witnessRectangleCheck_sound (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, qB k (T k)) (n k₀ k₁ j₀ j₁ : ℕ) (hn : 4 ≤ n)
    (hk : k₀ ≤ k₁) (hj : j₀ ≤ j₁) (A B u : ℂ) (hu : ‖u‖ = 1)
    (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (hF : ‖A‖ ≤ (F : ℝ)) (hG : ‖B‖ ≤ (G : ℝ))
    (hE : E₀.Contains u⁻¹) (hJ : J₀.Contains (u⁻¹ * A))
    (hC : C₀.Contains (u⁻¹ * B)) (hZ : Z₀.Contains (star A))
    (hcheck : qw T n k₀ k₁ j₀ j₁ F G E₀ J₀ C₀ Z₀ = true) :
    ∀ θ ∈ Set.Icc (qK k₀) (qK k₁),
      ∀ h ∈ Set.Icc (qJ         j₀) (qJ         j₁), 0 < qG                  n A B u θ h := by
  let e : ℝ := qZ n k₀ k₁ j₀ j₁ F G
  have hm : 27 * e ∈ IntervalDyadicReal.rat (27 * qZ                 n k₀ k₁ j₀ j₁ F G) 60 := by
    simpa only [e, Rat.cast_mul, Rat.cast_ofNat] using
      IntervalDyadicReal.ratCast_mem (27 * qZ n k₀ k₁ j₀ j₁ F G) 60
  have H (k j : ℕ) (ht : qT T n k E₀ J₀ C₀ Z₀ (qg j)
      (IntervalDyadicReal.rat (27 * qZ n k₀ k₁ j₀ j₁ F G) 60) = true) :
      e < qG n A B u (qK k) (qJ j) :=
    witnessGridVertexCheck_sound T hT n k (by omega) A B u hu _ e _ _ _ _ _ _
      hE hJ hC hZ (gridHeightEnclosure_correct j) hm ht
  simp only [qw, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨h₀₀, h₀₁⟩, h₁₀⟩, h₁₁⟩
  have hθ : qK        k₀ ≤ qK        k₁ := by
    unfold qK
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) Real.pi_pos.le) (by norm_num)
  have hh : qJ         j₀ ≤ qJ         j₁ := by
    unfold qJ
    have H : (j₀ : ℝ) ≤ j₁ := by exact_mod_cast hj
    linarith
  have hv : (0 : ℝ) ≤ qP                    j₀ j₁ := by
    simp only [qP, Rat.cast_max, Rat.cast_zero]
    exact le_max_left _ _
  exact cubicCoordinate_positive_of_strict_vertices n A B u F G
    (qO j₀ j₁) (qP j₀ j₁)
    (qK k₀) (qK k₁) (qJ j₀) (qJ j₁) e
    hn hu hF hG hv hθ hh (gridRectangle_height_bounds j₀ j₁)
    (gridRectangleError_bounds n k₀ k₁ j₀ j₁ F G
      (Rat.cast_nonneg.mp ((norm_nonneg _).trans hF))
      (Rat.cast_nonneg.mp ((norm_nonneg _).trans hG)))
    (H _ _ h₀₀) (H _ _ h₀₁) (H _ _ h₁₀) (H _ _ h₁₁)
end EHP
end
section
open Inclusion MeasureTheory
open scoped ENNReal
namespace EHP
structure GridRectangle where
  k₀ : ℕ
  k₁ : ℕ
  j₀ : ℕ
  j₁ : ℕ
  deriving DecidableEq, Repr
def GridRectangle.valid (r : GridRectangle) : Prop :=
  r.k₀ < r.k₁ ∧ r.k₁ ≤ 256 ∧ r.j₀ < r.j₁ ∧ r.j₁ ≤ 256
instance (r : GridRectangle) : Decidable r.valid := inferInstanceAs (Decidable
  (r.k₀ < r.k₁ ∧ r.k₁ ≤ 256 ∧ r.j₀ < r.j₁ ∧ r.j₁ ≤ 256))
def GridRectangle.separated (r s : GridRectangle) : Prop :=
  r.k₁ ≤ s.k₀ ∨ s.k₁ ≤ r.k₀ ∨ r.j₁ ≤ s.j₀ ∨ s.j₁ ≤ r.j₀
instance (r s : GridRectangle) : Decidable (r.separated s) := inferInstanceAs (Decidable
  (r.k₁ ≤ s.k₀ ∨ s.k₁ ≤ r.k₀ ∨ r.j₁ ≤ s.j₀ ∨ s.j₁ ≤ r.j₀))
def GridRectangle.areaUnits (r : GridRectangle) : ℕ := (r.k₁ - r.k₀) * (r.j₁ - r.j₀)
theorem zS             : Monotone qK        := by
  intro i j hij
  unfold qK
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) Real.pi_pos.le) (by norm_num)
theorem zm              : Monotone qJ         := by
  intro i j hij
  unfold qJ
  have H : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith
theorem gridRectangle_disjoint (r s : GridRectangle) (h : r.separated s) :
    Disjoint ((Set.Ioo (qK r.k₀) (qK r.k₁)) ×ˢ
      (Set.Ioo (qJ r.j₀) (qJ r.j₁)))
      ((Set.Ioo (qK s.k₀) (qK s.k₁)) ×ˢ
        (Set.Ioo (qJ         s.j₀) (qJ         s.j₁))) := by
  apply Set.disjoint_left.mpr
  rintro ⟨θ, h'⟩ hr hs
  rcases h with h | h | h | h
  · exact (not_lt_of_ge (zS h)) (hs.1.1.trans hr.1.2)
  · exact (not_lt_of_ge (zS h)) (hr.1.1.trans hs.1.2)
  · exact (not_lt_of_ge (zm h)) (hs.2.1.trans hr.2.2)
  · exact (not_lt_of_ge (zm h)) (hr.2.1.trans hs.2.2)
theorem gridRectangle_area (r : GridRectangle) (hr : r.valid) :
    ENNReal.ofReal (qK r.k₁ - qK r.k₀) *
      ENNReal.ofReal (qJ r.j₁ - qJ r.j₀) =
        (r.areaUnits : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) := by
  have hθ : 0 ≤ qK r.k₁ - qK r.k₀ := sub_nonneg.mpr (zS hr.1.le)
  rw [← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r.areaUnits)]
  congr 1
  simp only [qK, qJ, GridRectangle.areaUnits, Nat.cast_mul,
    Nat.cast_sub hr.1.le, Nat.cast_sub hr.2.2.1.le]
  ring
theorem gridRectangles_area_le_region (I : Finset GridRectangle)
    (F : ℝ → ℝ → Prop) [∀ θ h, Decidable (F θ h)]
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hF : ∀ r ∈ I, ∀ θ ∈ Set.Icc (qK r.k₀) (qK r.k₁),
      ∀ h ∈ Set.Icc (qJ r.j₀) (qJ r.j₁), F θ h) :
    ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) ≤
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, if F θ h then (1 : ℝ≥0∞) else 0 := by
  have H := rectangle_area_le_region I (fun r => qK r.k₀) (fun r => qK r.k₁)
    (fun r => qJ r.j₀) (fun r => qJ r.j₁) F
    (fun r hr => ⟨by unfold qK; positivity,
      by simpa only [qK       , Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (256 : ℝ) ≠ 0)]
        using zS (hvalid r hr).2.1⟩)
    (fun r hr s hs hne => gridRectangle_disjoint r s (hsep r hr s hs hne))
    (fun r hr θ hθ h hh => hF r hr θ ⟨hθ.1.le, hθ.2.le⟩ h ⟨hh.1.le, hh.2.le⟩)
  have he : (∑ r ∈ I, ENNReal.ofReal (qK r.k₁ - qK r.k₀) *
      ENNReal.ofReal (qJ r.j₁ - qJ r.j₀)) =
      ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) := by
    calc
      _ = ∑ r ∈ I, (r.areaUnits : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) :=
        Finset.sum_congr rfl (fun r hr => gridRectangle_area r (hvalid r hr))
      _ = _ := by rw [← Finset.sum_mul, Nat.cast_sum]
  rwa [he] at H
end EHP
end
section
open Inclusion MeasureTheory Polynomial
open scoped ENNReal
namespace EHP
def qD (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (a : QuarticInput) (r : GridRectangle) : Bool :=
  qw T 4 r.k₀ r.k₁ r.j₀ r.j₁ a.F a.G a.E a.J a.C a.Z
def HA (Δ : ℂ → ℂ → ℝ) : Prop := ∀ ζ w₀ : ℂ, ζ ≠ 0 →
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if 0 < qG 4 (-1 - ζ ^ 2 / 3) (2 * ζ / 3 - 2 * ζ ^ 3 / 27)
        (ζ / (‖ζ‖ : ℂ)) θ h then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (Δ ζ w₀)
def HB (Δ : ℂ → ℂ → ℝ) : Prop := ∀ ζ w₀ : ℂ, ζ ≠ 0 → 0 ≤ Δ ζ w₀
theorem quarticAdaptive_area_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, qB k (T k))
    (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (ha : qt Z prec a = true) (I : Finset GridRectangle)
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hcheck : ∀ r ∈ I, qD T a r = true)
    (ζ w₀ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) ≤
      ENNReal.ofReal (Δ ζ w₀) := by
  obtain ⟨hE, hJ, hC, hZ, hF, hG, _, _⟩ := zP Z prec a ha ζ hζ hζ0
  have hu := (zV ζ hζ0).1
  have H := gridRectangles_area_le_region I
    (fun θ h => 0 < qG 4 (-1 - ζ ^ 2 / 3)
      (2 * ζ / 3 - 2 * ζ ^ 3 / 27) (ζ / (‖ζ‖ : ℂ)) θ h) hvalid hsep
    (fun r hr => witnessRectangleCheck_sound T hT 4 r.k₀ r.k₁ r.j₀ r.j₁ (by norm_num)
      (hvalid r hr).1.le (hvalid r hr).2.2.1.le _ _ _ hu a.F a.G a.E a.J a.C a.Z
      hF hG hE hJ hC hZ (hcheck r hr))
  have H' := hA0 ζ w₀ hζ0
  exact H.trans H'
theorem quarticAdaptive_sound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, qB k (T k))
    (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (ha : qt Z prec a = true) (I : Finset GridRectangle)
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hcheck : ∀ r ∈ I, qD T a r = true)
    (harea : (29 / 20 : ℚ) < a.gamma * (3 * (333 / 106) / 32768) * ∑ r ∈ I, r.areaUnits)
    (ζ w₀ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      Δ ζ w₀ := by
  obtain ⟨_, _, _, _, _, _, hgamma, hg0⟩ := zP Z prec a ha ζ hζ hζ0
  have hδ := hB0 ζ w₀ hζ0
  have H := quarticAdaptive_area_bound Δ hA0 T hT Z prec a ha I hvalid hsep hcheck ζ w₀ hζ hζ0
  have hreal := ENNReal.toReal_mono (by simp) H
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * Real.pi / 32768)] at hreal
  have hq : (29 / 20 : ℝ) < (a.gamma : ℝ) * (3 * (333 / 106) / 32768) *
      (∑ r ∈ I, r.areaUnits : ℕ) := by
    have H' : (((29 / 20 : ℚ) : ℝ)) <
        ((a.gamma * (3 * (333 / 106) / 32768) * ∑ r ∈ I, r.areaUnits : ℚ) : ℝ) :=
      Rat.cast_lt.mpr harea
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using H'
  have hpi : (333 / 106 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hsmall : (3 * (333 / 106) / 32768 : ℝ) * (∑ r ∈ I, r.areaUnits : ℕ) ≤
      Δ ζ w₀ := by
    calc
      _ ≤ (3 * Real.pi / 32768) * (∑ r ∈ I, r.areaUnits : ℕ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by simpa only [mul_comm] using hreal
  calc
    (29 / 20 : ℝ) < (a.gamma : ℝ) *
        ((3 * (333 / 106) / 32768) * (∑ r ∈ I, r.areaUnits : ℕ)) := by
          simpa only [mul_assoc] using hq
    _ ≤ (a.gamma : ℝ) * Δ ζ w₀ :=
      mul_le_mul_of_nonneg_left hsmall hg0
    _ ≤ _ := mul_le_mul_of_nonneg_right hgamma hδ
end EHP
end
section
open Inclusion
namespace EHP
def qx (lo hi : ℕ) : DInterval Dyadic :=
  .Icc (IntervalDyadicReal.rat ((lo : ℚ) / 128) 60).lb
    (IntervalDyadicReal.rat ((hi : ℚ) / 128) 60).ub
theorem quarticParameterRange_correct (lo hi : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc ((lo : ℝ) / 128) ((hi : ℝ) / 128)) :
    t ∈ qx                    lo hi := by
  have hl := IntervalDyadicReal.ratCast_mem ((lo : ℚ) / 128) 60
  have hu := IntervalDyadicReal.ratCast_mem ((hi : ℚ) / 128) 60
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at hl hu
  exact DInterval.mem_Icc_of_le hl ht.1 ht.2 hu
end EHP
end
section
open Inclusion
namespace EHP.TrigTable
def te448 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-815238614083329124) 60) (dP (-815238614083268691) 60)), (.Icc (dP 815238614083268505 60) (dP 815238614083328936 60)))
theorem ts448 : qA                   te447 te448 = true := by decide +kernel
theorem tv448 : qB 448 te448 :=
  qC 447 te447 te448 tv447 ts448
def te449 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-805172996250310217) 60) (dP (-805172996250249043) 60)), (.Icc (dP 825181459979689763 60) (dP 825181459979750935 60)))
theorem ts449 : qA                   te448 te449 = true := by decide +kernel
theorem tv449 : qB 449 te449 :=
  qC 448 te448 te449 tv448 ts449
def te450 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-794986122325715063) 60) (dP (-794986122325653140) 60)), (.Icc (dP 835000036583494026 60) (dP 835000036583555947 60)))
theorem ts450 : qA                   te449 te450 = true := by decide +kernel
theorem tv450 : qB 450 te450 :=
  qC 449 te449 te450 tv449 ts450
def te451 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-784679526415286439) 60) (dP (-784679526415223758) 60)), (.Icc (dP 844692865253160323 60) (dP 844692865253223003 60)))
theorem ts451 : qA                   te450 te451 = true := by decide +kernel
theorem tv451 : qB 451 te451 :=
  qC 450 te450 te451 tv450 ts451
def te452 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-774254760654457818) 60) (dP (-774254760654394369) 60)), (.Icc (dP 854258486284344028 60) (dP 854258486284407476 60)))
theorem ts452 : qA                   te451 te452 = true := by decide +kernel
theorem tv452 : qB 452 te452 :=
  qC 451 te451 te452 tv451 ts452
def te453 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-763713394974607477) 60) (dP (-763713394974543251) 60)), (.Icc (dP 863695459129702964 60) (dP 863695459129767190 60)))
theorem ts453 : qA                   te452 te453 = true := by decide +kernel
theorem tv453 : qB 453 te453 :=
  qC 452 te452 te453 tv452 ts453
def te454 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-753057016866632613) 60) (dP (-753057016866567600) 60)), (.Icc (dP 873002362615838535 60) (dP 873002362615903548 60)))
theorem ts454 : qA                   te453 te454 = true := by decide +kernel
theorem tv454 : qB 454 te454 :=
  qC 453 te453 te454 tv453 ts454
def te455 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-742287231141879047) 60) (dP (-742287231141813237) 60)), (.Icc (dP 882177795157319210 60) (dP 882177795157385020 60)))
theorem ts455 : qA                   te454 te455 = true := by decide +kernel
theorem tv455 : qB 455 te455 :=
  qC 454 te454 te455 tv454 ts455
def te456 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-731405659690462541) 60) (dP (-731405659690395925) 60)), (.Icc (dP 891220374967754135 60) (dP 891220374967820752 60)))
theorem ts456 : qA                   te455 te456 = true := by decide +kernel
theorem tv456 : qB 456 te456 :=
  qC 455 te455 te456 tv455 ts456
def te457 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-720413941237018114) 60) (dP (-720413941236950682) 60)), (.Icc (dP 900128740267885081 60) (dP 900128740267952514 60)))
theorem ts457 : qA                   te456 te457 = true := by decide +kernel
theorem tv457 : qB 457 te457 :=
  qC 456 te456 te457 tv456 ts457
def te458 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-709313731093914136) 60) (dP (-709313731093845879) 60)), (.Icc (dP 908901549490665391 60) (dP 908901549490733650 60)))
theorem ts458 : qA                   te457 te458 = true := by decide +kernel
theorem tv458 : qB 458 te458 :=
  qC 457 te457 te458 tv457 ts458
def te459 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-698106700911968378) 60) (dP (-698106700911899285) 60)), (.Icc (dP 917537481483295043 60) (dP 917537481483364137 60)))
theorem ts459 : qA                   te458 te459 = true := by decide +kernel
theorem tv459 : qB 459 te459 :=
  qC 458 te458 te459 tv458 ts459
def te460 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-686794538428703543) 60) (dP (-686794538428633605) 60)), (.Icc (dP 926035235706181401 60) (dP 926035235706251341 60)))
theorem ts460 : qA                   te459 te460 = true := by decide +kernel
theorem tv460 : qB 460 te460 :=
  qC 459 te459 te460 tv459 ts460
def te461 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-675378947214180208) 60) (dP (-675378947214109414) 60)), (.Icc (dP 934393532428795694 60) (dP 934393532428866490 60)))
theorem ts461 : qA                   te460 te461 = true := by decide +kernel
theorem tv461 : qB 461 te461 :=
  qC 460 te460 te461 tv460 ts461
def te462 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-663861646414445436) 60) (dP (-663861646414373775) 60)), (.Icc (dP 942611112922395729 60) (dP 942611112922467391 60)))
theorem ts462 : qA                   te461 te462 = true := by decide +kernel
theorem tv462 : qB 462 te462 :=
  qC 461 te461 te462 tv461 ts462
def te463 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-652244370492635705) 60) (dP (-652244370492563167) 60)), (.Icc (dP 950686739649585805 60) (dP 950686739649658344 60)))
theorem ts463 : qA                   te462 te463 = true := by decide +kernel
theorem tv463 : qB 463 te463 :=
  qC 462 te462 te463 tv462 ts463
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te464 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-640528868967773141) 60) (dP (-640528868967699714) 60)), (.Icc (dP 958619196450685297 60) (dP 958619196450758725 60)))
theorem ts464 : qA                   te463 te464 = true := by decide +kernel
theorem tv464 : qB 464 te464 :=
  qC 463 te463 te464 tv463 ts464
def te465 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-628716906151294386) 60) (dP (-628716906151220061) 60)), (.Icc (dP 966407288726877829 60) (dP 966407288726952157 60)))
theorem ts465 : qA                   te464 te465 = true := by decide +kernel
theorem tv465 : qB 465 te465 :=
  qC 464 te464 te465 tv464 ts465
def te466 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-616810260881351789) 60) (dP (-616810260881276554) 60)), (.Icc (dP 974049843620113461 60) (dP 974049843620188699 60)))
theorem ts466 : qA                   te465 te466 = true := by decide +kernel
theorem tv466 : qB 466 te466 :=
  qC 465 te465 te466 tv465 ts466
def te467 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-604810726254926920) 60) (dP (-604810726254850764) 60)), (.Icc (dP 981545710189736798 60) (dP 981545710189812957 60)))
theorem ts467 : qA                   te466 te467 = true := by decide +kernel
theorem tv467 : qB 467 te467 :=
  qC 466 te466 te467 tv466 ts467
def te468 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-592720109357796761) 60) (dP (-592720109357719673) 60)), (.Icc (dP 988893759585814418 60) (dP 988893759585891509 60)))
theorem ts468 : qA                   te467 te468 = true := by decide +kernel
theorem tv468 : qB 468 te468 :=
  qC 467 te467 te468 tv467 ts468
def te469 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-580540230992393236) 60) (dP (-580540230992315205) 60)), (.Icc (dP 996092885219135522 60) (dP 996092885219213557 60)))
theorem ts469 : qA                   te468 te469 = true := by decide +kernel
theorem tv469 : qB 469 te469 :=
  qC 468 te468 te469 tv468 ts469
def te470 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-568272925403597062) 60) (dP (-568272925403518075) 60)), (.Icc (dP 1003142002927860197 60) (dP 1003142002927939187 60)))
theorem ts470 : qA                   te469 te470 = true := by decide +kernel
theorem tv470 : qB 470 te470 :=
  qC 469 te469 te470 tv469 ts470
def te471 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-555920040002507215) 60) (dP (-555920040002427261) 60)), (.Icc (dP 1010040051140790201 60) (dP 1010040051140870158 60)))
theorem ts471 : qA                   te470 te471 = true := by decide +kernel
theorem tv471 : qB 471 te471 :=
  qC 470 te470 te471 tv470 ts471
def te472 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-543483435088227616) 60) (dP (-543483435088146683) 60)), (.Icc (dP 1016785991037237683 60) (dP 1016785991037318618 60)))
theorem ts472 : qA                   te471 te472 = true := by decide +kernel
theorem tv472 : qB 472 te472 :=
  qC 471 te471 te472 tv471 ts472
def te473 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-530964983567712927) 60) (dP (-530964983567631003) 60)), (.Icc (dP 1023378806703467754 60) (dP 1023378806703549679 60)))
theorem ts473 : qA                   te472 te473 = true := by decide +kernel
theorem tv473 : qB 473 te473 :=
  qC 472 te472 te473 tv472 ts473
def te474 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-518366570673715655) 60) (dP (-518366570673632728) 60)), (.Icc (dP 1029817505285691361 60) (dP 1029817505285774289 60)))
theorem ts474 : qA                   te473 te474 = true := by decide +kernel
theorem tv474 : qB 474 te474 :=
  qC 473 te473 te474 tv473 ts474
def te475 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-505690093680877030) 60) (dP (-505690093680793089) 60)), (.Icc (dP 1036101117139585417 60) (dP 1036101117139669360 60)))
theorem ts475 : qA                   te474 te475 = true := by decide +kernel
theorem tv475 : qB 475 te475 :=
  qC 474 te474 te475 tv474 ts475
def te476 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-492937461620004429) 60) (dP (-492937461619919461) 60)), (.Icc (dP 1042228695976317666 60) (dP 1042228695976402636 60)))
theorem ts476 : qA                   te475 te476 = true := by decide +kernel
theorem tv476 : qB 476 te476 :=
  qC 475 te475 te476 tv475 ts476
def te477 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-480110594990578351) 60) (dP (-480110594990492343) 60)), (.Icc (dP 1048199319005054302 60) (dP 1048199319005140312 60)))
theorem ts477 : qA                   te476 te477 = true := by decide +kernel
theorem tv477 : qB 477 te477 :=
  qC 476 te476 te477 tv476 ts477
def te478 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-467211425471532264) 60) (dP (-467211425471445204) 60)), (.Icc (dP 1054012087071928875 60) (dP 1054012087072015937 60)))
theorem ts478 : qA                   te477 te478 = true := by decide +kernel
theorem tv478 : qB 478 te478 :=
  qC 477 te477 te478 tv477 ts478
def te479 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-454241895630348863) 60) (dP (-454241895630260737) 60)), (.Icc (dP 1059666124795451555 60) (dP 1059666124795539682 60)))
theorem ts479 : qA                   te478 te479 = true := by decide +kernel
theorem tv479 : qB 479 te479 :=
  qC 478 te478 te479 tv478 ts479
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te480 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-441203958630516549) 60) (dP (-441203958630427345) 60)), (.Icc (dP 1065160580698338364 60) (dP 1065160580698427568 60)))
theorem ts480 : qA                   te479 te480 = true := by decide +kernel
theorem tv480 : qB 480 te480 :=
  qC 479 te479 te480 tv479 ts480
def te481 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-428099577937390197) 60) (dP (-428099577937299901) 60)), (.Icc (dP 1070494627335740524 60) (dP 1070494627335830819 60)))
theorem ts481 : qA                   te480 te481 = true := by decide +kernel
theorem tv481 : qB 481 te481 :=
  qC 480 te480 te481 tv480 ts481
def te482 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-414930727022500491) 60) (dP (-414930727022409090) 60)), (.Icc (dP 1075667461419854608 60) (dP 1075667461419946008 60)))
theorem ts482 : qA                   te481 te482 = true := by decide +kernel
theorem tv482 : qB 482 te482 :=
  qC 481 te481 te482 tv481 ts482
def te483 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-401699389066356373) 60) (dP (-401699389066263853) 60)), (.Icc (dP 1080678303940894727 60) (dP 1080678303940987245 60)))
theorem ts483 : qA                   te482 te483 = true := by decide +kernel
theorem tv483 : qB 483 te483 :=
  qC 482 te482 te483 tv482 ts483
def te484 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-388407556659785352) 60) (dP (-388407556659691700) 60)), (.Icc (dP 1085526400284408540 60) (dP 1085526400284502190 60)))
theorem ts484 : qA                   te483 te484 = true := by decide +kernel
theorem tv484 : qB 484 te484 :=
  qC 483 te483 te484 tv483 ts484
def te485 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-375057231503856656) 60) (dP (-375057231503761859) 60)), (.Icc (dP 1090211020344919413 60) (dP 1090211020345014209 60)))
theorem ts485 : qA                   te484 te485 = true := by decide +kernel
theorem tv485 : qB 485 te485 :=
  qC 484 te484 te485 tv484 ts485
def te486 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-361650424108432413) 60) (dP (-361650424108336457) 60)), (.Icc (dP 1094731458635877620 60) (dP 1094731458635973576 60)))
theorem ts486 : qA                   te485 te486 = true := by decide +kernel
theorem tv486 : qB 486 te486 :=
  qC 485 te485 te486 tv485 ts486
def te487 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-348189153489392261) 60) (dP (-348189153489295132) 60)), (.Icc (dP 1099087034395904022 60) (dP 1099087034396001151 60)))
theorem ts487 : qA                   te486 te487 = true := by decide +kernel
theorem tv487 : qB 487 te487 :=
  qC 486 te486 te487 tv486 ts487
def te488 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-334675446864576983) 60) (dP (-334675446864478666) 60)), (.Icc (dP 1103277091691310225 60) (dP 1103277091691408541 60)))
theorem ts488 : qA                   te487 te488 = true := by decide +kernel
theorem tv488 : qB 488 te488 :=
  qC 487 te487 te488 tv487 ts488
def te489 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-321111339348496956) 60) (dP (-321111339348397437) 60)), (.Icc (dP 1107300999514879782 60) (dP 1107300999514979301 60)))
theorem ts489 : qA                   te488 te489 = true := by decide +kernel
theorem tv489 : qB 489 te489 :=
  qC 488 te488 te489 tv488 ts489
def te490 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-307498873645851395) 60) (dP (-307498873645750659) 60)), (.Icc (dP 1111158151880895561 60) (dP 1111158151880996296 60)))
theorem ts490 : qA                   te489 te490 = true := by decide +kernel
theorem tv490 : qB 490 te490 :=
  qC 489 te489 te490 tv489 ts490
def te491 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-293840099743904533) 60) (dP (-293840099743802565) 60)), (.Icc (dP 1114847967916398959 60) (dP 1114847967916500927 60)))
theorem ts491 : qA                   te490 te491 = true := by decide +kernel
theorem tv491 : qB 491 te491 :=
  qC 490 te490 te491 tv490 ts491
def te492 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-280137074603765085) 60) (dP (-280137074603661869) 60)), (.Icc (dP 1118369891948667241 60) (dP 1118369891948770456 60)))
theorem ts492 : qA                   te491 te492 = true := by decide +kernel
theorem tv492 : qB 492 te492 :=
  qC 491 te491 te492 tv491 ts492
def te493 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-266391861850615468) 60) (dP (-266391861850510990) 60)), (.Icc (dP 1121723393588895802 60) (dP 1121723393589000279 60)))
theorem ts493 : qA                   te492 te493 = true := by decide +kernel
theorem tv493 : qB 493 te493 :=
  qC 492 te492 te493 tv492 ts493
def te494 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-252606531462937441) 60) (dP (-252606531462831685) 60)), (.Icc (dP 1124907967812072771 60) (dP 1124907967812178526 60)))
theorem ts494 : qA                   te493 te494 = true := by decide +kernel
theorem tv494 : qB 494 te494 :=
  qC 493 te493 te494 tv493 ts494
def te495 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-238783159460780958) 60) (dP (-238783159460673908) 60)), (.Icc (dP 1127923135033033922 60) (dP 1127923135033140970 60)))
theorem ts495 : qA                   te494 te495 = true := by decide +kernel
theorem tv495 : qB 495 te495 :=
  qC 494 te494 te495 tv494 ts495
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te496 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-224923827593123185) 60) (dP (-224923827593014827) 60)), (.Icc (dP 1130768441178686435 60) (dP 1130768441178794792 60)))
theorem ts496 : qA                   te495 te496 = true := by decide +kernel
theorem tv496 : qB 496 te496 :=
  qC 495 te495 te496 tv495 ts496
def te497 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-211030623024364763) 60) (dP (-211030623024255081) 60)), (.Icc (dP 1133443457756390633 60) (dP 1133443457756500315 60)))
theorem ts497 : qA                   te496 te497 = true := by decide +kernel
theorem tv497 : qB 497 te497 :=
  qC 496 te496 te497 tv496 ts497
def te498 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-197105638020010525) 60) (dP (-197105638019899502) 60)), (.Icc (dP 1135947781918489398 60) (dP 1135947781918600421 60)))
theorem ts498 : qA                   te497 te498 = true := by decide +kernel
theorem tv498 : qB 498 te498 :=
  qC 497 te497 te498 tv497 ts498
def te499 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-183150969631582006) 60) (dP (-183150969631469626) 60)), (.Icc (dP 1138281036522975545 60) (dP 1138281036523087926 60)))
theorem ts499 : qA                   te498 te499 = true := by decide +kernel
theorem tv499 : qB 499 te499 :=
  qC 498 te498 te499 tv498 ts499
def te500 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-169168719380809199) 60) (dP (-169168719380695446) 60)), (.Icc (dP 1140442870190288024 60) (dP 1140442870190401780 60)))
theorem ts500 : qA                   te499 te500 = true := by decide +kernel
theorem tv500 : qB 500 te500 :=
  qC 499 te499 te500 tv499 ts500
def te501 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-155160992943149113) 60) (dP (-155160992943033970) 60)), (.Icc (dP 1142432957356228387 60) (dP 1142432957356343533 60)))
theorem ts501 : qA                   te500 te501 = true := by decide +kernel
theorem tv501 : qB 501 te501 :=
  qC 500 te500 te501 tv500 ts501
def te502 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-141129899830678793) 60) (dP (-141129899830562242) 60)), (.Icc (dP 1144250998320989559 60) (dP 1144250998321106112 60)))
theorem ts502 : qA                   te501 te502 = true := by decide +kernel
theorem tv502 : qB 502 te502 :=
  qC 501 te501 te502 tv501 ts502
def te503 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-127077553074410559) 60) (dP (-127077553074292584) 60)), (.Icc (dP 1145896719294289526 60) (dP 1145896719294407503 60)))
theorem ts503 : qA                   te502 te503 = true := by decide +kernel
theorem tv503 : qB 503 te503 :=
  qC 502 te502 te503 tv502 ts503
def te504 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-113006068906077312) 60) (dP (-113006068905957896) 60)), (.Icc (dP 1147369872436603148 60) (dP 1147369872436722567 60)))
theorem ts504 : qA                   te503 te504 = true := by decide +kernel
theorem tv504 : qB 504 te504 :=
  qC 503 te503 te504 tv503 ts504
def te505 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-98917566439435818) 60) (dP (-98917566439314943) 60)), (.Icc (dP 1148670235896485874 60) (dP 1148670235896606752 60)))
theorem ts505 : qA                   te504 te505 = true := by decide +kernel
theorem tv505 : qB 505 te505 :=
  qC 504 te504 te505 tv504 ts505
def te506 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-84814167351135967) 60) (dP (-84814167351013615) 60)), (.Icc (dP 1149797613843983758 60) (dP 1149797613844106114 60)))
theorem ts506 : qA                   te505 te506 = true := by decide +kernel
theorem tv506 : qB 506 te506 :=
  qC 505 te505 te506 tv505 ts506
def te507 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-70697995561204079) 60) (dP (-70697995561080232) 60)), (.Icc (dP 1150751836500124729 60) (dP 1150751836500248581 60)))
theorem ts507 : qA                   te506 te507 = true := by decide +kernel
theorem tv507 : qB 507 te507 :=
  qC 506 te506 te507 tv506 ts507
def te508 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-56571176913188357) 60) (dP (-56571176913062997) 60)), (.Icc (dP 1151532760162486679 60) (dP 1151532760162612045 60)))
theorem ts508 : qA                   te507 te508 = true := by decide +kernel
theorem tv508 : qB 508 te508 :=
  qC 507 te507 te508 tv507 ts508
def te509 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-42435838854014671) 60) (dP (-42435838853887778) 60)), (.Icc (dP 1152140267226838519 60) (dP 1152140267226965418 60)))
theorem ts509 : qA                   te508 te509 = true := by decide +kernel
theorem tv509 : qB 509 te509 :=
  qC 508 te508 te509 tv508 ts509
def te510 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-28294110113600872) 60) (dP (-28294110113472428) 60)), (.Icc (dP 1152574266204850945 60) (dP 1152574266204979394 60)))
theorem ts510 : qA                   te509 te510 = true := by decide +kernel
theorem tv510 : qB 510 te510 :=
  qC 509 te509 te510 tv509 ts510
def te511 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP (-14148120384277900) 60) (dP (-14148120384147886) 60)), (.Icc (dP 1152834691737874240 60) (dP 1152834691738004259 60)))
theorem ts511 : qA                   te510 te511 = true := by decide +kernel
theorem tv511 : qB 511 te511 :=
  qC 510 te510 te511 tv510 ts511
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def entry : ℕ → DInterval Dyadic × DInterval Dyadic
  | 0 => te000
  | 1 => te001
  | 2 => te002
  | 3 => te003
  | 4 => te004
  | 5 => te005
  | 6 => te006
  | 7 => te007
  | 8 => te008
  | 9 => te009
  | 10 => te010
  | 11 => te011
  | 12 => te012
  | 13 => te013
  | 14 => te014
  | 15 => te015
  | 16 => te016
  | 17 => te017
  | 18 => te018
  | 19 => te019
  | 20 => te020
  | 21 => te021
  | 22 => te022
  | 23 => te023
  | 24 => te024
  | 25 => te025
  | 26 => te026
  | 27 => te027
  | 28 => te028
  | 29 => te029
  | 30 => te030
  | 31 => te031
  | 32 => te032
  | 33 => te033
  | 34 => te034
  | 35 => te035
  | 36 => te036
  | 37 => te037
  | 38 => te038
  | 39 => te039
  | 40 => te040
  | 41 => te041
  | 42 => te042
  | 43 => te043
  | 44 => te044
  | 45 => te045
  | 46 => te046
  | 47 => te047
  | 48 => te048
  | 49 => te049
  | 50 => te050
  | 51 => te051
  | 52 => te052
  | 53 => te053
  | 54 => te054
  | 55 => te055
  | 56 => te056
  | 57 => te057
  | 58 => te058
  | 59 => te059
  | 60 => te060
  | 61 => te061
  | 62 => te062
  | 63 => te063
  | 64 => te064
  | 65 => te065
  | 66 => te066
  | 67 => te067
  | 68 => te068
  | 69 => te069
  | 70 => te070
  | 71 => te071
  | 72 => te072
  | 73 => te073
  | 74 => te074
  | 75 => te075
  | 76 => te076
  | 77 => te077
  | 78 => te078
  | 79 => te079
  | 80 => te080
  | 81 => te081
  | 82 => te082
  | 83 => te083
  | 84 => te084
  | 85 => te085
  | 86 => te086
  | 87 => te087
  | 88 => te088
  | 89 => te089
  | 90 => te090
  | 91 => te091
  | 92 => te092
  | 93 => te093
  | 94 => te094
  | 95 => te095
  | 96 => te096
  | 97 => te097
  | 98 => te098
  | 99 => te099
  | 100 => te100
  | 101 => te101
  | 102 => te102
  | 103 => te103
  | 104 => te104
  | 105 => te105
  | 106 => te106
  | 107 => te107
  | 108 => te108
  | 109 => te109
  | 110 => te110
  | 111 => te111
  | 112 => te112
  | 113 => te113
  | 114 => te114
  | 115 => te115
  | 116 => te116
  | 117 => te117
  | 118 => te118
  | 119 => te119
  | 120 => te120
  | 121 => te121
  | 122 => te122
  | 123 => te123
  | 124 => te124
  | 125 => te125
  | 126 => te126
  | 127 => te127
  | 128 => te128
  | 129 => te129
  | 130 => te130
  | 131 => te131
  | 132 => te132
  | 133 => te133
  | 134 => te134
  | 135 => te135
  | 136 => te136
  | 137 => te137
  | 138 => te138
  | 139 => te139
  | 140 => te140
  | 141 => te141
  | 142 => te142
  | 143 => te143
  | 144 => te144
  | 145 => te145
  | 146 => te146
  | 147 => te147
  | 148 => te148
  | 149 => te149
  | 150 => te150
  | 151 => te151
  | 152 => te152
  | 153 => te153
  | 154 => te154
  | 155 => te155
  | 156 => te156
  | 157 => te157
  | 158 => te158
  | 159 => te159
  | 160 => te160
  | 161 => te161
  | 162 => te162
  | 163 => te163
  | 164 => te164
  | 165 => te165
  | 166 => te166
  | 167 => te167
  | 168 => te168
  | 169 => te169
  | 170 => te170
  | 171 => te171
  | 172 => te172
  | 173 => te173
  | 174 => te174
  | 175 => te175
  | 176 => te176
  | 177 => te177
  | 178 => te178
  | 179 => te179
  | 180 => te180
  | 181 => te181
  | 182 => te182
  | 183 => te183
  | 184 => te184
  | 185 => te185
  | 186 => te186
  | 187 => te187
  | 188 => te188
  | 189 => te189
  | 190 => te190
  | 191 => te191
  | 192 => te192
  | 193 => te193
  | 194 => te194
  | 195 => te195
  | 196 => te196
  | 197 => te197
  | 198 => te198
  | 199 => te199
  | 200 => te200
  | 201 => te201
  | 202 => te202
  | 203 => te203
  | 204 => te204
  | 205 => te205
  | 206 => te206
  | 207 => te207
  | 208 => te208
  | 209 => te209
  | 210 => te210
  | 211 => te211
  | 212 => te212
  | 213 => te213
  | 214 => te214
  | 215 => te215
  | 216 => te216
  | 217 => te217
  | 218 => te218
  | 219 => te219
  | 220 => te220
  | 221 => te221
  | 222 => te222
  | 223 => te223
  | 224 => te224
  | 225 => te225
  | 226 => te226
  | 227 => te227
  | 228 => te228
  | 229 => te229
  | 230 => te230
  | 231 => te231
  | 232 => te232
  | 233 => te233
  | 234 => te234
  | 235 => te235
  | 236 => te236
  | 237 => te237
  | 238 => te238
  | 239 => te239
  | 240 => te240
  | 241 => te241
  | 242 => te242
  | 243 => te243
  | 244 => te244
  | 245 => te245
  | 246 => te246
  | 247 => te247
  | 248 => te248
  | 249 => te249
  | 250 => te250
  | 251 => te251
  | 252 => te252
  | 253 => te253
  | 254 => te254
  | 255 => te255
  | 256 => te256
  | 257 => te257
  | 258 => te258
  | 259 => te259
  | 260 => te260
  | 261 => te261
  | 262 => te262
  | 263 => te263
  | 264 => te264
  | 265 => te265
  | 266 => te266
  | 267 => te267
  | 268 => te268
  | 269 => te269
  | 270 => te270
  | 271 => te271
  | 272 => te272
  | 273 => te273
  | 274 => te274
  | 275 => te275
  | 276 => te276
  | 277 => te277
  | 278 => te278
  | 279 => te279
  | 280 => te280
  | 281 => te281
  | 282 => te282
  | 283 => te283
  | 284 => te284
  | 285 => te285
  | 286 => te286
  | 287 => te287
  | 288 => te288
  | 289 => te289
  | 290 => te290
  | 291 => te291
  | 292 => te292
  | 293 => te293
  | 294 => te294
  | 295 => te295
  | 296 => te296
  | 297 => te297
  | 298 => te298
  | 299 => te299
  | 300 => te300
  | 301 => te301
  | 302 => te302
  | 303 => te303
  | 304 => te304
  | 305 => te305
  | 306 => te306
  | 307 => te307
  | 308 => te308
  | 309 => te309
  | 310 => te310
  | 311 => te311
  | 312 => te312
  | 313 => te313
  | 314 => te314
  | 315 => te315
  | 316 => te316
  | 317 => te317
  | 318 => te318
  | 319 => te319
  | 320 => te320
  | 321 => te321
  | 322 => te322
  | 323 => te323
  | 324 => te324
  | 325 => te325
  | 326 => te326
  | 327 => te327
  | 328 => te328
  | 329 => te329
  | 330 => te330
  | 331 => te331
  | 332 => te332
  | 333 => te333
  | 334 => te334
  | 335 => te335
  | 336 => te336
  | 337 => te337
  | 338 => te338
  | 339 => te339
  | 340 => te340
  | 341 => te341
  | 342 => te342
  | 343 => te343
  | 344 => te344
  | 345 => te345
  | 346 => te346
  | 347 => te347
  | 348 => te348
  | 349 => te349
  | 350 => te350
  | 351 => te351
  | 352 => te352
  | 353 => te353
  | 354 => te354
  | 355 => te355
  | 356 => te356
  | 357 => te357
  | 358 => te358
  | 359 => te359
  | 360 => te360
  | 361 => te361
  | 362 => te362
  | 363 => te363
  | 364 => te364
  | 365 => te365
  | 366 => te366
  | 367 => te367
  | 368 => te368
  | 369 => te369
  | 370 => te370
  | 371 => te371
  | 372 => te372
  | 373 => te373
  | 374 => te374
  | 375 => te375
  | 376 => te376
  | 377 => te377
  | 378 => te378
  | 379 => te379
  | 380 => te380
  | 381 => te381
  | 382 => te382
  | 383 => te383
  | 384 => te384
  | 385 => te385
  | 386 => te386
  | 387 => te387
  | 388 => te388
  | 389 => te389
  | 390 => te390
  | 391 => te391
  | 392 => te392
  | 393 => te393
  | 394 => te394
  | 395 => te395
  | 396 => te396
  | 397 => te397
  | 398 => te398
  | 399 => te399
  | 400 => te400
  | 401 => te401
  | 402 => te402
  | 403 => te403
  | 404 => te404
  | 405 => te405
  | 406 => te406
  | 407 => te407
  | 408 => te408
  | 409 => te409
  | 410 => te410
  | 411 => te411
  | 412 => te412
  | 413 => te413
  | 414 => te414
  | 415 => te415
  | 416 => te416
  | 417 => te417
  | 418 => te418
  | 419 => te419
  | 420 => te420
  | 421 => te421
  | 422 => te422
  | 423 => te423
  | 424 => te424
  | 425 => te425
  | 426 => te426
  | 427 => te427
  | 428 => te428
  | 429 => te429
  | 430 => te430
  | 431 => te431
  | 432 => te432
  | 433 => te433
  | 434 => te434
  | 435 => te435
  | 436 => te436
  | 437 => te437
  | 438 => te438
  | 439 => te439
  | 440 => te440
  | 441 => te441
  | 442 => te442
  | 443 => te443
  | 444 => te444
  | 445 => te445
  | 446 => te446
  | 447 => te447
  | 448 => te448
  | 449 => te449
  | 450 => te450
  | 451 => te451
  | 452 => te452
  | 453 => te453
  | 454 => te454
  | 455 => te455
  | 456 => te456
  | 457 => te457
  | 458 => te458
  | 459 => te459
  | 460 => te460
  | 461 => te461
  | 462 => te462
  | 463 => te463
  | 464 => te464
  | 465 => te465
  | 466 => te466
  | 467 => te467
  | 468 => te468
  | 469 => te469
  | 470 => te470
  | 471 => te471
  | 472 => te472
  | 473 => te473
  | 474 => te474
  | 475 => te475
  | 476 => te476
  | 477 => te477
  | 478 => te478
  | 479 => te479
  | 480 => te480
  | 481 => te481
  | 482 => te482
  | 483 => te483
  | 484 => te484
  | 485 => te485
  | 486 => te486
  | 487 => te487
  | 488 => te488
  | 489 => te489
  | 490 => te490
  | 491 => te491
  | 492 => te492
  | 493 => te493
  | 494 => te494
  | 495 => te495
  | 496 => te496
  | 497 => te497
  | 498 => te498
  | 499 => te499
  | 500 => te500
  | 501 => te501
  | 502 => te502
  | 503 => te503
  | 504 => te504
  | 505 => te505
  | 506 => te506
  | 507 => te507
  | 508 => te508
  | 509 => te509
  | 510 => te510
  | 511 => te511
  | _ => te000
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem valid (k : ℕ) (hk : k < 512) : qB               k (entry k) := by
  interval_cases k
  · exact tv000
  · exact tv001
  · exact tv002
  · exact tv003
  · exact tv004
  · exact tv005
  · exact tv006
  · exact tv007
  · exact tv008
  · exact tv009
  · exact tv010
  · exact tv011
  · exact tv012
  · exact tv013
  · exact tv014
  · exact tv015
  · exact tv016
  · exact tv017
  · exact tv018
  · exact tv019
  · exact tv020
  · exact tv021
  · exact tv022
  · exact tv023
  · exact tv024
  · exact tv025
  · exact tv026
  · exact tv027
  · exact tv028
  · exact tv029
  · exact tv030
  · exact tv031
  · exact tv032
  · exact tv033
  · exact tv034
  · exact tv035
  · exact tv036
  · exact tv037
  · exact tv038
  · exact tv039
  · exact tv040
  · exact tv041
  · exact tv042
  · exact tv043
  · exact tv044
  · exact tv045
  · exact tv046
  · exact tv047
  · exact tv048
  · exact tv049
  · exact tv050
  · exact tv051
  · exact tv052
  · exact tv053
  · exact tv054
  · exact tv055
  · exact tv056
  · exact tv057
  · exact tv058
  · exact tv059
  · exact tv060
  · exact tv061
  · exact tv062
  · exact tv063
  · exact tv064
  · exact tv065
  · exact tv066
  · exact tv067
  · exact tv068
  · exact tv069
  · exact tv070
  · exact tv071
  · exact tv072
  · exact tv073
  · exact tv074
  · exact tv075
  · exact tv076
  · exact tv077
  · exact tv078
  · exact tv079
  · exact tv080
  · exact tv081
  · exact tv082
  · exact tv083
  · exact tv084
  · exact tv085
  · exact tv086
  · exact tv087
  · exact tv088
  · exact tv089
  · exact tv090
  · exact tv091
  · exact tv092
  · exact tv093
  · exact tv094
  · exact tv095
  · exact tv096
  · exact tv097
  · exact tv098
  · exact tv099
  · exact tv100
  · exact tv101
  · exact tv102
  · exact tv103
  · exact tv104
  · exact tv105
  · exact tv106
  · exact tv107
  · exact tv108
  · exact tv109
  · exact tv110
  · exact tv111
  · exact tv112
  · exact tv113
  · exact tv114
  · exact tv115
  · exact tv116
  · exact tv117
  · exact tv118
  · exact tv119
  · exact tv120
  · exact tv121
  · exact tv122
  · exact tv123
  · exact tv124
  · exact tv125
  · exact tv126
  · exact tv127
  · exact tv128
  · exact tv129
  · exact tv130
  · exact tv131
  · exact tv132
  · exact tv133
  · exact tv134
  · exact tv135
  · exact tv136
  · exact tv137
  · exact tv138
  · exact tv139
  · exact tv140
  · exact tv141
  · exact tv142
  · exact tv143
  · exact tv144
  · exact tv145
  · exact tv146
  · exact tv147
  · exact tv148
  · exact tv149
  · exact tv150
  · exact tv151
  · exact tv152
  · exact tv153
  · exact tv154
  · exact tv155
  · exact tv156
  · exact tv157
  · exact tv158
  · exact tv159
  · exact tv160
  · exact tv161
  · exact tv162
  · exact tv163
  · exact tv164
  · exact tv165
  · exact tv166
  · exact tv167
  · exact tv168
  · exact tv169
  · exact tv170
  · exact tv171
  · exact tv172
  · exact tv173
  · exact tv174
  · exact tv175
  · exact tv176
  · exact tv177
  · exact tv178
  · exact tv179
  · exact tv180
  · exact tv181
  · exact tv182
  · exact tv183
  · exact tv184
  · exact tv185
  · exact tv186
  · exact tv187
  · exact tv188
  · exact tv189
  · exact tv190
  · exact tv191
  · exact tv192
  · exact tv193
  · exact tv194
  · exact tv195
  · exact tv196
  · exact tv197
  · exact tv198
  · exact tv199
  · exact tv200
  · exact tv201
  · exact tv202
  · exact tv203
  · exact tv204
  · exact tv205
  · exact tv206
  · exact tv207
  · exact tv208
  · exact tv209
  · exact tv210
  · exact tv211
  · exact tv212
  · exact tv213
  · exact tv214
  · exact tv215
  · exact tv216
  · exact tv217
  · exact tv218
  · exact tv219
  · exact tv220
  · exact tv221
  · exact tv222
  · exact tv223
  · exact tv224
  · exact tv225
  · exact tv226
  · exact tv227
  · exact tv228
  · exact tv229
  · exact tv230
  · exact tv231
  · exact tv232
  · exact tv233
  · exact tv234
  · exact tv235
  · exact tv236
  · exact tv237
  · exact tv238
  · exact tv239
  · exact tv240
  · exact tv241
  · exact tv242
  · exact tv243
  · exact tv244
  · exact tv245
  · exact tv246
  · exact tv247
  · exact tv248
  · exact tv249
  · exact tv250
  · exact tv251
  · exact tv252
  · exact tv253
  · exact tv254
  · exact tv255
  · exact tv256
  · exact tv257
  · exact tv258
  · exact tv259
  · exact tv260
  · exact tv261
  · exact tv262
  · exact tv263
  · exact tv264
  · exact tv265
  · exact tv266
  · exact tv267
  · exact tv268
  · exact tv269
  · exact tv270
  · exact tv271
  · exact tv272
  · exact tv273
  · exact tv274
  · exact tv275
  · exact tv276
  · exact tv277
  · exact tv278
  · exact tv279
  · exact tv280
  · exact tv281
  · exact tv282
  · exact tv283
  · exact tv284
  · exact tv285
  · exact tv286
  · exact tv287
  · exact tv288
  · exact tv289
  · exact tv290
  · exact tv291
  · exact tv292
  · exact tv293
  · exact tv294
  · exact tv295
  · exact tv296
  · exact tv297
  · exact tv298
  · exact tv299
  · exact tv300
  · exact tv301
  · exact tv302
  · exact tv303
  · exact tv304
  · exact tv305
  · exact tv306
  · exact tv307
  · exact tv308
  · exact tv309
  · exact tv310
  · exact tv311
  · exact tv312
  · exact tv313
  · exact tv314
  · exact tv315
  · exact tv316
  · exact tv317
  · exact tv318
  · exact tv319
  · exact tv320
  · exact tv321
  · exact tv322
  · exact tv323
  · exact tv324
  · exact tv325
  · exact tv326
  · exact tv327
  · exact tv328
  · exact tv329
  · exact tv330
  · exact tv331
  · exact tv332
  · exact tv333
  · exact tv334
  · exact tv335
  · exact tv336
  · exact tv337
  · exact tv338
  · exact tv339
  · exact tv340
  · exact tv341
  · exact tv342
  · exact tv343
  · exact tv344
  · exact tv345
  · exact tv346
  · exact tv347
  · exact tv348
  · exact tv349
  · exact tv350
  · exact tv351
  · exact tv352
  · exact tv353
  · exact tv354
  · exact tv355
  · exact tv356
  · exact tv357
  · exact tv358
  · exact tv359
  · exact tv360
  · exact tv361
  · exact tv362
  · exact tv363
  · exact tv364
  · exact tv365
  · exact tv366
  · exact tv367
  · exact tv368
  · exact tv369
  · exact tv370
  · exact tv371
  · exact tv372
  · exact tv373
  · exact tv374
  · exact tv375
  · exact tv376
  · exact tv377
  · exact tv378
  · exact tv379
  · exact tv380
  · exact tv381
  · exact tv382
  · exact tv383
  · exact tv384
  · exact tv385
  · exact tv386
  · exact tv387
  · exact tv388
  · exact tv389
  · exact tv390
  · exact tv391
  · exact tv392
  · exact tv393
  · exact tv394
  · exact tv395
  · exact tv396
  · exact tv397
  · exact tv398
  · exact tv399
  · exact tv400
  · exact tv401
  · exact tv402
  · exact tv403
  · exact tv404
  · exact tv405
  · exact tv406
  · exact tv407
  · exact tv408
  · exact tv409
  · exact tv410
  · exact tv411
  · exact tv412
  · exact tv413
  · exact tv414
  · exact tv415
  · exact tv416
  · exact tv417
  · exact tv418
  · exact tv419
  · exact tv420
  · exact tv421
  · exact tv422
  · exact tv423
  · exact tv424
  · exact tv425
  · exact tv426
  · exact tv427
  · exact tv428
  · exact tv429
  · exact tv430
  · exact tv431
  · exact tv432
  · exact tv433
  · exact tv434
  · exact tv435
  · exact tv436
  · exact tv437
  · exact tv438
  · exact tv439
  · exact tv440
  · exact tv441
  · exact tv442
  · exact tv443
  · exact tv444
  · exact tv445
  · exact tv446
  · exact tv447
  · exact tv448
  · exact tv449
  · exact tv450
  · exact tv451
  · exact tv452
  · exact tv453
  · exact tv454
  · exact tv455
  · exact tv456
  · exact tv457
  · exact tv458
  · exact tv459
  · exact tv460
  · exact tv461
  · exact tv462
  · exact tv463
  · exact tv464
  · exact tv465
  · exact tv466
  · exact tv467
  · exact tv468
  · exact tv469
  · exact tv470
  · exact tv471
  · exact tv472
  · exact tv473
  · exact tv474
  · exact tv475
  · exact tv476
  · exact tv477
  · exact tv478
  · exact tv479
  · exact tv480
  · exact tv481
  · exact tv482
  · exact tv483
  · exact tv484
  · exact tv485
  · exact tv486
  · exact tv487
  · exact tv488
  · exact tv489
  · exact tv490
  · exact tv491
  · exact tv492
  · exact tv493
  · exact tv494
  · exact tv495
  · exact tv496
  · exact tv497
  · exact tv498
  · exact tv499
  · exact tv500
  · exact tv501
  · exact tv502
  · exact tv503
  · exact tv504
  · exact tv505
  · exact tv506
  · exact tv507
  · exact tv508
  · exact tv509
  · exact tv510
  · exact tv511
end EHP.TrigTable
end
section
namespace EHP
instance : Std.Symm GridRectangle.separated where
  symm r s h := by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
theorem rectangleList_valid (rs : List GridRectangle) (hv : ∀ r ∈ rs, r.valid) :
    ∀ r ∈ rs.toFinset, r.valid := by
  intro r hr
  exact hv r (List.mem_toFinset.mp hr)
theorem rectangleList_separated (rs : List GridRectangle) (hp : rs.Pairwise GridRectangle.separated) :
    ∀ r ∈ rs.toFinset, ∀ s ∈ rs.toFinset, r ≠ s → r.separated s := by
  intro r hr s hs hne
  exact hp.forall (List.mem_toFinset.mp hr) (List.mem_toFinset.mp hs) hne
theorem rectangleList_checked (T : ℕ → Inclusion.DInterval Dyadic × Inclusion.DInterval Dyadic)
    (a : QuarticInput) (rs : List GridRectangle)
    (hc : ∀ r ∈ rs, qD T a r = true) :
    ∀ r ∈ rs.toFinset, qD                    T a r = true := by
  intro r hr
  exact hc r (List.mem_toFinset.mp hr)
theorem rectangleList_sum (rs : List GridRectangle) (hn : rs.Nodup) :
    ∑ r ∈ rs.toFinset, r.areaUnits = (rs.map GridRectangle.areaUnits).sum :=
  List.sum_toFinset _ hn
end EHP
end
section
open Inclusion
namespace EHP.QuarticCertificates.S0P048To064
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def zl : ComplexDyadicInterval := qq 0 (qx 48 64) 60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input : QuarticInput where
  E := ⟨(.Icc (dP 15731793 24) (dP 17892109 24)), (.singleton 0)⟩
  J := ⟨(.Icc (dP (-70371715) 24) (dP (-56303586) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (dP (-1415921) 24) (dP 6861164 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (dP (-65986720) 24) (dP (-60045111) 24)), (.singleton 0)⟩
  F := (2062085 / 524288)
  G := (201051 / 524288)
  gamma := (10003945 / 16777216)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem input_checked : qt                zl           60 input = true := by decide +kernel
end EHP.QuarticCertificates.S0P048To064
end
section
open Inclusion
namespace EHP.QuarticCertificates.S0P048To064
def rc000 : GridRectangle := ⟨112, 120, 64, 80⟩
theorem ck000 : qD                    TrigTable.entry input rc000 = true := by decide +kernel
def rc001 : GridRectangle := ⟨120, 128, 64, 80⟩
theorem ck001 : qD                    TrigTable.entry input rc001 = true := by decide +kernel
def rc002 : GridRectangle := ⟨112, 120, 176, 192⟩
theorem ck002 : qD                    TrigTable.entry input rc002 = true := by decide +kernel
def rc003 : GridRectangle := ⟨120, 128, 176, 192⟩
theorem ck003 : qD                    TrigTable.entry input rc003 = true := by decide +kernel
def rc004 : GridRectangle := ⟨128, 136, 64, 80⟩
theorem ck004 : qD                    TrigTable.entry input rc004 = true := by decide +kernel
def rc005 : GridRectangle := ⟨136, 144, 64, 80⟩
theorem ck005 : qD                    TrigTable.entry input rc005 = true := by decide +kernel
def rc006 : GridRectangle := ⟨128, 136, 176, 192⟩
theorem ck006 : qD                    TrigTable.entry input rc006 = true := by decide +kernel
def rc007 : GridRectangle := ⟨136, 144, 176, 192⟩
theorem ck007 : qD                    TrigTable.entry input rc007 = true := by decide +kernel
def rc008 : GridRectangle := ⟨112, 120, 56, 64⟩
theorem ck008 : qD                    TrigTable.entry input rc008 = true := by decide +kernel
def rc009 : GridRectangle := ⟨120, 128, 56, 64⟩
theorem ck009 : qD                    TrigTable.entry input rc009 = true := by decide +kernel
def rc010 : GridRectangle := ⟨72, 80, 120, 128⟩
theorem ck010 : qD                    TrigTable.entry input rc010 = true := by decide +kernel
def rc011 : GridRectangle := ⟨80, 88, 120, 128⟩
theorem ck011 : qD                    TrigTable.entry input rc011 = true := by decide +kernel
def rc012 : GridRectangle := ⟨88, 96, 120, 128⟩
theorem ck012 : qD                    TrigTable.entry input rc012 = true := by decide +kernel
def rc013 : GridRectangle := ⟨104, 112, 64, 72⟩
theorem ck013 : qD                    TrigTable.entry input rc013 = true := by decide +kernel
def rc014 : GridRectangle := ⟨104, 112, 72, 80⟩
theorem ck014 : qD                    TrigTable.entry input rc014 = true := by decide +kernel
def rc015 : GridRectangle := ⟨112, 120, 80, 88⟩
theorem ck015 : qD                    TrigTable.entry input rc015 = true := by decide +kernel
def rc016 : GridRectangle := ⟨120, 128, 80, 88⟩
theorem ck016 : qD                    TrigTable.entry input rc016 = true := by decide +kernel
def rc017 : GridRectangle := ⟨120, 128, 88, 96⟩
theorem ck017 : qD                    TrigTable.entry input rc017 = true := by decide +kernel
def rc018 : GridRectangle := ⟨72, 80, 128, 136⟩
theorem ck018 : qD                    TrigTable.entry input rc018 = true := by decide +kernel
def rc019 : GridRectangle := ⟨80, 88, 128, 136⟩
theorem ck019 : qD                    TrigTable.entry input rc019 = true := by decide +kernel
def rc020 : GridRectangle := ⟨80, 88, 136, 144⟩
theorem ck020 : qD                    TrigTable.entry input rc020 = true := by decide +kernel
def rc021 : GridRectangle := ⟨88, 96, 128, 136⟩
theorem ck021 : qD                    TrigTable.entry input rc021 = true := by decide +kernel
def rc022 : GridRectangle := ⟨104, 112, 168, 176⟩
theorem ck022 : qD                    TrigTable.entry input rc022 = true := by decide +kernel
def rc023 : GridRectangle := ⟨104, 112, 176, 184⟩
theorem ck023 : qD                    TrigTable.entry input rc023 = true := by decide +kernel
def rc024 : GridRectangle := ⟨104, 112, 184, 192⟩
theorem ck024 : qD                    TrigTable.entry input rc024 = true := by decide +kernel
def rc025 : GridRectangle := ⟨112, 120, 160, 168⟩
theorem ck025 : qD                    TrigTable.entry input rc025 = true := by decide +kernel
def rc026 : GridRectangle := ⟨112, 120, 168, 176⟩
theorem ck026 : qD                    TrigTable.entry input rc026 = true := by decide +kernel
def rc027 : GridRectangle := ⟨120, 128, 160, 168⟩
theorem ck027 : qD                    TrigTable.entry input rc027 = true := by decide +kernel
def rc028 : GridRectangle := ⟨120, 128, 168, 176⟩
theorem ck028 : qD                    TrigTable.entry input rc028 = true := by decide +kernel
def rc029 : GridRectangle := ⟨112, 120, 192, 200⟩
theorem ck029 : qD                    TrigTable.entry input rc029 = true := by decide +kernel
def rc030 : GridRectangle := ⟨120, 128, 192, 200⟩
theorem ck030 : qD                    TrigTable.entry input rc030 = true := by decide +kernel
def rc031 : GridRectangle := ⟨128, 136, 56, 64⟩
theorem ck031 : qD                    TrigTable.entry input rc031 = true := by decide +kernel
def rc032 : GridRectangle := ⟨136, 144, 56, 64⟩
theorem ck032 : qD                    TrigTable.entry input rc032 = true := by decide +kernel
def rc033 : GridRectangle := ⟨128, 136, 80, 88⟩
theorem ck033 : qD                    TrigTable.entry input rc033 = true := by decide +kernel
def rc034 : GridRectangle := ⟨128, 136, 88, 96⟩
theorem ck034 : qD                    TrigTable.entry input rc034 = true := by decide +kernel
def rc035 : GridRectangle := ⟨136, 144, 80, 88⟩
theorem ck035 : qD                    TrigTable.entry input rc035 = true := by decide +kernel
def rc036 : GridRectangle := ⟨144, 152, 64, 72⟩
theorem ck036 : qD                    TrigTable.entry input rc036 = true := by decide +kernel
def rc037 : GridRectangle := ⟨144, 152, 72, 80⟩
theorem ck037 : qD                    TrigTable.entry input rc037 = true := by decide +kernel
def rc038 : GridRectangle := ⟨160, 168, 120, 128⟩
theorem ck038 : qD                    TrigTable.entry input rc038 = true := by decide +kernel
def rc039 : GridRectangle := ⟨168, 176, 120, 128⟩
theorem ck039 : qD                    TrigTable.entry input rc039 = true := by decide +kernel
def rc040 : GridRectangle := ⟨176, 184, 120, 128⟩
theorem ck040 : qD                    TrigTable.entry input rc040 = true := by decide +kernel
def rc041 : GridRectangle := ⟨128, 136, 160, 168⟩
theorem ck041 : qD                    TrigTable.entry input rc041 = true := by decide +kernel
def rc042 : GridRectangle := ⟨128, 136, 168, 176⟩
theorem ck042 : qD                    TrigTable.entry input rc042 = true := by decide +kernel
def rc043 : GridRectangle := ⟨136, 144, 160, 168⟩
theorem ck043 : qD                    TrigTable.entry input rc043 = true := by decide +kernel
def rc044 : GridRectangle := ⟨136, 144, 168, 176⟩
theorem ck044 : qD                    TrigTable.entry input rc044 = true := by decide +kernel
def rc045 : GridRectangle := ⟨144, 152, 168, 176⟩
theorem ck045 : qD                    TrigTable.entry input rc045 = true := by decide +kernel
def rc046 : GridRectangle := ⟨144, 152, 176, 184⟩
theorem ck046 : qD                    TrigTable.entry input rc046 = true := by decide +kernel
def rc047 : GridRectangle := ⟨144, 152, 184, 192⟩
theorem ck047 : qD                    TrigTable.entry input rc047 = true := by decide +kernel
def rc048 : GridRectangle := ⟨160, 168, 128, 136⟩
theorem ck048 : qD                    TrigTable.entry input rc048 = true := by decide +kernel
def rc049 : GridRectangle := ⟨168, 176, 128, 136⟩
theorem ck049 : qD                    TrigTable.entry input rc049 = true := by decide +kernel
def rc050 : GridRectangle := ⟨168, 176, 136, 144⟩
theorem ck050 : qD                    TrigTable.entry input rc050 = true := by decide +kernel
def rc051 : GridRectangle := ⟨176, 184, 128, 136⟩
theorem ck051 : qD                    TrigTable.entry input rc051 = true := by decide +kernel
def rc052 : GridRectangle := ⟨128, 136, 192, 200⟩
theorem ck052 : qD                    TrigTable.entry input rc052 = true := by decide +kernel
def rc053 : GridRectangle := ⟨136, 144, 192, 200⟩
theorem ck053 : qD                    TrigTable.entry input rc053 = true := by decide +kernel
def rc054 : GridRectangle := ⟨68, 72, 120, 128⟩
theorem ck054 : qD                    TrigTable.entry input rc054 = true := by decide +kernel
def rc055 : GridRectangle := ⟨76, 80, 112, 120⟩
theorem ck055 : qD                    TrigTable.entry input rc055 = true := by decide +kernel
def rc056 : GridRectangle := ⟨80, 84, 112, 120⟩
theorem ck056 : qD                    TrigTable.entry input rc056 = true := by decide +kernel
def rc057 : GridRectangle := ⟨84, 88, 112, 120⟩
theorem ck057 : qD                    TrigTable.entry input rc057 = true := by decide +kernel
def rc058 : GridRectangle := ⟨88, 92, 112, 120⟩
theorem ck058 : qD                    TrigTable.entry input rc058 = true := by decide +kernel
def rc059 : GridRectangle := ⟨92, 96, 112, 120⟩
theorem ck059 : qD                    TrigTable.entry input rc059 = true := by decide +kernel
def rc060 : GridRectangle := ⟨100, 104, 72, 80⟩
theorem ck060 : qD                    TrigTable.entry input rc060 = true := by decide +kernel
def rc061 : GridRectangle := ⟨100, 104, 80, 88⟩
theorem ck061 : qD                    TrigTable.entry input rc061 = true := by decide +kernel
def rc062 : GridRectangle := ⟨104, 108, 80, 88⟩
theorem ck062 : qD                    TrigTable.entry input rc062 = true := by decide +kernel
def rc063 : GridRectangle := ⟨108, 112, 80, 88⟩
theorem ck063 : qD                    TrigTable.entry input rc063 = true := by decide +kernel
end EHP.QuarticCertificates.S0P048To064
end
section
open Inclusion
namespace EHP.QuarticCertificates.S0P048To064
def rc064 : GridRectangle := ⟨108, 112, 88, 96⟩
theorem ck064 : qD                    TrigTable.entry input rc064 = true := by decide +kernel
def rc065 : GridRectangle := ⟨112, 116, 88, 96⟩
theorem ck065 : qD                    TrigTable.entry input rc065 = true := by decide +kernel
def rc066 : GridRectangle := ⟨116, 120, 88, 96⟩
theorem ck066 : qD                    TrigTable.entry input rc066 = true := by decide +kernel
def rc067 : GridRectangle := ⟨96, 100, 120, 128⟩
theorem ck067 : qD                    TrigTable.entry input rc067 = true := by decide +kernel
def rc068 : GridRectangle := ⟨100, 104, 120, 128⟩
theorem ck068 : qD                    TrigTable.entry input rc068 = true := by decide +kernel
def rc069 : GridRectangle := ⟨68, 72, 128, 136⟩
theorem ck069 : qD                    TrigTable.entry input rc069 = true := by decide +kernel
def rc070 : GridRectangle := ⟨76, 80, 136, 144⟩
theorem ck070 : qD                    TrigTable.entry input rc070 = true := by decide +kernel
def rc071 : GridRectangle := ⟨88, 92, 136, 144⟩
theorem ck071 : qD                    TrigTable.entry input rc071 = true := by decide +kernel
def rc072 : GridRectangle := ⟨92, 96, 136, 144⟩
theorem ck072 : qD                    TrigTable.entry input rc072 = true := by decide +kernel
def rc073 : GridRectangle := ⟨88, 92, 144, 152⟩
theorem ck073 : qD                    TrigTable.entry input rc073 = true := by decide +kernel
def rc074 : GridRectangle := ⟨92, 96, 144, 152⟩
theorem ck074 : qD                    TrigTable.entry input rc074 = true := by decide +kernel
def rc075 : GridRectangle := ⟨96, 100, 128, 136⟩
theorem ck075 : qD                    TrigTable.entry input rc075 = true := by decide +kernel
def rc076 : GridRectangle := ⟨100, 104, 128, 136⟩
theorem ck076 : qD                    TrigTable.entry input rc076 = true := by decide +kernel
def rc077 : GridRectangle := ⟨96, 100, 136, 144⟩
theorem ck077 : qD                    TrigTable.entry input rc077 = true := by decide +kernel
def rc078 : GridRectangle := ⟨120, 124, 152, 160⟩
theorem ck078 : qD                    TrigTable.entry input rc078 = true := by decide +kernel
def rc079 : GridRectangle := ⟨124, 128, 152, 160⟩
theorem ck079 : qD                    TrigTable.entry input rc079 = true := by decide +kernel
def rc080 : GridRectangle := ⟨100, 104, 160, 168⟩
theorem ck080 : qD                    TrigTable.entry input rc080 = true := by decide +kernel
def rc081 : GridRectangle := ⟨96, 100, 168, 176⟩
theorem ck081 : qD                    TrigTable.entry input rc081 = true := by decide +kernel
def rc082 : GridRectangle := ⟨100, 104, 168, 176⟩
theorem ck082 : qD                    TrigTable.entry input rc082 = true := by decide +kernel
def rc083 : GridRectangle := ⟨104, 108, 160, 168⟩
theorem ck083 : qD                    TrigTable.entry input rc083 = true := by decide +kernel
def rc084 : GridRectangle := ⟨108, 112, 160, 168⟩
theorem ck084 : qD                    TrigTable.entry input rc084 = true := by decide +kernel
def rc085 : GridRectangle := ⟨96, 100, 176, 184⟩
theorem ck085 : qD                    TrigTable.entry input rc085 = true := by decide +kernel
def rc086 : GridRectangle := ⟨100, 104, 176, 184⟩
theorem ck086 : qD                    TrigTable.entry input rc086 = true := by decide +kernel
def rc087 : GridRectangle := ⟨100, 104, 184, 192⟩
theorem ck087 : qD                    TrigTable.entry input rc087 = true := by decide +kernel
def rc088 : GridRectangle := ⟨108, 112, 192, 200⟩
theorem ck088 : qD                    TrigTable.entry input rc088 = true := by decide +kernel
def rc089 : GridRectangle := ⟨136, 140, 88, 96⟩
theorem ck089 : qD                    TrigTable.entry input rc089 = true := by decide +kernel
def rc090 : GridRectangle := ⟨140, 144, 88, 96⟩
theorem ck090 : qD                    TrigTable.entry input rc090 = true := by decide +kernel
def rc091 : GridRectangle := ⟨152, 156, 72, 80⟩
theorem ck091 : qD                    TrigTable.entry input rc091 = true := by decide +kernel
def rc092 : GridRectangle := ⟨144, 148, 80, 88⟩
theorem ck092 : qD                    TrigTable.entry input rc092 = true := by decide +kernel
def rc093 : GridRectangle := ⟨148, 152, 80, 88⟩
theorem ck093 : qD                    TrigTable.entry input rc093 = true := by decide +kernel
def rc094 : GridRectangle := ⟨144, 148, 88, 96⟩
theorem ck094 : qD                    TrigTable.entry input rc094 = true := by decide +kernel
def rc095 : GridRectangle := ⟨152, 156, 80, 88⟩
theorem ck095 : qD                    TrigTable.entry input rc095 = true := by decide +kernel
def rc096 : GridRectangle := ⟨152, 156, 120, 128⟩
theorem ck096 : qD                    TrigTable.entry input rc096 = true := by decide +kernel
def rc097 : GridRectangle := ⟨156, 160, 120, 128⟩
theorem ck097 : qD                    TrigTable.entry input rc097 = true := by decide +kernel
def rc098 : GridRectangle := ⟨160, 164, 112, 120⟩
theorem ck098 : qD                    TrigTable.entry input rc098 = true := by decide +kernel
def rc099 : GridRectangle := ⟨164, 168, 112, 120⟩
theorem ck099 : qD                    TrigTable.entry input rc099 = true := by decide +kernel
def rc100 : GridRectangle := ⟨168, 172, 112, 120⟩
theorem ck100 : qD                    TrigTable.entry input rc100 = true := by decide +kernel
def rc101 : GridRectangle := ⟨172, 176, 112, 120⟩
theorem ck101 : qD                    TrigTable.entry input rc101 = true := by decide +kernel
def rc102 : GridRectangle := ⟨176, 180, 112, 120⟩
theorem ck102 : qD                    TrigTable.entry input rc102 = true := by decide +kernel
def rc103 : GridRectangle := ⟨184, 188, 120, 128⟩
theorem ck103 : qD                    TrigTable.entry input rc103 = true := by decide +kernel
def rc104 : GridRectangle := ⟨128, 132, 152, 160⟩
theorem ck104 : qD                    TrigTable.entry input rc104 = true := by decide +kernel
def rc105 : GridRectangle := ⟨132, 136, 152, 160⟩
theorem ck105 : qD                    TrigTable.entry input rc105 = true := by decide +kernel
def rc106 : GridRectangle := ⟨152, 156, 128, 136⟩
theorem ck106 : qD                    TrigTable.entry input rc106 = true := by decide +kernel
def rc107 : GridRectangle := ⟨156, 160, 128, 136⟩
theorem ck107 : qD                    TrigTable.entry input rc107 = true := by decide +kernel
def rc108 : GridRectangle := ⟨156, 160, 136, 144⟩
theorem ck108 : qD                    TrigTable.entry input rc108 = true := by decide +kernel
def rc109 : GridRectangle := ⟨144, 148, 160, 168⟩
theorem ck109 : qD                    TrigTable.entry input rc109 = true := by decide +kernel
def rc110 : GridRectangle := ⟨148, 152, 160, 168⟩
theorem ck110 : qD                    TrigTable.entry input rc110 = true := by decide +kernel
def rc111 : GridRectangle := ⟨152, 156, 160, 168⟩
theorem ck111 : qD                    TrigTable.entry input rc111 = true := by decide +kernel
def rc112 : GridRectangle := ⟨152, 156, 168, 176⟩
theorem ck112 : qD                    TrigTable.entry input rc112 = true := by decide +kernel
def rc113 : GridRectangle := ⟨156, 160, 168, 176⟩
theorem ck113 : qD                    TrigTable.entry input rc113 = true := by decide +kernel
def rc114 : GridRectangle := ⟨152, 156, 176, 184⟩
theorem ck114 : qD                    TrigTable.entry input rc114 = true := by decide +kernel
def rc115 : GridRectangle := ⟨156, 160, 176, 184⟩
theorem ck115 : qD                    TrigTable.entry input rc115 = true := by decide +kernel
def rc116 : GridRectangle := ⟨152, 156, 184, 192⟩
theorem ck116 : qD                    TrigTable.entry input rc116 = true := by decide +kernel
def rc117 : GridRectangle := ⟨160, 164, 136, 144⟩
theorem ck117 : qD                    TrigTable.entry input rc117 = true := by decide +kernel
def rc118 : GridRectangle := ⟨164, 168, 136, 144⟩
theorem ck118 : qD                    TrigTable.entry input rc118 = true := by decide +kernel
def rc119 : GridRectangle := ⟨160, 164, 144, 152⟩
theorem ck119 : qD                    TrigTable.entry input rc119 = true := by decide +kernel
def rc120 : GridRectangle := ⟨164, 168, 144, 152⟩
theorem ck120 : qD                    TrigTable.entry input rc120 = true := by decide +kernel
def rc121 : GridRectangle := ⟨176, 180, 136, 144⟩
theorem ck121 : qD                    TrigTable.entry input rc121 = true := by decide +kernel
def rc122 : GridRectangle := ⟨184, 188, 128, 136⟩
theorem ck122 : qD                    TrigTable.entry input rc122 = true := by decide +kernel
def rc123 : GridRectangle := ⟨144, 148, 192, 200⟩
theorem ck123 : qD                    TrigTable.entry input rc123 = true := by decide +kernel
def rc124 : GridRectangle := ⟨108, 112, 60, 64⟩
theorem ck124 : qD                    TrigTable.entry input rc124 = true := by decide +kernel
def rc125 : GridRectangle := ⟨120, 124, 52, 56⟩
theorem ck125 : qD                    TrigTable.entry input rc125 = true := by decide +kernel
def rc126 : GridRectangle := ⟨124, 128, 52, 56⟩
theorem ck126 : qD                    TrigTable.entry input rc126 = true := by decide +kernel
def rc127 : GridRectangle := ⟨72, 76, 116, 120⟩
theorem ck127 : qD                    TrigTable.entry input rc127 = true := by decide +kernel
end EHP.QuarticCertificates.S0P048To064
end
section
open Inclusion
namespace EHP.QuarticCertificates.S0P048To064
def rc128 : GridRectangle := ⟨84, 88, 108, 112⟩
theorem ck128 : qD                    TrigTable.entry input rc128 = true := by decide +kernel
def rc129 : GridRectangle := ⟨88, 92, 108, 112⟩
theorem ck129 : qD                    TrigTable.entry input rc129 = true := by decide +kernel
def rc130 : GridRectangle := ⟨100, 104, 68, 72⟩
theorem ck130 : qD                    TrigTable.entry input rc130 = true := by decide +kernel
def rc131 : GridRectangle := ⟨96, 100, 76, 80⟩
theorem ck131 : qD                    TrigTable.entry input rc131 = true := by decide +kernel
def rc132 : GridRectangle := ⟨96, 100, 80, 84⟩
theorem ck132 : qD                    TrigTable.entry input rc132 = true := by decide +kernel
def rc133 : GridRectangle := ⟨100, 104, 88, 92⟩
theorem ck133 : qD                    TrigTable.entry input rc133 = true := by decide +kernel
def rc134 : GridRectangle := ⟨104, 108, 88, 92⟩
theorem ck134 : qD                    TrigTable.entry input rc134 = true := by decide +kernel
def rc135 : GridRectangle := ⟨104, 108, 92, 96⟩
theorem ck135 : qD                    TrigTable.entry input rc135 = true := by decide +kernel
def rc136 : GridRectangle := ⟨108, 112, 96, 100⟩
theorem ck136 : qD                    TrigTable.entry input rc136 = true := by decide +kernel
def rc137 : GridRectangle := ⟨96, 100, 112, 116⟩
theorem ck137 : qD                    TrigTable.entry input rc137 = true := by decide +kernel
def rc138 : GridRectangle := ⟨96, 100, 116, 120⟩
theorem ck138 : qD                    TrigTable.entry input rc138 = true := by decide +kernel
def rc139 : GridRectangle := ⟨104, 108, 124, 128⟩
theorem ck139 : qD                    TrigTable.entry input rc139 = true := by decide +kernel
def rc140 : GridRectangle := ⟨112, 116, 96, 100⟩
theorem ck140 : qD                    TrigTable.entry input rc140 = true := by decide +kernel
def rc141 : GridRectangle := ⟨116, 120, 96, 100⟩
theorem ck141 : qD                    TrigTable.entry input rc141 = true := by decide +kernel
def rc142 : GridRectangle := ⟨116, 120, 100, 104⟩
theorem ck142 : qD                    TrigTable.entry input rc142 = true := by decide +kernel
def rc143 : GridRectangle := ⟨120, 124, 96, 100⟩
theorem ck143 : qD                    TrigTable.entry input rc143 = true := by decide +kernel
def rc144 : GridRectangle := ⟨120, 124, 100, 104⟩
theorem ck144 : qD                    TrigTable.entry input rc144 = true := by decide +kernel
def rc145 : GridRectangle := ⟨124, 128, 96, 100⟩
theorem ck145 : qD                    TrigTable.entry input rc145 = true := by decide +kernel
def rc146 : GridRectangle := ⟨124, 128, 100, 104⟩
theorem ck146 : qD                    TrigTable.entry input rc146 = true := by decide +kernel
def rc147 : GridRectangle := ⟨72, 76, 136, 140⟩
theorem ck147 : qD                    TrigTable.entry input rc147 = true := by decide +kernel
def rc148 : GridRectangle := ⟨80, 84, 144, 148⟩
theorem ck148 : qD                    TrigTable.entry input rc148 = true := by decide +kernel
def rc149 : GridRectangle := ⟨84, 88, 144, 148⟩
theorem ck149 : qD                    TrigTable.entry input rc149 = true := by decide +kernel
def rc150 : GridRectangle := ⟨84, 88, 148, 152⟩
theorem ck150 : qD                    TrigTable.entry input rc150 = true := by decide +kernel
def rc151 : GridRectangle := ⟨92, 96, 152, 156⟩
theorem ck151 : qD                    TrigTable.entry input rc151 = true := by decide +kernel
def rc152 : GridRectangle := ⟨100, 104, 136, 140⟩
theorem ck152 : qD                    TrigTable.entry input rc152 = true := by decide +kernel
def rc153 : GridRectangle := ⟨100, 104, 140, 144⟩
theorem ck153 : qD                    TrigTable.entry input rc153 = true := by decide +kernel
def rc154 : GridRectangle := ⟨104, 108, 128, 132⟩
theorem ck154 : qD                    TrigTable.entry input rc154 = true := by decide +kernel
def rc155 : GridRectangle := ⟨104, 108, 132, 136⟩
theorem ck155 : qD                    TrigTable.entry input rc155 = true := by decide +kernel
def rc156 : GridRectangle := ⟨96, 100, 144, 148⟩
theorem ck156 : qD                    TrigTable.entry input rc156 = true := by decide +kernel
def rc157 : GridRectangle := ⟨96, 100, 148, 152⟩
theorem ck157 : qD                    TrigTable.entry input rc157 = true := by decide +kernel
def rc158 : GridRectangle := ⟨100, 104, 144, 148⟩
theorem ck158 : qD                    TrigTable.entry input rc158 = true := by decide +kernel
def rc159 : GridRectangle := ⟨100, 104, 148, 152⟩
theorem ck159 : qD                    TrigTable.entry input rc159 = true := by decide +kernel
def rc160 : GridRectangle := ⟨96, 100, 152, 156⟩
theorem ck160 : qD                    TrigTable.entry input rc160 = true := by decide +kernel
def rc161 : GridRectangle := ⟨96, 100, 156, 160⟩
theorem ck161 : qD                    TrigTable.entry input rc161 = true := by decide +kernel
def rc162 : GridRectangle := ⟨100, 104, 152, 156⟩
theorem ck162 : qD                    TrigTable.entry input rc162 = true := by decide +kernel
def rc163 : GridRectangle := ⟨100, 104, 156, 160⟩
theorem ck163 : qD                    TrigTable.entry input rc163 = true := by decide +kernel
def rc164 : GridRectangle := ⟨104, 108, 152, 156⟩
theorem ck164 : qD                    TrigTable.entry input rc164 = true := by decide +kernel
def rc165 : GridRectangle := ⟨104, 108, 156, 160⟩
theorem ck165 : qD                    TrigTable.entry input rc165 = true := by decide +kernel
def rc166 : GridRectangle := ⟨108, 112, 152, 156⟩
theorem ck166 : qD                    TrigTable.entry input rc166 = true := by decide +kernel
def rc167 : GridRectangle := ⟨108, 112, 156, 160⟩
theorem ck167 : qD                    TrigTable.entry input rc167 = true := by decide +kernel
def rc168 : GridRectangle := ⟨112, 116, 152, 156⟩
theorem ck168 : qD                    TrigTable.entry input rc168 = true := by decide +kernel
def rc169 : GridRectangle := ⟨112, 116, 156, 160⟩
theorem ck169 : qD                    TrigTable.entry input rc169 = true := by decide +kernel
def rc170 : GridRectangle := ⟨116, 120, 152, 156⟩
theorem ck170 : qD                    TrigTable.entry input rc170 = true := by decide +kernel
def rc171 : GridRectangle := ⟨116, 120, 156, 160⟩
theorem ck171 : qD                    TrigTable.entry input rc171 = true := by decide +kernel
def rc172 : GridRectangle := ⟨120, 124, 148, 152⟩
theorem ck172 : qD                    TrigTable.entry input rc172 = true := by decide +kernel
def rc173 : GridRectangle := ⟨124, 128, 148, 152⟩
theorem ck173 : qD                    TrigTable.entry input rc173 = true := by decide +kernel
def rc174 : GridRectangle := ⟨96, 100, 160, 164⟩
theorem ck174 : qD                    TrigTable.entry input rc174 = true := by decide +kernel
def rc175 : GridRectangle := ⟨96, 100, 164, 168⟩
theorem ck175 : qD                    TrigTable.entry input rc175 = true := by decide +kernel
def rc176 : GridRectangle := ⟨104, 108, 192, 196⟩
theorem ck176 : qD                    TrigTable.entry input rc176 = true := by decide +kernel
def rc177 : GridRectangle := ⟨116, 120, 200, 204⟩
theorem ck177 : qD                    TrigTable.entry input rc177 = true := by decide +kernel
def rc178 : GridRectangle := ⟨120, 124, 200, 204⟩
theorem ck178 : qD                    TrigTable.entry input rc178 = true := by decide +kernel
def rc179 : GridRectangle := ⟨124, 128, 200, 204⟩
theorem ck179 : qD                    TrigTable.entry input rc179 = true := by decide +kernel
def rc180 : GridRectangle := ⟨128, 132, 52, 56⟩
theorem ck180 : qD                    TrigTable.entry input rc180 = true := by decide +kernel
def rc181 : GridRectangle := ⟨132, 136, 52, 56⟩
theorem ck181 : qD                    TrigTable.entry input rc181 = true := by decide +kernel
def rc182 : GridRectangle := ⟨144, 148, 60, 64⟩
theorem ck182 : qD                    TrigTable.entry input rc182 = true := by decide +kernel
def rc183 : GridRectangle := ⟨152, 156, 68, 72⟩
theorem ck183 : qD                    TrigTable.entry input rc183 = true := by decide +kernel
def rc184 : GridRectangle := ⟨156, 160, 76, 80⟩
theorem ck184 : qD                    TrigTable.entry input rc184 = true := by decide +kernel
def rc185 : GridRectangle := ⟨148, 152, 88, 92⟩
theorem ck185 : qD                    TrigTable.entry input rc185 = true := by decide +kernel
def rc186 : GridRectangle := ⟨148, 152, 92, 96⟩
theorem ck186 : qD                    TrigTable.entry input rc186 = true := by decide +kernel
def rc187 : GridRectangle := ⟨156, 160, 80, 84⟩
theorem ck187 : qD                    TrigTable.entry input rc187 = true := by decide +kernel
def rc188 : GridRectangle := ⟨152, 156, 88, 92⟩
theorem ck188 : qD                    TrigTable.entry input rc188 = true := by decide +kernel
def rc189 : GridRectangle := ⟨128, 132, 96, 100⟩
theorem ck189 : qD                    TrigTable.entry input rc189 = true := by decide +kernel
def rc190 : GridRectangle := ⟨128, 132, 100, 104⟩
theorem ck190 : qD                    TrigTable.entry input rc190 = true := by decide +kernel
def rc191 : GridRectangle := ⟨132, 136, 96, 100⟩
theorem ck191 : qD                    TrigTable.entry input rc191 = true := by decide +kernel
end EHP.QuarticCertificates.S0P048To064
end
section
open Inclusion
namespace EHP.QuarticCertificates.S0P048To064
def rc192 : GridRectangle := ⟨132, 136, 100, 104⟩
theorem ck192 : qD                    TrigTable.entry input rc192 = true := by decide +kernel
def rc193 : GridRectangle := ⟨136, 140, 96, 100⟩
theorem ck193 : qD                    TrigTable.entry input rc193 = true := by decide +kernel
def rc194 : GridRectangle := ⟨136, 140, 100, 104⟩
theorem ck194 : qD                    TrigTable.entry input rc194 = true := by decide +kernel
def rc195 : GridRectangle := ⟨140, 144, 96, 100⟩
theorem ck195 : qD                    TrigTable.entry input rc195 = true := by decide +kernel
def rc196 : GridRectangle := ⟨144, 148, 96, 100⟩
theorem ck196 : qD                    TrigTable.entry input rc196 = true := by decide +kernel
def rc197 : GridRectangle := ⟨148, 152, 124, 128⟩
theorem ck197 : qD                    TrigTable.entry input rc197 = true := by decide +kernel
def rc198 : GridRectangle := ⟨156, 160, 112, 116⟩
theorem ck198 : qD                    TrigTable.entry input rc198 = true := by decide +kernel
def rc199 : GridRectangle := ⟨156, 160, 116, 120⟩
theorem ck199 : qD                    TrigTable.entry input rc199 = true := by decide +kernel
def rc200 : GridRectangle := ⟨164, 168, 108, 112⟩
theorem ck200 : qD                    TrigTable.entry input rc200 = true := by decide +kernel
def rc201 : GridRectangle := ⟨168, 172, 108, 112⟩
theorem ck201 : qD                    TrigTable.entry input rc201 = true := by decide +kernel
def rc202 : GridRectangle := ⟨180, 184, 116, 120⟩
theorem ck202 : qD                    TrigTable.entry input rc202 = true := by decide +kernel
def rc203 : GridRectangle := ⟨128, 132, 148, 152⟩
theorem ck203 : qD                    TrigTable.entry input rc203 = true := by decide +kernel
def rc204 : GridRectangle := ⟨132, 136, 148, 152⟩
theorem ck204 : qD                    TrigTable.entry input rc204 = true := by decide +kernel
def rc205 : GridRectangle := ⟨136, 140, 152, 156⟩
theorem ck205 : qD                    TrigTable.entry input rc205 = true := by decide +kernel
def rc206 : GridRectangle := ⟨136, 140, 156, 160⟩
theorem ck206 : qD                    TrigTable.entry input rc206 = true := by decide +kernel
def rc207 : GridRectangle := ⟨140, 144, 152, 156⟩
theorem ck207 : qD                    TrigTable.entry input rc207 = true := by decide +kernel
def rc208 : GridRectangle := ⟨140, 144, 156, 160⟩
theorem ck208 : qD                    TrigTable.entry input rc208 = true := by decide +kernel
def rc209 : GridRectangle := ⟨148, 152, 128, 132⟩
theorem ck209 : qD                    TrigTable.entry input rc209 = true := by decide +kernel
def rc210 : GridRectangle := ⟨148, 152, 132, 136⟩
theorem ck210 : qD                    TrigTable.entry input rc210 = true := by decide +kernel
def rc211 : GridRectangle := ⟨152, 156, 136, 140⟩
theorem ck211 : qD                    TrigTable.entry input rc211 = true := by decide +kernel
def rc212 : GridRectangle := ⟨152, 156, 140, 144⟩
theorem ck212 : qD                    TrigTable.entry input rc212 = true := by decide +kernel
def rc213 : GridRectangle := ⟨144, 148, 152, 156⟩
theorem ck213 : qD                    TrigTable.entry input rc213 = true := by decide +kernel
def rc214 : GridRectangle := ⟨144, 148, 156, 160⟩
theorem ck214 : qD                    TrigTable.entry input rc214 = true := by decide +kernel
def rc215 : GridRectangle := ⟨148, 152, 152, 156⟩
theorem ck215 : qD                    TrigTable.entry input rc215 = true := by decide +kernel
def rc216 : GridRectangle := ⟨148, 152, 156, 160⟩
theorem ck216 : qD                    TrigTable.entry input rc216 = true := by decide +kernel
def rc217 : GridRectangle := ⟨152, 156, 144, 148⟩
theorem ck217 : qD                    TrigTable.entry input rc217 = true := by decide +kernel
def rc218 : GridRectangle := ⟨152, 156, 148, 152⟩
theorem ck218 : qD                    TrigTable.entry input rc218 = true := by decide +kernel
def rc219 : GridRectangle := ⟨156, 160, 144, 148⟩
theorem ck219 : qD                    TrigTable.entry input rc219 = true := by decide +kernel
def rc220 : GridRectangle := ⟨156, 160, 148, 152⟩
theorem ck220 : qD                    TrigTable.entry input rc220 = true := by decide +kernel
def rc221 : GridRectangle := ⟨152, 156, 152, 156⟩
theorem ck221 : qD                    TrigTable.entry input rc221 = true := by decide +kernel
def rc222 : GridRectangle := ⟨152, 156, 156, 160⟩
theorem ck222 : qD                    TrigTable.entry input rc222 = true := by decide +kernel
def rc223 : GridRectangle := ⟨156, 160, 152, 156⟩
theorem ck223 : qD                    TrigTable.entry input rc223 = true := by decide +kernel
def rc224 : GridRectangle := ⟨156, 160, 156, 160⟩
theorem ck224 : qD                    TrigTable.entry input rc224 = true := by decide +kernel
def rc225 : GridRectangle := ⟨156, 160, 160, 164⟩
theorem ck225 : qD                    TrigTable.entry input rc225 = true := by decide +kernel
def rc226 : GridRectangle := ⟨156, 160, 164, 168⟩
theorem ck226 : qD                    TrigTable.entry input rc226 = true := by decide +kernel
def rc227 : GridRectangle := ⟨160, 164, 152, 156⟩
theorem ck227 : qD                    TrigTable.entry input rc227 = true := by decide +kernel
def rc228 : GridRectangle := ⟨168, 172, 144, 148⟩
theorem ck228 : qD                    TrigTable.entry input rc228 = true := by decide +kernel
def rc229 : GridRectangle := ⟨168, 172, 148, 152⟩
theorem ck229 : qD                    TrigTable.entry input rc229 = true := by decide +kernel
def rc230 : GridRectangle := ⟨172, 176, 144, 148⟩
theorem ck230 : qD                    TrigTable.entry input rc230 = true := by decide +kernel
def rc231 : GridRectangle := ⟨180, 184, 136, 140⟩
theorem ck231 : qD                    TrigTable.entry input rc231 = true := by decide +kernel
def rc232 : GridRectangle := ⟨128, 132, 200, 204⟩
theorem ck232 : qD                    TrigTable.entry input rc232 = true := by decide +kernel
def rc233 : GridRectangle := ⟨132, 136, 200, 204⟩
theorem ck233 : qD                    TrigTable.entry input rc233 = true := by decide +kernel
def rc234 : GridRectangle := ⟨136, 140, 200, 204⟩
theorem ck234 : qD                    TrigTable.entry input rc234 = true := by decide +kernel
def rc235 : GridRectangle := ⟨148, 152, 192, 196⟩
theorem ck235 : qD                    TrigTable.entry input rc235 = true := by decide +kernel
def rc236 : GridRectangle := ⟨106, 108, 60, 64⟩
theorem ck236 : qD                    TrigTable.entry input rc236 = true := by decide +kernel
def rc237 : GridRectangle := ⟨110, 112, 56, 60⟩
theorem ck237 : qD                    TrigTable.entry input rc237 = true := by decide +kernel
def rc238 : GridRectangle := ⟨118, 120, 52, 56⟩
theorem ck238 : qD                    TrigTable.entry input rc238 = true := by decide +kernel
def rc239 : GridRectangle := ⟨78, 80, 108, 112⟩
theorem ck239 : qD                    TrigTable.entry input rc239 = true := by decide +kernel
def rc240 : GridRectangle := ⟨70, 72, 116, 120⟩
theorem ck240 : qD                    TrigTable.entry input rc240 = true := by decide +kernel
def rc241 : GridRectangle := ⟨66, 68, 124, 128⟩
theorem ck241 : qD                    TrigTable.entry input rc241 = true := by decide +kernel
def rc242 : GridRectangle := ⟨72, 74, 112, 116⟩
theorem ck242 : qD                    TrigTable.entry input rc242 = true := by decide +kernel
def rc243 : GridRectangle := ⟨74, 76, 112, 116⟩
theorem ck243 : qD                    TrigTable.entry input rc243 = true := by decide +kernel
def rc244 : GridRectangle := ⟨80, 82, 108, 112⟩
theorem ck244 : qD                    TrigTable.entry input rc244 = true := by decide +kernel
def rc245 : GridRectangle := ⟨82, 84, 108, 112⟩
theorem ck245 : qD                    TrigTable.entry input rc245 = true := by decide +kernel
def rc246 : GridRectangle := ⟨92, 94, 108, 112⟩
theorem ck246 : qD                    TrigTable.entry input rc246 = true := by decide +kernel
def rc247 : GridRectangle := ⟨94, 96, 108, 112⟩
theorem ck247 : qD                    TrigTable.entry input rc247 = true := by decide +kernel
def rc248 : GridRectangle := ⟨102, 104, 64, 68⟩
theorem ck248 : qD                    TrigTable.entry input rc248 = true := by decide +kernel
def rc249 : GridRectangle := ⟨98, 100, 72, 76⟩
theorem ck249 : qD                    TrigTable.entry input rc249 = true := by decide +kernel
def rc250 : GridRectangle := ⟨96, 98, 84, 88⟩
theorem ck250 : qD                    TrigTable.entry input rc250 = true := by decide +kernel
def rc251 : GridRectangle := ⟨98, 100, 84, 88⟩
theorem ck251 : qD                    TrigTable.entry input rc251 = true := by decide +kernel
def rc252 : GridRectangle := ⟨98, 100, 88, 92⟩
theorem ck252 : qD                    TrigTable.entry input rc252 = true := by decide +kernel
def rc253 : GridRectangle := ⟨100, 102, 92, 96⟩
theorem ck253 : qD                    TrigTable.entry input rc253 = true := by decide +kernel
def rc254 : GridRectangle := ⟨102, 104, 92, 96⟩
theorem ck254 : qD                    TrigTable.entry input rc254 = true := by decide +kernel
def rc255 : GridRectangle := ⟨96, 98, 108, 112⟩
theorem ck255 : qD                    TrigTable.entry input rc255 = true := by decide +kernel
end EHP.QuarticCertificates.S0P048To064
end
section
open Inclusion
namespace EHP.QuarticCertificates.S0P048To064
def rc256 : GridRectangle := ⟨104, 106, 96, 100⟩
theorem ck256 : qD                    TrigTable.entry input rc256 = true := by decide +kernel
def rc257 : GridRectangle := ⟨106, 108, 96, 100⟩
theorem ck257 : qD                    TrigTable.entry input rc257 = true := by decide +kernel
def rc258 : GridRectangle := ⟨110, 112, 100, 104⟩
theorem ck258 : qD                    TrigTable.entry input rc258 = true := by decide +kernel
def rc259 : GridRectangle := ⟨100, 102, 112, 116⟩
theorem ck259 : qD                    TrigTable.entry input rc259 = true := by decide +kernel
def rc260 : GridRectangle := ⟨100, 102, 116, 120⟩
theorem ck260 : qD                    TrigTable.entry input rc260 = true := by decide +kernel
def rc261 : GridRectangle := ⟨102, 104, 116, 120⟩
theorem ck261 : qD                    TrigTable.entry input rc261 = true := by decide +kernel
def rc262 : GridRectangle := ⟨104, 106, 116, 120⟩
theorem ck262 : qD                    TrigTable.entry input rc262 = true := by decide +kernel
def rc263 : GridRectangle := ⟨104, 106, 120, 124⟩
theorem ck263 : qD                    TrigTable.entry input rc263 = true := by decide +kernel
def rc264 : GridRectangle := ⟨106, 108, 120, 124⟩
theorem ck264 : qD                    TrigTable.entry input rc264 = true := by decide +kernel
def rc265 : GridRectangle := ⟨108, 110, 120, 124⟩
theorem ck265 : qD                    TrigTable.entry input rc265 = true := by decide +kernel
def rc266 : GridRectangle := ⟨108, 110, 124, 128⟩
theorem ck266 : qD                    TrigTable.entry input rc266 = true := by decide +kernel
def rc267 : GridRectangle := ⟨110, 112, 124, 128⟩
theorem ck267 : qD                    TrigTable.entry input rc267 = true := by decide +kernel
def rc268 : GridRectangle := ⟨112, 114, 100, 104⟩
theorem ck268 : qD                    TrigTable.entry input rc268 = true := by decide +kernel
def rc269 : GridRectangle := ⟨114, 116, 100, 104⟩
theorem ck269 : qD                    TrigTable.entry input rc269 = true := by decide +kernel
def rc270 : GridRectangle := ⟨118, 120, 104, 108⟩
theorem ck270 : qD                    TrigTable.entry input rc270 = true := by decide +kernel
def rc271 : GridRectangle := ⟨120, 122, 104, 108⟩
theorem ck271 : qD                    TrigTable.entry input rc271 = true := by decide +kernel
def rc272 : GridRectangle := ⟨122, 124, 104, 108⟩
theorem ck272 : qD                    TrigTable.entry input rc272 = true := by decide +kernel
def rc273 : GridRectangle := ⟨124, 126, 104, 108⟩
theorem ck273 : qD                    TrigTable.entry input rc273 = true := by decide +kernel
def rc274 : GridRectangle := ⟨126, 128, 104, 108⟩
theorem ck274 : qD                    TrigTable.entry input rc274 = true := by decide +kernel
def rc275 : GridRectangle := ⟨126, 128, 108, 112⟩
theorem ck275 : qD                    TrigTable.entry input rc275 = true := by decide +kernel
def rc276 : GridRectangle := ⟨66, 68, 128, 132⟩
theorem ck276 : qD                    TrigTable.entry input rc276 = true := by decide +kernel
def rc277 : GridRectangle := ⟨66, 68, 132, 136⟩
theorem ck277 : qD                    TrigTable.entry input rc277 = true := by decide +kernel
def rc278 : GridRectangle := ⟨68, 70, 136, 140⟩
theorem ck278 : qD                    TrigTable.entry input rc278 = true := by decide +kernel
def rc279 : GridRectangle := ⟨70, 72, 136, 140⟩
theorem ck279 : qD                    TrigTable.entry input rc279 = true := by decide +kernel
def rc280 : GridRectangle := ⟨72, 74, 140, 144⟩
theorem ck280 : qD                    TrigTable.entry input rc280 = true := by decide +kernel
def rc281 : GridRectangle := ⟨74, 76, 140, 144⟩
theorem ck281 : qD                    TrigTable.entry input rc281 = true := by decide +kernel
def rc282 : GridRectangle := ⟨76, 78, 144, 148⟩
theorem ck282 : qD                    TrigTable.entry input rc282 = true := by decide +kernel
def rc283 : GridRectangle := ⟨78, 80, 144, 148⟩
theorem ck283 : qD                    TrigTable.entry input rc283 = true := by decide +kernel
def rc284 : GridRectangle := ⟨82, 84, 148, 152⟩
theorem ck284 : qD                    TrigTable.entry input rc284 = true := by decide +kernel
def rc285 : GridRectangle := ⟨88, 90, 152, 156⟩
theorem ck285 : qD                    TrigTable.entry input rc285 = true := by decide +kernel
def rc286 : GridRectangle := ⟨90, 92, 152, 156⟩
theorem ck286 : qD                    TrigTable.entry input rc286 = true := by decide +kernel
def rc287 : GridRectangle := ⟨92, 94, 156, 160⟩
theorem ck287 : qD                    TrigTable.entry input rc287 = true := by decide +kernel
def rc288 : GridRectangle := ⟨94, 96, 156, 160⟩
theorem ck288 : qD                    TrigTable.entry input rc288 = true := by decide +kernel
def rc289 : GridRectangle := ⟨92, 94, 160, 164⟩
theorem ck289 : qD                    TrigTable.entry input rc289 = true := by decide +kernel
def rc290 : GridRectangle := ⟨94, 96, 160, 164⟩
theorem ck290 : qD                    TrigTable.entry input rc290 = true := by decide +kernel
def rc291 : GridRectangle := ⟨92, 94, 164, 168⟩
theorem ck291 : qD                    TrigTable.entry input rc291 = true := by decide +kernel
def rc292 : GridRectangle := ⟨94, 96, 164, 168⟩
theorem ck292 : qD                    TrigTable.entry input rc292 = true := by decide +kernel
def rc293 : GridRectangle := ⟨92, 94, 168, 172⟩
theorem ck293 : qD                    TrigTable.entry input rc293 = true := by decide +kernel
def rc294 : GridRectangle := ⟨94, 96, 168, 172⟩
theorem ck294 : qD                    TrigTable.entry input rc294 = true := by decide +kernel
def rc295 : GridRectangle := ⟨94, 96, 172, 176⟩
theorem ck295 : qD                    TrigTable.entry input rc295 = true := by decide +kernel
def rc296 : GridRectangle := ⟨94, 96, 176, 180⟩
theorem ck296 : qD                    TrigTable.entry input rc296 = true := by decide +kernel
def rc297 : GridRectangle := ⟨108, 110, 128, 132⟩
theorem ck297 : qD                    TrigTable.entry input rc297 = true := by decide +kernel
def rc298 : GridRectangle := ⟨110, 112, 128, 132⟩
theorem ck298 : qD                    TrigTable.entry input rc298 = true := by decide +kernel
def rc299 : GridRectangle := ⟨108, 110, 132, 136⟩
theorem ck299 : qD                    TrigTable.entry input rc299 = true := by decide +kernel
def rc300 : GridRectangle := ⟨110, 112, 132, 136⟩
theorem ck300 : qD                    TrigTable.entry input rc300 = true := by decide +kernel
def rc301 : GridRectangle := ⟨104, 106, 136, 140⟩
theorem ck301 : qD                    TrigTable.entry input rc301 = true := by decide +kernel
def rc302 : GridRectangle := ⟨106, 108, 136, 140⟩
theorem ck302 : qD                    TrigTable.entry input rc302 = true := by decide +kernel
def rc303 : GridRectangle := ⟨104, 106, 140, 144⟩
theorem ck303 : qD                    TrigTable.entry input rc303 = true := by decide +kernel
def rc304 : GridRectangle := ⟨106, 108, 140, 144⟩
theorem ck304 : qD                    TrigTable.entry input rc304 = true := by decide +kernel
def rc305 : GridRectangle := ⟨108, 110, 136, 140⟩
theorem ck305 : qD                    TrigTable.entry input rc305 = true := by decide +kernel
def rc306 : GridRectangle := ⟨108, 110, 140, 144⟩
theorem ck306 : qD                    TrigTable.entry input rc306 = true := by decide +kernel
def rc307 : GridRectangle := ⟨104, 106, 144, 148⟩
theorem ck307 : qD                    TrigTable.entry input rc307 = true := by decide +kernel
end EHP.QuarticCertificates.S0P048To064
end
section
open Inclusion
namespace EHP.QuarticCertificates.S0P048To064
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def qc : List GridRectangle :=
  [rc000, rc001, rc002, rc003, rc004, rc005, rc006, rc007, rc008, rc009, rc010, rc011, rc012, rc013, rc014, rc015, rc016, rc017, rc018, rc019, rc020, rc021, rc022, rc023, rc024, rc025, rc026, rc027, rc028, rc029, rc030, rc031, rc032, rc033, rc034, rc035, rc036, rc037, rc038, rc039, rc040, rc041, rc042, rc043, rc044, rc045, rc046, rc047, rc048, rc049, rc050, rc051, rc052, rc053, rc054, rc055, rc056, rc057, rc058, rc059, rc060, rc061, rc062, rc063, rc064, rc065, rc066, rc067, rc068, rc069, rc070, rc071, rc072, rc073, rc074, rc075, rc076, rc077, rc078, rc079, rc080, rc081, rc082, rc083, rc084, rc085, rc086, rc087, rc088, rc089, rc090, rc091, rc092, rc093, rc094, rc095, rc096, rc097, rc098, rc099, rc100, rc101, rc102, rc103, rc104, rc105, rc106, rc107, rc108, rc109, rc110, rc111, rc112, rc113, rc114, rc115, rc116, rc117, rc118, rc119, rc120, rc121, rc122, rc123, rc124, rc125, rc126, rc127, rc128, rc129, rc130, rc131, rc132, rc133, rc134, rc135, rc136, rc137, rc138, rc139, rc140, rc141, rc142, rc143, rc144, rc145, rc146, rc147, rc148, rc149, rc150, rc151, rc152, rc153, rc154, rc155, rc156, rc157, rc158, rc159, rc160, rc161, rc162, rc163, rc164, rc165, rc166, rc167, rc168, rc169, rc170, rc171, rc172, rc173, rc174, rc175, rc176, rc177, rc178, rc179, rc180, rc181, rc182, rc183, rc184, rc185, rc186, rc187, rc188, rc189, rc190, rc191, rc192, rc193, rc194, rc195, rc196, rc197, rc198, rc199, rc200, rc201, rc202, rc203, rc204, rc205, rc206, rc207, rc208, rc209, rc210, rc211, rc212, rc213, rc214, rc215, rc216, rc217, rc218, rc219, rc220, rc221, rc222, rc223, rc224, rc225, rc226, rc227, rc228, rc229, rc230, rc231, rc232, rc233, rc234, rc235, rc236, rc237, rc238, rc239, rc240, rc241, rc242, rc243, rc244, rc245, rc246, rc247, rc248, rc249, rc250, rc251, rc252, rc253, rc254, rc255, rc256, rc257, rc258, rc259, rc260, rc261, rc262, rc263, rc264, rc265, rc266, rc267, rc268, rc269, rc270, rc271, rc272, rc273, rc274, rc275, rc276, rc277, rc278, rc279, rc280, rc281, rc282, rc283, rc284, rc285, rc286, rc287, rc288, rc289, rc290, rc291, rc292, rc293, rc294, rc295, rc296, rc297, rc298, rc299, rc300, rc301, rc302, rc303, rc304, rc305, rc306, rc307]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def zO : Finset GridRectangle := qc.toFinset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem list_valid : ∀ r ∈ qc           , r.valid := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem list_separated : qc.Pairwise            GridRectangle.separated := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem list_nodup : qc.Nodup            := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rectangles_valid : ∀ r ∈ zO, r.valid := rectangleList_valid qc list_valid
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rectangles_separated : ∀ r ∈ zO, ∀ s ∈ zO, r ≠ s → r.separated s :=
  rectangleList_separated qc list_separated
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem list_checked : ∀ r ∈ qc           , qD                    TrigTable.entry input r = true := by
  unfold qc
  exact List.forall_mem_cons.mpr ⟨ck000, List.forall_mem_cons.mpr ⟨ck001, List.forall_mem_cons.mpr ⟨ck002, List.forall_mem_cons.mpr ⟨ck003, List.forall_mem_cons.mpr ⟨ck004, List.forall_mem_cons.mpr ⟨ck005, List.forall_mem_cons.mpr ⟨ck006, List.forall_mem_cons.mpr ⟨ck007, List.forall_mem_cons.mpr ⟨ck008, List.forall_mem_cons.mpr ⟨ck009, List.forall_mem_cons.mpr ⟨ck010, List.forall_mem_cons.mpr ⟨ck011, List.forall_mem_cons.mpr ⟨ck012, List.forall_mem_cons.mpr ⟨ck013, List.forall_mem_cons.mpr ⟨ck014, List.forall_mem_cons.mpr ⟨ck015, List.forall_mem_cons.mpr ⟨ck016, List.forall_mem_cons.mpr ⟨ck017, List.forall_mem_cons.mpr ⟨ck018, List.forall_mem_cons.mpr ⟨ck019, List.forall_mem_cons.mpr ⟨ck020, List.forall_mem_cons.mpr ⟨ck021, List.forall_mem_cons.mpr ⟨ck022, List.forall_mem_cons.mpr ⟨ck023, List.forall_mem_cons.mpr ⟨ck024, List.forall_mem_cons.mpr ⟨ck025, List.forall_mem_cons.mpr ⟨ck026, List.forall_mem_cons.mpr ⟨ck027, List.forall_mem_cons.mpr ⟨ck028, List.forall_mem_cons.mpr ⟨ck029, List.forall_mem_cons.mpr ⟨ck030, List.forall_mem_cons.mpr ⟨ck031, List.forall_mem_cons.mpr ⟨ck032, List.forall_mem_cons.mpr ⟨ck033, List.forall_mem_cons.mpr ⟨ck034, List.forall_mem_cons.mpr ⟨ck035, List.forall_mem_cons.mpr ⟨ck036, List.forall_mem_cons.mpr ⟨ck037, List.forall_mem_cons.mpr ⟨ck038, List.forall_mem_cons.mpr ⟨ck039, List.forall_mem_cons.mpr ⟨ck040, List.forall_mem_cons.mpr ⟨ck041, List.forall_mem_cons.mpr ⟨ck042, List.forall_mem_cons.mpr ⟨ck043, List.forall_mem_cons.mpr ⟨ck044, List.forall_mem_cons.mpr ⟨ck045, List.forall_mem_cons.mpr ⟨ck046, List.forall_mem_cons.mpr ⟨ck047, List.forall_mem_cons.mpr ⟨ck048, List.forall_mem_cons.mpr ⟨ck049, List.forall_mem_cons.mpr ⟨ck050, List.forall_mem_cons.mpr ⟨ck051, List.forall_mem_cons.mpr ⟨ck052, List.forall_mem_cons.mpr ⟨ck053, List.forall_mem_cons.mpr ⟨ck054, List.forall_mem_cons.mpr ⟨ck055, List.forall_mem_cons.mpr ⟨ck056, List.forall_mem_cons.mpr ⟨ck057, List.forall_mem_cons.mpr ⟨ck058, List.forall_mem_cons.mpr ⟨ck059, List.forall_mem_cons.mpr ⟨ck060, List.forall_mem_cons.mpr ⟨ck061, List.forall_mem_cons.mpr ⟨ck062, List.forall_mem_cons.mpr ⟨ck063, List.forall_mem_cons.mpr ⟨ck064, List.forall_mem_cons.mpr ⟨ck065, List.forall_mem_cons.mpr ⟨ck066, List.forall_mem_cons.mpr ⟨ck067, List.forall_mem_cons.mpr ⟨ck068, List.forall_mem_cons.mpr ⟨ck069, List.forall_mem_cons.mpr ⟨ck070, List.forall_mem_cons.mpr ⟨ck071, List.forall_mem_cons.mpr ⟨ck072, List.forall_mem_cons.mpr ⟨ck073, List.forall_mem_cons.mpr ⟨ck074, List.forall_mem_cons.mpr ⟨ck075, List.forall_mem_cons.mpr ⟨ck076, List.forall_mem_cons.mpr ⟨ck077, List.forall_mem_cons.mpr ⟨ck078, List.forall_mem_cons.mpr ⟨ck079, List.forall_mem_cons.mpr ⟨ck080, List.forall_mem_cons.mpr ⟨ck081, List.forall_mem_cons.mpr ⟨ck082, List.forall_mem_cons.mpr ⟨ck083, List.forall_mem_cons.mpr ⟨ck084, List.forall_mem_cons.mpr ⟨ck085, List.forall_mem_cons.mpr ⟨ck086, List.forall_mem_cons.mpr ⟨ck087, List.forall_mem_cons.mpr ⟨ck088, List.forall_mem_cons.mpr ⟨ck089, List.forall_mem_cons.mpr ⟨ck090, List.forall_mem_cons.mpr ⟨ck091, List.forall_mem_cons.mpr ⟨ck092, List.forall_mem_cons.mpr ⟨ck093, List.forall_mem_cons.mpr ⟨ck094, List.forall_mem_cons.mpr ⟨ck095, List.forall_mem_cons.mpr ⟨ck096, List.forall_mem_cons.mpr ⟨ck097, List.forall_mem_cons.mpr ⟨ck098, List.forall_mem_cons.mpr ⟨ck099, List.forall_mem_cons.mpr ⟨ck100, List.forall_mem_cons.mpr ⟨ck101, List.forall_mem_cons.mpr ⟨ck102, List.forall_mem_cons.mpr ⟨ck103, List.forall_mem_cons.mpr ⟨ck104, List.forall_mem_cons.mpr ⟨ck105, List.forall_mem_cons.mpr ⟨ck106, List.forall_mem_cons.mpr ⟨ck107, List.forall_mem_cons.mpr ⟨ck108, List.forall_mem_cons.mpr ⟨ck109, List.forall_mem_cons.mpr ⟨ck110, List.forall_mem_cons.mpr ⟨ck111, List.forall_mem_cons.mpr ⟨ck112, List.forall_mem_cons.mpr ⟨ck113, List.forall_mem_cons.mpr ⟨ck114, List.forall_mem_cons.mpr ⟨ck115, List.forall_mem_cons.mpr ⟨ck116, List.forall_mem_cons.mpr ⟨ck117, List.forall_mem_cons.mpr ⟨ck118, List.forall_mem_cons.mpr ⟨ck119, List.forall_mem_cons.mpr ⟨ck120, List.forall_mem_cons.mpr ⟨ck121, List.forall_mem_cons.mpr ⟨ck122, List.forall_mem_cons.mpr ⟨ck123, List.forall_mem_cons.mpr ⟨ck124, List.forall_mem_cons.mpr ⟨ck125, List.forall_mem_cons.mpr ⟨ck126, List.forall_mem_cons.mpr ⟨ck127, List.forall_mem_cons.mpr ⟨ck128, List.forall_mem_cons.mpr ⟨ck129, List.forall_mem_cons.mpr ⟨ck130, List.forall_mem_cons.mpr ⟨ck131, List.forall_mem_cons.mpr ⟨ck132, List.forall_mem_cons.mpr ⟨ck133, List.forall_mem_cons.mpr ⟨ck134, List.forall_mem_cons.mpr ⟨ck135, List.forall_mem_cons.mpr ⟨ck136, List.forall_mem_cons.mpr ⟨ck137, List.forall_mem_cons.mpr ⟨ck138, List.forall_mem_cons.mpr ⟨ck139, List.forall_mem_cons.mpr ⟨ck140, List.forall_mem_cons.mpr ⟨ck141, List.forall_mem_cons.mpr ⟨ck142, List.forall_mem_cons.mpr ⟨ck143, List.forall_mem_cons.mpr ⟨ck144, List.forall_mem_cons.mpr ⟨ck145, List.forall_mem_cons.mpr ⟨ck146, List.forall_mem_cons.mpr ⟨ck147, List.forall_mem_cons.mpr ⟨ck148, List.forall_mem_cons.mpr ⟨ck149, List.forall_mem_cons.mpr ⟨ck150, List.forall_mem_cons.mpr ⟨ck151, List.forall_mem_cons.mpr ⟨ck152, List.forall_mem_cons.mpr ⟨ck153, List.forall_mem_cons.mpr ⟨ck154, List.forall_mem_cons.mpr ⟨ck155, List.forall_mem_cons.mpr ⟨ck156, List.forall_mem_cons.mpr ⟨ck157, List.forall_mem_cons.mpr ⟨ck158, List.forall_mem_cons.mpr ⟨ck159, List.forall_mem_cons.mpr ⟨ck160, List.forall_mem_cons.mpr ⟨ck161, List.forall_mem_cons.mpr ⟨ck162, List.forall_mem_cons.mpr ⟨ck163, List.forall_mem_cons.mpr ⟨ck164, List.forall_mem_cons.mpr ⟨ck165, List.forall_mem_cons.mpr ⟨ck166, List.forall_mem_cons.mpr ⟨ck167, List.forall_mem_cons.mpr ⟨ck168, List.forall_mem_cons.mpr ⟨ck169, List.forall_mem_cons.mpr ⟨ck170, List.forall_mem_cons.mpr ⟨ck171, List.forall_mem_cons.mpr ⟨ck172, List.forall_mem_cons.mpr ⟨ck173, List.forall_mem_cons.mpr ⟨ck174, List.forall_mem_cons.mpr ⟨ck175, List.forall_mem_cons.mpr ⟨ck176, List.forall_mem_cons.mpr ⟨ck177, List.forall_mem_cons.mpr ⟨ck178, List.forall_mem_cons.mpr ⟨ck179, List.forall_mem_cons.mpr ⟨ck180, List.forall_mem_cons.mpr ⟨ck181, List.forall_mem_cons.mpr ⟨ck182, List.forall_mem_cons.mpr ⟨ck183, List.forall_mem_cons.mpr ⟨ck184, List.forall_mem_cons.mpr ⟨ck185, List.forall_mem_cons.mpr ⟨ck186, List.forall_mem_cons.mpr ⟨ck187, List.forall_mem_cons.mpr ⟨ck188, List.forall_mem_cons.mpr ⟨ck189, List.forall_mem_cons.mpr ⟨ck190, List.forall_mem_cons.mpr ⟨ck191, List.forall_mem_cons.mpr ⟨ck192, List.forall_mem_cons.mpr ⟨ck193, List.forall_mem_cons.mpr ⟨ck194, List.forall_mem_cons.mpr ⟨ck195, List.forall_mem_cons.mpr ⟨ck196, List.forall_mem_cons.mpr ⟨ck197, List.forall_mem_cons.mpr ⟨ck198, List.forall_mem_cons.mpr ⟨ck199, List.forall_mem_cons.mpr ⟨ck200, List.forall_mem_cons.mpr ⟨ck201, List.forall_mem_cons.mpr ⟨ck202, List.forall_mem_cons.mpr ⟨ck203, List.forall_mem_cons.mpr ⟨ck204, List.forall_mem_cons.mpr ⟨ck205, List.forall_mem_cons.mpr ⟨ck206, List.forall_mem_cons.mpr ⟨ck207, List.forall_mem_cons.mpr ⟨ck208, List.forall_mem_cons.mpr ⟨ck209, List.forall_mem_cons.mpr ⟨ck210, List.forall_mem_cons.mpr ⟨ck211, List.forall_mem_cons.mpr ⟨ck212, List.forall_mem_cons.mpr ⟨ck213, List.forall_mem_cons.mpr ⟨ck214, List.forall_mem_cons.mpr ⟨ck215, List.forall_mem_cons.mpr ⟨ck216, List.forall_mem_cons.mpr ⟨ck217, List.forall_mem_cons.mpr ⟨ck218, List.forall_mem_cons.mpr ⟨ck219, List.forall_mem_cons.mpr ⟨ck220, List.forall_mem_cons.mpr ⟨ck221, List.forall_mem_cons.mpr ⟨ck222, List.forall_mem_cons.mpr ⟨ck223, List.forall_mem_cons.mpr ⟨ck224, List.forall_mem_cons.mpr ⟨ck225, List.forall_mem_cons.mpr ⟨ck226, List.forall_mem_cons.mpr ⟨ck227, List.forall_mem_cons.mpr ⟨ck228, List.forall_mem_cons.mpr ⟨ck229, List.forall_mem_cons.mpr ⟨ck230, List.forall_mem_cons.mpr ⟨ck231, List.forall_mem_cons.mpr ⟨ck232, List.forall_mem_cons.mpr ⟨ck233, List.forall_mem_cons.mpr ⟨ck234, List.forall_mem_cons.mpr ⟨ck235, List.forall_mem_cons.mpr ⟨ck236, List.forall_mem_cons.mpr ⟨ck237, List.forall_mem_cons.mpr ⟨ck238, List.forall_mem_cons.mpr ⟨ck239, List.forall_mem_cons.mpr ⟨ck240, List.forall_mem_cons.mpr ⟨ck241, List.forall_mem_cons.mpr ⟨ck242, List.forall_mem_cons.mpr ⟨ck243, List.forall_mem_cons.mpr ⟨ck244, List.forall_mem_cons.mpr ⟨ck245, List.forall_mem_cons.mpr ⟨ck246, List.forall_mem_cons.mpr ⟨ck247, List.forall_mem_cons.mpr ⟨ck248, List.forall_mem_cons.mpr ⟨ck249, List.forall_mem_cons.mpr ⟨ck250, List.forall_mem_cons.mpr ⟨ck251, List.forall_mem_cons.mpr ⟨ck252, List.forall_mem_cons.mpr ⟨ck253, List.forall_mem_cons.mpr ⟨ck254, List.forall_mem_cons.mpr ⟨ck255, List.forall_mem_cons.mpr ⟨ck256, List.forall_mem_cons.mpr ⟨ck257, List.forall_mem_cons.mpr ⟨ck258, List.forall_mem_cons.mpr ⟨ck259, List.forall_mem_cons.mpr ⟨ck260, List.forall_mem_cons.mpr ⟨ck261, List.forall_mem_cons.mpr ⟨ck262, List.forall_mem_cons.mpr ⟨ck263, List.forall_mem_cons.mpr ⟨ck264, List.forall_mem_cons.mpr ⟨ck265, List.forall_mem_cons.mpr ⟨ck266, List.forall_mem_cons.mpr ⟨ck267, List.forall_mem_cons.mpr ⟨ck268, List.forall_mem_cons.mpr ⟨ck269, List.forall_mem_cons.mpr ⟨ck270, List.forall_mem_cons.mpr ⟨ck271, List.forall_mem_cons.mpr ⟨ck272, List.forall_mem_cons.mpr ⟨ck273, List.forall_mem_cons.mpr ⟨ck274, List.forall_mem_cons.mpr ⟨ck275, List.forall_mem_cons.mpr ⟨ck276, List.forall_mem_cons.mpr ⟨ck277, List.forall_mem_cons.mpr ⟨ck278, List.forall_mem_cons.mpr ⟨ck279, List.forall_mem_cons.mpr ⟨ck280, List.forall_mem_cons.mpr ⟨ck281, List.forall_mem_cons.mpr ⟨ck282, List.forall_mem_cons.mpr ⟨ck283, List.forall_mem_cons.mpr ⟨ck284, List.forall_mem_cons.mpr ⟨ck285, List.forall_mem_cons.mpr ⟨ck286, List.forall_mem_cons.mpr ⟨ck287, List.forall_mem_cons.mpr ⟨ck288, List.forall_mem_cons.mpr ⟨ck289, List.forall_mem_cons.mpr ⟨ck290, List.forall_mem_cons.mpr ⟨ck291, List.forall_mem_cons.mpr ⟨ck292, List.forall_mem_cons.mpr ⟨ck293, List.forall_mem_cons.mpr ⟨ck294, List.forall_mem_cons.mpr ⟨ck295, List.forall_mem_cons.mpr ⟨ck296, List.forall_mem_cons.mpr ⟨ck297, List.forall_mem_cons.mpr ⟨ck298, List.forall_mem_cons.mpr ⟨ck299, List.forall_mem_cons.mpr ⟨ck300, List.forall_mem_cons.mpr ⟨ck301, List.forall_mem_cons.mpr ⟨ck302, List.forall_mem_cons.mpr ⟨ck303, List.forall_mem_cons.mpr ⟨ck304, List.forall_mem_cons.mpr ⟨ck305, List.forall_mem_cons.mpr ⟨ck306, List.forall_mem_cons.mpr ⟨ck307, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rectangles_checked : ∀ r ∈ zO, qD TrigTable.entry input r = true :=
  rectangleList_checked TrigTable.entry input qc list_checked
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem total_area : (29 / 20 : ℚ) < input.gamma * (3 * (333 / 106) / 32768) *
    ∑ r ∈ zO        , r.areaUnits := by
  rw [zO, rectangleList_sum qc list_nodup]
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (ζ w₀ : ℂ) (hζ : zl.Contains ζ) (hζ0 : ζ ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      Δ ζ w₀ :=
  quarticAdaptive_sound Δ hA0 hB0 TrigTable.entry TrigTable.valid zl 60 input input_checked
    zO rectangles_valid rectangles_separated rectangles_checked total_area ζ w₀ hζ hζ0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem closed_parameter_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (t : ℝ)
    (ht : t ∈ Set.Icc ((48 : ℝ) / 128) ((64 : ℝ) / 128)) (w₀ : ℂ)
    (hζ0 : quarticChartValue 0 t ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖quarticChartValue 0 t‖))) *
      Δ (quarticChartValue 0 t) w₀ :=
  deficit_bound Δ hA0 hB0 _ w₀ (quarticChartBox_correct 0 (qx 48 64) 60 t
    (quarticParameterRange_correct 48 64 t (by simpa using ht))) hζ0
end EHP.QuarticCertificates.S0P048To064
end

end

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1
  intro Δ hA hB t ht w₀ h0
  exact EHP.QuarticCertificates.S0P048To064.closed_parameter_bound Δ hA hB t ht w₀ h0
