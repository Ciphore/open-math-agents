import OMAStatements.S_oeis_a092287

namespace OMA.R_oeis_a092287_R1

open OMA.S_oeis_a092287
open Finset

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → ∀ n : ℕ, padicValNat p (f n n) = ∑ i ∈ Finset.Icc 1 n, (n / p ^ i) ^ 2)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ p : ℕ, p.Prime → ∀ n m : ℕ, padicValNat p (f n m) = ∑ i ∈ Finset.Icc 1 n, (n / p ^ i) * (m / p ^ i))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092287.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a092287_R1
