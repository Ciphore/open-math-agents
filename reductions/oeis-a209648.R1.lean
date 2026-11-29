import OMAStatements.S_oeis_a209648

namespace OMA.R_oeis_a209648_R1

open OMA.S_oeis_a209648

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (PowerSeries.mk a * (1-PowerSeries.X)^5 = 22 * PowerSeries.X * (1 + 17*PowerSeries.X + 7*PowerSeries.X^2 - PowerSeries.X^3))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : Nat, a (n+6) = 5*a (n+5) - 10*a (n+4) + 10*a (n+3) - 5*a (n+2) + a (n+1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a209648.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a209648_R1
