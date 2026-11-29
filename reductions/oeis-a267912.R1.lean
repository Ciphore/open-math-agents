import OMAStatements.S_oeis_a267912

namespace OMA.R_oeis_a267912_R1

open OMA.S_oeis_a267912
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  gf = X * (1 - X - 4 * X ^ 2 + 3 * X ^ 3 + 4 * X ^ 4) * ((1 - 2 * X) * (1 - X - 4 * X ^ 2))⁻¹

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → (a n : ℝ) = 1 / 17 * 2 ^ (-5 - (n : ℤ)) * (-17 * 4 ^ (1 + n) + (85 - 19 * Real.sqrt 17) * (1 - Real.sqrt 17) ^ n + (1 + Real.sqrt 17) ^ n * (85 + 19 * Real.sqrt 17))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267912.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a267912_R1
