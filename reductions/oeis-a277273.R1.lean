import OMAStatements.S_oeis_a277273

namespace OMA.R_oeis_a277273_R1

open OMA.S_oeis_a277273

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ p : ℕ, Good p → InSeq ((p + 2) * (3 * p + 2)))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ k ∈ [55, 119, 1007, 118007, 6120407, 8350007, 13083407, 51875207], InSeq k ∧ ∃ p : ℕ, Good p ∧ k = (p + 2) * (3 * p + 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a277273.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a277273_R1
