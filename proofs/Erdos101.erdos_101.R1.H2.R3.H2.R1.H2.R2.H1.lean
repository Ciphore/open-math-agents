import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R2

/-- Pair counting bounds the number of four-point lines. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R2.H1 := by
  intro S A hA
  have h := OMA.R_Erdos101_erdos_101_R1.pair_bound hA
  simpa [Nat.mul_sub_one] using h
