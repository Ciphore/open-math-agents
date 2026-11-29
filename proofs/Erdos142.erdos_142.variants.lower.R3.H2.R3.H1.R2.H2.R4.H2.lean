import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R4

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R4.H2 := by
  intro M
  exact OMA.R_Erdos142_erdos_142_variants_lower_R3.r_mul_le (by norm_num : 1 < 4) M 4
