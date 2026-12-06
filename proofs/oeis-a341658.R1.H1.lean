import OMAReductions.R_oeis_a341658_R1

theorem OMA.disproof : ¬ (OMA.R_oeis_a341658_R1.H1) := by
  intro h
  have count : (168 : ℕ).divisors.card = 16 := by decide
  have claimed : (168 : ℕ).divisors.card = 32 := h.2.1
  exact (by decide : (16 : ℕ) ≠ 32) (count.symm.trans claimed)
