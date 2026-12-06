import OMAReductions.R_oeis_a352241_R1

open OMA.S_oeis_a352241

theorem OMA.disproof : ¬ (OMA.R_oeis_a352241_R1.H2) := by
  intro bound
  let p : Square 1 := (0, 0)
  have hv : valid ({p} : Finset (Square 1)) := by
    simp [valid, p]
  have h := bound 1 (by decide) 1 ⟨{p}, hv, Finset.card_singleton p⟩
  exact (by decide : ¬ (1 ≤ proposed 1)) h
