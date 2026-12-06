import OMAReductions.R_Erdos479_erdos_479_R1_H2_R1

theorem OMA.disproof : ¬ (OMA.R_Erdos479_erdos_479_R1_H2_R1.H1) := by
  intro h
  have hthree := h 3 (by decide) (by
    rintro (heq | heq | heq | ⟨i, hi, heq⟩)
    · norm_num at heq
    · norm_num at heq
    · norm_num at heq
    · cases i with
      | zero => omega
      | succ j =>
        rw [pow_succ] at heq
        omega)
  obtain ⟨p, hp, hcong⟩ := hthree.nonempty
  letI : Fact p.Prime := ⟨hp⟩
  have heq := (ZMod.intCast_eq_intCast_iff _ _ p).mpr hcong
  have h23 : (2 : ZMod p) = 3 := by
    simpa only [Int.cast_pow, Int.cast_ofNat, ZMod.pow_card] using heq
  exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination -h23)
