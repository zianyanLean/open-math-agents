import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.H4: hypothesis H4 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1
-- Credit: @zianyan233
-- H4 := ∀ (n r s t : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →     (∀ d ∈ n.properDivisors, d.Deficient) → n.primeFactors.card = 8 →     n.primeFactors.sort = 3 :: 13 :: r :: s :: t :: ps →     2 ≤ n.factorization 3 → n.factorization 3 ≤ 24 → n.factorization 13 ≤ 10 →     ((r = 17 ∧ s = 19) ∨ (r = 17 ∧ s = 23) ∨ (r = 19 ∧ s = 23)) →     t ≤ (if r = 19 then 29 else if s = 23 then 31 else 37) →     (r = 19 → 4 ≤ n.factorization 3) →     (n.factorization 3 = 2 ∨ (n.factorization 3 = 3 ∧ n.factorization 13 = 1) → s = 19) →     n.Pseudoperfect

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1.H4 := by
  sorry

