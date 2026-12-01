import Mathlib

#check @Complex.ofReal_inv
#check @Complex.inv_cpow
#check @Complex.cpow_add
#check @Complex.cpow_neg
#check @Complex.cpow_natCast

example (z : ℂ) (hz : z ≠ 0) (w : ℂ) : (z⁻¹) ^ w = z ^ (-w) := by
  rw [Complex.inv_cpow hz]

example (z : ℂ) (hz : z ≠ 0) (a b : ℂ) : z ^ a * z ^ b = z ^ (a + b) := by
  rw [Complex.cpow_add _ _ hz]
