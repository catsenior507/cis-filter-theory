import Mathlib

open MeasureTheory

#check @mellin_const_smul
#check @mellin_cpow_smul
#check @mellin_comp_rpow
#check @integral_congr_ae

example (f : ℝ → ℂ) (s : ℂ) : mellin (fun t : ℝ => f (t ^ (-1 : ℝ))) s = mellin f (-s) := by
  rw [mellin_comp_rpow f s (-1)]
  simp

example (f : ℝ → ℂ) (s : ℂ) (a : ℂ) (ε : ℂ) :
    mellin (fun t : ℝ => ε • ((t : ℂ) ^ a • f t)) s = ε * mellin f (s + a) := by
  rw [mellin_const_smul, mellin_cpow_smul]
