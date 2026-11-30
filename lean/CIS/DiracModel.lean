import Mathlib
import CIS.MeasureModel
import CIS.Barycenter
import CIS.Triangle
import CIS.TriangleReverse

/-!
# 丰富性的一个具体实例：点质量族

反向定理 `nhds_le_bary_map` 需要假设
`∀ U ∈ B, ∃ W ∈ 𝒩(s), W ⊆ bary '' Θ_U`。

这里给出一个真的满足它的模型：取 `F = {δ_x : x ∈ ℝ}`（全部点质量）。
此时
\[
\Theta_U=\{\delta_x:\ x\in U\},\qquad \mathrm{bary}(\delta_x)=x,
\]
于是 `bary '' Θ_U ⊇ U`。所以只要 `U` 本身是 `s` 的邻域，丰富性就成立，
反向定理即可用。

> 注意：这正是点质量（原子）模型。对无边界的（例如关于 Lebesgue 绝对连续的）
> 测度族，`Θ_U` 里的测度可能压根没有——`Θ_U = ∅`——这是另一条限制，见
> `CIS/MeasureFilter.lean` 里关于核的讨论。

## 未完成

要把正反两向都实例化到这个模型上（从而得到 `bary_* 𝒰_s = 𝒩(s)` 的一个具体例子），
还需要 `Integrable (fun x => x) (δ_y)` 之类的可积性，以及 `δ_y univ = 1` 的引理。
这些都在 Mathlib 里，只是还没接上。
-/

universe u

namespace CIS

open MeasureTheory

/-- 点质量族：全部 `δ_x`，总质量 1。 -/
noncomputable def diracFamily : MassFamily ℝ where
  F := Set.range (fun x : ℝ => Measure.dirac x)
  FC := 1
  FC_ne_zero := one_ne_zero
  FC_lt_top := ENNReal.one_lt_top
  total := by
    rintro _ ⟨x, rfl⟩
    exact Measure.dirac_apply_of_mem (Set.mem_univ x) |>.trans (by simp)

/-- 点质量族下 `U ⊆ bary '' Θ_U`：`x ∈ U` 时 `δ_x ∈ Θ_U` 且 `bary (δ_x) = x`。 -/
theorem diracFamily_subset_image {U : Set ℝ} :
    U ⊆ (fun μ => bary μ) '' (diracFamily.theta U) := by
  intro x hx
  refine ⟨Measure.dirac x, ⟨⟨x, rfl⟩, ?_⟩, ?_⟩
  · exact Measure.dirac_apply_of_mem hx
  · simp [bary, integral_dirac]

/-- **丰富性成立**：只要 `U` 是 `s` 的邻域，取 `W = U` 即可。 -/
theorem diracFamily_rich {s : ℝ} {U : Set ℝ} (hU : U ∈ nhds s) :
    ∃ W ∈ nhds s, W ⊆ (fun μ => bary μ) '' (diracFamily.theta U) :=
  ⟨U, hU, diracFamily_subset_image⟩

end CIS
