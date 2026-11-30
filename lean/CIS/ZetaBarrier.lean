import Mathlib
import CIS.Barycenter

/-!
# 正性障碍：重心给不出 `ζ(-1) = -1/12`

本文件证明一条很短的引理，但它划出了本模型与解析延拓之间的**硬边界**：

* `bary` 是概率测度的**正平均**：支撑落在 `[0,∞)` 上，则重心也 `≥ 0`；
* 而 ζ 正则化给发散正项级数赋的值可以是**负数**（`ζ(-1) = -1/12`）。

所以：**没有任何正平均（因而没有本模型里的 `bary`）能复现 ζ 正则化的值。**
两者是不同机制 —— `bary` 靠正性 + 线性，解析延拓靠全纯刚性 + 函数方程。
-/

universe u

namespace CIS

open MeasureTheory

/-- **正性**：概率测度若把全部质量放在 `[0,∞)` 上，则其重心非负。

推论：`bary` 永远落在支撑的凸包内，因此不可能给出负的"正则化和"。 -/
theorem bary_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : μ (Set.Ici (0 : ℝ)) = 1)
    (hint : Integrable (fun x : ℝ => x) μ) :
    0 ≤ bary μ := by
  -- 质量全在 `[0,∞)` 上 ⟹ 几乎处处非负
  have hset : {x : ℝ | ¬ (0 ≤ x)} = (Set.Ici (0 : ℝ))ᶜ := by
    ext x
    simp
  have hcompl : μ (Set.Ici (0 : ℝ))ᶜ = 0 := by
    rw [measure_compl measurableSet_Ici (by rw [h]; exact ENNReal.one_ne_top), h]
    simp
  have h_ae : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
    rw [MeasureTheory.ae_iff, hset]
    exact hcompl
  have hmono : ∫ _x : ℝ, (0 : ℝ) ∂μ ≤ ∫ x, x ∂μ :=
    MeasureTheory.integral_mono_ae (integrable_const 0) hint h_ae
  have hb : bary μ = ∫ x, x ∂μ := rfl
  rw [hb]
  simpa using hmono

end CIS
