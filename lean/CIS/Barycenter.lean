import Mathlib
import CIS.MeasureModel

/-!
# 从测度回到点：重心（barycenter）

用户提议的三角形：

```
点 s ──α──▶ 邻域滤子 𝒟_s ──β──▶ 测度滤子 𝒰_s ──bary──▶ 点
```

`bary μ = ∫ x ∂μ` 就是「均匀分布在 [1,2]、总量 1 的测度 ⟹ 积分 1.5」。

## 这里证明的两件事

1. **叠加性**：`bary` 对测度的加法与标量乘是线性的。
   这正是普通域模型没有、而测度模型有的东西 —— 质量可以叠加。
2. **局部化**：质量全落在 `[s-ε, s+ε]` 里的概率测度，重心也落在那里。
   于是「测度滤子里的测度 ⟹ 重心回到 s 的邻域滤子」这条链闭合。

## 为什么 `F_C` 固定很重要

`bary` 的有界性来自质量守恒：支撑落在 `[-R,R]` 里、质量恒为 `F_C`，
则 `|bary| ≤ R · F_C`。于是重心族是**预紧**的，必有聚点 ——
这正好回应用户的「测度不收敛回某点，但积分仍能收敛」。
-/

universe u

namespace CIS

open MeasureTheory

/-- 测度的重心：`∫ x dμ`。概率测度上就是期望值。 -/
noncomputable def bary (μ : Measure ℝ) : ℝ :=
  ∫ x, x ∂μ

/-- **叠加性**：重心对测度的加法线性。 -/
theorem bary_add (μ ν : Measure ℝ)
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun x : ℝ => x) ν) :
    bary (μ + ν) = bary μ + bary ν := by
  unfold bary
  rw [MeasureTheory.integral_add_measure hμ hν]

/-- **叠加性**：标量乘。质量缩放时重心按比例缩放。 -/
theorem bary_smul (c : ENNReal) (μ : Measure ℝ) :
    bary (c • μ) = c.toReal * bary μ := by
  unfold bary
  rw [MeasureTheory.integral_smul_measure]
  simp [smul_eq_mul]

/-- **局部化**：质量全在 `[s-ε, s+ε]` 上的概率测度，其重心也在 `[s-ε, s+ε]` 上。

这就是三角形的闭合：`𝒰_s` 里的测度（质量压在 `s` 附近）经过 `bary` 回到 `s` 附近。 -/
theorem bary_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {s ε : ℝ}
    (h : μ (Set.Icc (s - ε) (s + ε)) = 1)
    (hint : Integrable (fun x : ℝ => x) μ)
    (hint' : Integrable (fun x : ℝ => |x - s|) μ) :
    |bary μ - s| ≤ ε := by
  -- 质量全在区间里 ⟹ 几乎处处 |x - s| ≤ ε
  have hset : {x : ℝ | ¬ |x - s| ≤ ε} = (Set.Icc (s - ε) (s + ε))ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Icc, abs_le, not_and_or, not_le]
    constructor
    · rintro (h1 | h2) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
    · rintro (h1 | h2) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  have hcompl : μ (Set.Icc (s - ε) (s + ε))ᶜ = 0 := by
    rw [measure_compl measurableSet_Icc (by rw [h]; exact ENNReal.one_ne_top)]
    rw [h, measure_univ]
    simp
  have h_ae : ∀ᵐ x ∂μ, |x - s| ≤ ε := by
    rw [MeasureTheory.ae_iff, hset]
    exact hcompl
  -- 重心 = s + ∫ (x - s)
  have hbary : bary μ - s = ∫ x, (x - s) ∂μ := by
    rw [bary, MeasureTheory.integral_sub hint (integrable_const s)]
    rw [MeasureTheory.integral_const]
    simp
  have h1 : |bary μ - s| ≤ ∫ x, |x - s| ∂μ := by
    rw [hbary]
    simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (μ := μ) (fun x : ℝ => x - s)
  have h2 : ∫ x, |x - s| ∂μ ≤ ∫ _x : ℝ, ε ∂μ :=
    MeasureTheory.integral_mono_ae hint' (integrable_const ε) h_ae
  have h3 : ∫ _x : ℝ, ε ∂μ = ε := by
    rw [MeasureTheory.integral_const]
    simp
  linarith

end CIS
