import Mathlib
import CIS.ZetaBarrier

/-!
# 符号质量：正性障碍的唯一出口

`bary_nonneg` 证明了：**非负测度 + 正线性泛函给不出负值**。
这是本框架作为"量子真空描述"失效的精确位置（见 `QUANTUM.md` 的 Q1/Q2）。

本文件给出唯一的结构性出口：**允许符号质量**（电荷）。

## 与量子力学的对应

Wigner 函数 $W(x,p)$ 是**有符号的**准概率分布。把测度放宽为"正部 + 负部"就正好是
从经典概率走到 Wigner 描述。此时：

* 重心（线性泛函）可以取负值 —— `charge_bary_neg`；
* 质量守恒仍然成立（推移对两部分分别保质量）—— `Charge.map_mass`。

所以**结构没有被破坏，只有正性被放弃了**。这正是 Q1 所说的那条边界。
-/

open MeasureTheory

namespace CIS

/-- **电荷**：一对正测度（正部、负部）。符号测度的最小实现。 -/
structure Charge (α : Type*) [MeasurableSpace α] where
  /-- 正部 -/
  pos : Measure α
  /-- 负部 -/
  neg : Measure α

/-- **符号重心**：正部的重心减负部的重心。 -/
noncomputable def cbary (c : Charge ℝ) : ℝ :=
  (∫ x : ℝ, x ∂c.pos) - ∫ x : ℝ, x ∂c.neg

/-- **正性障碍在这里消失**：存在重心为负的电荷。

取 `pos = δ_{-1}`、`neg = δ_0`，则重心为 $-1 - 0 = -1 < 0$。
对照 `bary_nonneg`：非负测度永远做不到这一点。 -/
theorem charge_bary_neg : ∃ c : Charge ℝ, cbary c < 0 := by
  refine ⟨⟨Measure.dirac (-1), Measure.dirac 0⟩, ?_⟩
  simp [cbary, integral_dirac]

/-- **推移保质量**（对被推前的电荷分别成立）。 -/
noncomputable def Charge.map (p : ℝ → ℝ) (c : Charge ℝ) : Charge ℝ :=
  ⟨c.pos.map p, c.neg.map p⟩

theorem Charge.map_mass (p : ℝ → ℝ) (hp : Measurable p) (c : Charge ℝ) :
    (c.map p).pos Set.univ = c.pos Set.univ := by
  simp [Charge.map, Measure.map_apply hp MeasurableSet.univ]

/-- 负部同理。 -/
theorem Charge.map_mass_neg (p : ℝ → ℝ) (hp : Measurable p) (c : Charge ℝ) :
    (c.map p).neg Set.univ = c.neg Set.univ := by
  simp [Charge.map, Measure.map_apply hp MeasurableSet.univ]

/-- **线性仍然成立**：符号重心对添加是线性的（在可积性下）。

这说明"从非负测度放宽到电荷"没有损失结构性 —— 只损失了正性。 -/
theorem cbary_add {c₁ c₂ : Charge ℝ}
    (h₁ : Integrable (fun x : ℝ => x) c₁.pos) (h₂ : Integrable (fun x : ℝ => x) c₂.pos)
    (h₃ : Integrable (fun x : ℝ => x) c₁.neg) (h₄ : Integrable (fun x : ℝ => x) c₂.neg) :
    cbary ⟨c₁.pos + c₂.pos, c₁.neg + c₂.neg⟩ = cbary c₁ + cbary c₂ := by
  simp only [cbary, MeasureTheory.integral_add_measure h₁ h₂, MeasureTheory.integral_add_measure h₃ h₄]
  ring

end CIS
