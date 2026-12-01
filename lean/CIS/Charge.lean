import Mathlib
import CIS.Strong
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

/-! ### 滤子结构对符号不敏感

下面把「质量集中在 `U` 里」这条局部约束搬到电荷上。
关键在于：**`theta_mono` 这类结构定理完全不需要正性**，
只有 `bary_nonneg` 那种"值非负"的结论才依赖符号。
-/

/-- 电荷的支撑落在 `U` 内（正负两部在 `U` 外都没有质量）。 -/
def Charge.SupportedIn {α : Type*} [MeasurableSpace α] (c : Charge α) (U : Set α) : Prop :=
  c.pos Uᶜ = 0 ∧ c.neg Uᶜ = 0

/-- **符号质量族**：一族电荷，总电荷固定为 `FC`。 -/
structure SignedMassFamily (α : Type*) [MeasurableSpace α] where
  /-- 电荷族 -/
  F : Set (Charge α)
  /-- 总电荷 -/
  FC : ℝ
  /-- 每个成员的总电荷都等于 `FC` -/
  total : ∀ c ∈ F, (c.pos Set.univ).toReal - (c.neg Set.univ).toReal = FC

/-- **局部约束**：支撑落在 `U` 内的那些电荷。对应测度版的 `Θ_U`。 -/
def SignedMassFamily.theta {α : Type*} [MeasurableSpace α] (S : SignedMassFamily α)
    (U : Set α) : Set (Charge α) :=
  {c ∈ S.F | Charge.SupportedIn c U}

/-- **结构定理不需要正性**：`U ⊆ V ⟹ Θ_U ⊆ Θ_V`。

与测度版的 `theta_mono` 完全同形 —— 证明里没有用到任何正性。
-/
theorem SignedMassFamily.theta_mono {α : Type*} [MeasurableSpace α]
    (S : SignedMassFamily α) {U V : Set α} (h : U ⊆ V) :
    S.theta U ⊆ S.theta V := by
  rintro c ⟨hc, h1, h2⟩
  refine ⟨hc, ?_, ?_⟩
  · exact measure_mono_null (Set.compl_subset_compl.mpr h) h1
  · exact measure_mono_null (Set.compl_subset_compl.mpr h) h2

/-- **正性定理则不然**：符号电荷即使支撑在 `[0,∞)` 上，重心也可以为负。

取 `pos = δ_1`、`neg = δ_2`：重心 $1-2=-1<0$，而支撑全在 `[0,∞)`。
对照 `bary_nonneg`：非负测度在同样前提下永远给不出负值。
-/
theorem charge_supported_neg :
    ∃ c : Charge ℝ, Charge.SupportedIn c (Set.Ici 0) ∧ cbary c < 0 := by
  refine ⟨⟨Measure.dirac 1, Measure.dirac 2⟩, ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> simp [Measure.dirac_apply_of_mem]
  · simp [cbary, integral_dirac]

/-- **有限交性质对符号不敏感**：符号族的局部约束照样满足 FIP。

这直接复用了测度版的组合引理 `exists_basis_subset_sInter`
（它只谈集合的交，与测度的符号无关）。
证明里没有用到任何正性 —— 这正是要点。 -/
theorem SignedMassFamily.theta_iInter_nonempty {α : Type*} [MeasurableSpace α]
    (S : SignedMassFamily α) {B : Set (Set α)} (hBne : B.Nonempty)
    (hB : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B)
    (hne : ∀ U ∈ B, (S.theta U).Nonempty)
    {t : Set (Set α)} (ht : t ⊆ B) (hfin : t.Finite) (hne' : t.Nonempty) :
    (⋂₀ (S.theta '' t)).Nonempty := by
  classical
  obtain ⟨W, hWB, hWsub⟩ := StrongFamily.exists_basis_subset_sInter (B := B) hBne hB ht hfin
  obtain ⟨c, hc⟩ := hne W hWB
  refine ⟨c, ?_⟩
  rintro _ ⟨V, hVt, rfl⟩
  exact S.theta_mono (hWsub.trans (Set.sInter_subset_of_mem hVt)) hc

end CIS
