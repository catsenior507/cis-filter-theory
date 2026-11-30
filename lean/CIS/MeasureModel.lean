import Mathlib

/-!
# 测度版：质量守恒的强函数族

之前把「函数族」形式化成 `α → ℝ` 上的一组函数、用积分做局部约束，这个落点不对：
用户要的是**子概率 / 带质量 `F_C` 的测度族**，局部约束是「这条测度把全部质量
`F_C` 放在 `U` 里」。

物理意义就在这里：总质量是守恒量。原函数在 `[-2,2]` 上积分 `2`，与 `x²` 复合后
在 `[0,4]` 上积分仍是 `2` —— 质量跟着支撑集搬家，总量不变。用测度写就是

* `F` = 一族测度，每个都有 `μ univ = F_C ≠ 0`；
* `Θ_U` = `{μ ∈ F | μ U = F_C}`，即质量整个落在 `U` 里的那些；
* 推移 `p_* μ` 保持 `μ univ`，并把 `Θ_U` 送进 `Θ_{p '' U}` —— 这正是文档 §5.2/§6
  那个交换图。

## 与积分版的差别

积分版里 `Θ_U` 是「积分等于 `F_C` 的函数」，于是退化成支撑条件，还因为
`I_pos` 的逐点要求把 Lebesgue 排除掉了。测度版没有这个问题：`μ U = μ univ`
直接就是「质量全在 `U` 里」，对任意测度都成立，`Measure.map` 天然保持总质量。
-/

universe u

namespace CIS

open MeasureTheory

/-- 一族质量恒为 `F_C` 的测度（子概率测度）。 -/
structure MassFamily (α : Type u) [MeasurableSpace α] where
  /-- 测度族 `F` -/
  F : Set (Measure α)
  /-- 统一的总质量 `F_C` -/
  FC : ENNReal
  /-- `F_C` 不是加法单位元 -/
  FC_ne_zero : FC ≠ 0
  /-- 质量有限（`F_C` 是实数意义下的质量，不是 `∞`） -/
  FC_lt_top : FC < ⊤
  /-- 族里每个测度的总质量都是 `F_C` -/
  total : ∀ μ ∈ F, μ Set.univ = FC

namespace MassFamily

variable {α : Type u} [MeasurableSpace α]

/-- 局部约束集：把全部质量 `F_C` 都放在 `U` 里的那些测度。 -/
def theta (S : MassFamily α) (U : Set α) : Set (Measure α) :=
  {μ | μ ∈ S.F ∧ μ U = S.FC}

@[simp]
theorem mem_theta (S : MassFamily α) {U : Set α} {μ : Measure α} :
    μ ∈ S.theta U ↔ μ ∈ S.F ∧ μ U = S.FC :=
  Iff.rfl

/-- 区域越大，能「把质量全放进去」的测度越多。 -/
theorem theta_mono (S : MassFamily α) {U V : Set α} (h : U ⊆ V) :
    S.theta U ⊆ S.theta V := by
  rintro μ ⟨hμ, hU⟩
  refine ⟨hμ, ?_⟩
  have htop : μ V ≤ μ Set.univ := measure_mono (Set.subset_univ V)
  have hbot : μ U ≤ μ V := measure_mono h
  rw [S.total μ hμ] at htop
  rw [hU] at hbot
  exact le_antisymm htop hbot

/-! ### 推移：质量守恒 -/

/-- 推移族：`p_* F`。总质量不变（这是 `F_C` 有意义的关键）。 -/
noncomputable def map (S : MassFamily α) {β : Type u} [MeasurableSpace β]
    (p : α → β) (hp : Measurable p) : MassFamily β where
  F := Measure.map p '' S.F
  FC := S.FC
  FC_ne_zero := S.FC_ne_zero
  FC_lt_top := S.FC_lt_top
  total := by
    rintro _ ⟨μ, hμ, rfl⟩
    rw [Measure.map_apply hp MeasurableSet.univ]
    simp only [Set.preimage_univ]
    exact S.total μ hμ

/-- **交换图**：质量全在 `U` 里的测度，推过去之后质量全在 `p '' U` 里。

这就是「原函数在 `[-2,2]` 上积分 2 ⟹ 与 `x²` 复合后在 `[0,4]` 上积分仍为 2」
的抽象形式：`F_C` 守恒，支撑跟着映射走。 -/
theorem map_mem_theta (S : MassFamily α) {β : Type u} [MeasurableSpace β]
    {p : α → β} (hp : Measurable p) {μ : Measure α} (hμ : μ ∈ S.F) {U : Set α}
    (hU : μ ∈ S.theta U) (hmeas : MeasurableSet (p '' U)) :
    Measure.map p μ ∈ (S.map p hp).theta (p '' U) := by
  refine ⟨⟨μ, hμ, rfl⟩, ?_⟩
  rw [Measure.map_apply hp hmeas]
  have h1 : μ U ≤ μ (p ⁻¹' (p '' U)) := measure_mono (Set.subset_preimage_image p U)
  have h2 : μ (p ⁻¹' (p '' U)) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
  rw [hU.2] at h1
  rw [S.total μ hμ] at h2
  exact le_antisymm h2 h1

/-! ### 具体模型 -/

/-- **模型**：把「所有总质量恰为 `F_C` 的测度」当作函数族。 -/
def ofMass (α : Type u) [MeasurableSpace α] (FC : ENNReal) (h0 : FC ≠ 0) (htop : FC < ⊤) :
    MassFamily α where
  F := {μ | μ Set.univ = FC}
  FC := FC
  FC_ne_zero := h0
  FC_lt_top := htop
  total := fun _ hμ => hμ

/-- 这个模型是**局部丰富**的：任给一个含点 `y` 的集合 `W`，都存在质量全在 `W`
里的测度（取 `F_C • δ_y`）。所以每个 `Θ_W` 都非空，强滤子是真滤子。 -/
theorem ofMass_theta_nonempty (FC : ENNReal) (h0 : FC ≠ 0) (htop : FC < ⊤)
    {W : Set α} {y : α} (hy : y ∈ W) :
    (ofMass α FC h0 htop).theta W ≠ ∅ := by
  refine Set.nonempty_iff_ne_empty.mp ⟨FC • Measure.dirac y, ?_⟩
  refine ⟨?_, ?_⟩
  · show (FC • Measure.dirac y) Set.univ = FC
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ y), smul_eq_mul, mul_one]
  · show (FC • Measure.dirac y) W = FC
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem hy, smul_eq_mul, mul_one]

end MassFamily

end CIS
