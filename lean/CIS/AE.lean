import Mathlib
import CIS.Strong

/-!
# a.e. 版：最小修复

`CIS/Model.lean` 的阻碍定理说明：逐点版 `I_pos` 强迫积分「有原子」，于是 Lebesgue
不是模型。这里把 `I_pos` 换成**几乎处处**版本，重做两条关键定理。

## 改动

* `I_zero` → `I_zero_ae`：`μ (s ∩ {f ≠ 0}) = 0 ⟹ I f s = 0`;
* `I_pos`  → `I_pos_ae`：`f ≥ 0, I f s = 0 ⟹ μ (s ∩ {f ≠ 0}) = 0`;
* `I_union` 加上 `MeasurableSet` 前提（Lebesgue 只在可测集上可加）。

这两条 a.e. 公理对 Lebesgue 成立，而逐点版不成立 —— 阻碍定理正是卡在这一点上。

## 关键差别

旧版 `core_empty` 需要假设 `I f {s} = 0`（对原子测度成立、对 Lebesgue 不成立）；
新版只需要 **`μ (⋂ n, U n) = 0`**，这是关于**测度**的事实 ——

* 对 Lebesgue：`U n = ball s (1/n)` 时 `⋂ = {s}`，零测，**是定理**；
* 对计数测度：`⋂ = {s}` 的测度是 1，条件不成立，结论不适用（正是该退化的地方）。

也就是说「点无质量」这条从**积分公理**挪到了**测度**上，而那里它是真的。
-/

universe u

namespace CIS

open MeasureTheory

/-- a.e. 版积分结构：加性只在可测集上要求，正性只到几乎处处。 -/
structure AddIntegralAE (α : Type u) [MeasurableSpace α] (μ : Measure α) where
  /-- 积分值 -/
  I : (α → ℝ) → Set α → ℝ
  I_empty : ∀ f : α → ℝ, I f ∅ = 0
  /-- 可测集上的可加性（Lebesgue 就是这么弱的） -/
  I_union : ∀ (f : α → ℝ) {s t : Set α}, MeasurableSet s → MeasurableSet t →
    Disjoint s t → I f (s ∪ t) = I f s + I f t
  /-- 几乎处处为零的函数积分为零 -/
  I_zero_ae : ∀ (f : α → ℝ) {s : Set α}, μ (s ∩ {x | f x ≠ 0}) = 0 → I f s = 0
  /-- 非负函数积分为零 ⟹ 几乎处处为零（这是 Lebesgue 的标准性质） -/
  I_pos_ae : ∀ (f : α → ℝ), (∀ x, 0 ≤ f x) → ∀ {s : Set α}, MeasurableSet s →
    I f s = 0 → μ (s ∩ {x | f x ≠ 0}) = 0

namespace AddIntegralAE

variable {α : Type u} [MeasurableSpace α] {μ : Measure α}

/-- 整体积分 = 局部 + 补集（`U` 需可测）。 -/
theorem I_compl (A : AddIntegralAE α μ) (f : α → ℝ) {U : Set α} (hU : MeasurableSet U) :
    A.I f Set.univ = A.I f U + A.I f (Set.univ \ U) := by
  have hdisj := AddIntegral.disjoint_self_compl (α := α) U
  have hun : U ∪ (Set.univ \ U) = (Set.univ : Set α) := by
    ext x; simp
  have h := A.I_union f hU (MeasurableSet.diff MeasurableSet.univ hU) hdisj
  rwa [hun] at h

/-- 第 9 节的等价，a.e. 版：证明与逐点版**完全一样**。 -/
theorem local_eq_total_iff (A : AddIntegralAE α μ) (f : α → ℝ) (C : ℝ) {U : Set α}
    (hU : MeasurableSet U) (htot : A.I f Set.univ = C) :
    A.I f U = C ↔ A.I f (Set.univ \ U) = 0 := by
  have h := A.I_compl f hU
  rw [htot] at h
  constructor
  · intro hU'
    rw [hU'] at h
    linarith
  · intro hc
    rw [hc] at h
    linarith

/-- **核心定理（a.e. 版）**：沿一列可测集 `U n` 收紧到零测点。

若 `F_C ≠ 0`、`f ≥ 0`、`∫ f = F_C`，且 `f` 在**每个** `U n` 上积分都等于 `F_C`，
只要 `⋂ n, U n` 是零测集，就矛盾。

对比旧版：不再需要「`∫_{s} f = 0`」这种对原子测度才成立的假设，
只要求 `⋂ U n` 零测 —— 对 ℝ 上收缩到一点的球，这是定理而不是假设。 -/
theorem core_empty_ae (A : AddIntegralAE α μ) {f : α → ℝ} (C : ℝ) (hC : C ≠ 0)
    (hfpos : ∀ x, 0 ≤ f x) (htot : A.I f Set.univ = C)
    {U : ℕ → Set α} (hUm : ∀ n, MeasurableSet (U n))
    (hUf : ∀ n, A.I f (U n) = C)
    (hcore : μ (⋂ n, U n) = 0) : False := by
  -- 每个补集上，f 几乎处处为零
  have hm : ∀ n, μ ((Set.univ \ U n) ∩ {x | f x ≠ 0}) = 0 := by
    intro n
    exact A.I_pos_ae f hfpos (MeasurableSet.diff MeasurableSet.univ (hUm n))
      ((A.local_eq_total_iff f C (hUm n) htot).mp (hUf n))
  -- 非零点集被「有穷个补集」并上「全部交集」覆盖
  have hcover : {x | f x ≠ 0} ⊆
      (⋃ n, (Set.univ \ U n) ∩ {x | f x ≠ 0}) ∪ (⋂ n, U n) := by
    intro x hx
    by_cases h : ∃ n, x ∈ (Set.univ \ U n) ∩ {x | f x ≠ 0}
    · exact Or.inl (Set.mem_iUnion.mpr h)
    · refine Or.inr (Set.mem_iInter.mpr fun n => ?_)
      by_contra hxU
      exact h ⟨n, by simp [hxU], hx⟩
  have hnull : μ {x | f x ≠ 0} = 0 := by
    have h1 : μ (⋃ n, (Set.univ \ U n) ∩ {x | f x ≠ 0}) = 0 :=
      MeasureTheory.measure_iUnion_null hm
    have hle : μ {x | f x ≠ 0} ≤ 0 :=
      calc μ {x | f x ≠ 0}
          ≤ μ ((⋃ n, (Set.univ \ U n) ∩ {x | f x ≠ 0}) ∪ (⋂ n, U n)) := measure_mono hcover
        _ ≤ μ (⋃ n, (Set.univ \ U n) ∩ {x | f x ≠ 0}) + μ (⋂ n, U n) := measure_union_le _ _
        _ = 0 := by rw [h1, hcore, add_zero]
    exact le_antisymm hle zero_le
  -- 于是整体积分为零，与 `F_C ≠ 0` 矛盾
  have hzero : A.I f Set.univ = 0 := A.I_zero_ae f (by simpa using hnull)
  exact hC (by rw [← htot, hzero])

end AddIntegralAE

end CIS
