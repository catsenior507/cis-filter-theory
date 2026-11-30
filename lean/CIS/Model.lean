import Mathlib
import CIS.Strong

/-!
# 具体模型

## 结论先说

* **有限类型上的计数积分**满足 `AddIntegral` 的四条公理（`countingIntegral`）——
  所以公理不是自相矛盾的。
* 但**任何** `AddIntegral` 都必须「有原子」：单点指示函数不可能有零积分
  （`indicator_singleton_ne_zero`）。
* 而 Lebesgue 测度下 `∫_ℝ 1_{x=a} = 0`，所以 **Lebesgue 不是当前公理的模型**。

也就是说：现有公理刻画的是「离散/带原子」的积分，而不是 Lebesgue 积分。
要让 ℝ 上的例子进来，必须改公理 —— 见文件末尾的说明。

## 关于 `I_pos`

`I_pos` 写成「非负函数积分为零 ⟹ 该集合上**逐点**为零」。这对计数测度成立，
对 Lebesgue 只成立到几乎处处：

$$f \ge 0,\ \int_s f = 0 \implies f = 0 \text{ a.e. on } s$$

这正是下面那条定理在抽象层面抓住的东西。
-/

universe u

namespace CIS

section Counting

variable {α : Type u}

/-- 有限类型上的计数积分：`s` 上的求和。 -/
noncomputable def countingI [Fintype α] (f : α → ℝ) (s : Set α) : ℝ := by
  classical
  exact ∑ x : α, if x ∈ s then f x else 0

theorem countingI_empty [Fintype α] (f : α → ℝ) : countingI f (∅ : Set α) = 0 := by
  classical
  simp [countingI]

theorem countingI_union [Fintype α] (f : α → ℝ) {s t : Set α} (h : Disjoint s t) :
    countingI f (s ∪ t) = countingI f s + countingI f t := by
  classical
  unfold countingI
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hs : x ∈ s
  · have ht : x ∉ t := fun hx => (Set.disjoint_left.mp h) hs hx
    simp [hs, ht]
  · by_cases ht : x ∈ t
    · simp [hs, ht]
    · simp [hs, ht]

theorem countingI_zero [Fintype α] (f : α → ℝ) {s : Set α} (h : ∀ x ∈ s, f x = 0) :
    countingI f s = 0 := by
  classical
  unfold countingI
  refine Finset.sum_eq_zero ?_
  intro x _
  by_cases hx : x ∈ s
  · simp [hx, h x hx]
  · simp [hx]

theorem countingI_pos [Fintype α] (f : α → ℝ) (hpos : ∀ x, 0 ≤ f x) {s : Set α}
    (h : countingI f s = 0) : ∀ x ∈ s, f x = 0 := by
  classical
  unfold countingI at h
  have hterm : ∀ x ∈ (Finset.univ : Finset α), 0 ≤ (if x ∈ s then f x else 0) := by
    intro x _
    by_cases hx : x ∈ s
    · simpa [hx] using hpos x
    · simp [hx]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp h
  intro x hx
  have hx' := hzero x (Finset.mem_univ x)
  simpa [hx] using hx'

/-- **具体模型**：有限类型上的计数积分满足 `AddIntegral` 的全部公理。 -/
noncomputable def countingIntegral [Fintype α] : AddIntegral α where
  I := countingI
  Integrable := fun _ => True
  I_empty := countingI_empty
  I_union := countingI_union
  I_zero := countingI_zero
  I_pos := countingI_pos

end Counting

/-- **任何 `AddIntegral` 都不可能无原子。**

单点指示函数在 `{a}` 上非负、在其上取值为 1，若它的全空间积分为 0，
`I_pos` 就强制它在 `a` 处为零 —— 矛盾。

Lebesgue 测度里 `1_{x=a}` 的积分恰好是 0，所以 Lebesgue 不满足这条公理。 -/
theorem indicator_singleton_ne_zero {α : Type u} (A : AddIntegral α) (a : α) :
    A.I (Set.indicator ({a} : Set α) (fun _ => (1 : ℝ))) Set.univ ≠ 0 := by
  classical
  intro h
  have hpos : ∀ x, 0 ≤ Set.indicator ({a} : Set α) (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ ({a} : Set α)
    · rw [Set.indicator_of_mem hx]; norm_num
    · rw [Set.indicator_of_notMem hx]
  have hzero := A.I_pos _ hpos h a (Set.mem_univ a)
  rw [Set.indicator_of_mem (Set.mem_singleton a)] at hzero
  exact one_ne_zero hzero

/-- 计数模型下确实存在非平凡的强函数族实例：常函数 `1`，总积分 `F_C = |α|`。 -/
noncomputable def modelFamily (α : Type u) [Fintype α] [Nonempty α] :
    StrongFamily (countingIntegral (α := α)) where
  F := {fun _ => (1 : ℝ)}
  FC := (Fintype.card α : ℝ)
  FC_ne_zero := by
    have hpos : 0 < Fintype.card α := Fintype.card_pos
    have : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hpos
    exact this.ne'
  total := by
    intro f hf
    have hf' : f = fun _ => (1 : ℝ) := by simpa using hf
    subst hf'
    simp [countingIntegral, countingI]
  inte := fun _ _ => trivial
  nonneg := by
    intro f hf x
    have hf' : f = fun _ => (1 : ℝ) := by simpa using hf
    subst hf'
    norm_num

end CIS
