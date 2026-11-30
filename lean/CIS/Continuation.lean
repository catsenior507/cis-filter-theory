import Mathlib

/-!
# 把解析延拓接进框架：刚性

## 为什么之前的模型接不上

测度族里，"局部约束"是 `μ(U) = F_C` —— 它只约束**质量落在哪**，大量不同的测度都满足，
约束之间不产生"刚性"。解析延拓完全不同：局部约束是「**函数在 `U` 上一致**」，
而全纯函数由局部数据唯一决定（单位定理）。这条刚性把"逐点局部约束"变成"全局唯一"。

## 抓手（对照 Wikipedia / Mathlib）

* **严格定义**：`f` 在非空开集 `U` 上解析，`F` 在更大的连通开集 `V ⊇ U` 上解析且 `F|_U = f`，
  则 `F` 是延拓；若 `V` 连通，两个延拓必相等（单位定理）。
* **Mathlib 没有** `AnalyticContinuation` 这个打包结构，但有单位定理
  （`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`）和完整的 ζ。
* **关键桥**：`hasSum_mellin`（`NumberTheory/LSeries/MellinEqDirichlet.lean`）——
  指数和（热核 / Abel 平均）的 Mellin 变换等于 `Γ(s)` 乘 Dirichlet 级数。
  这是"尺度"与"复参数 `s`"之间的端口。
* **函数方程**：`NumberTheory/LSeries/AbstractFuncEq.lean` 的 `WeakFEPair` / `IsStrongFEPair`
  给出"Mellin 变换满足函数方程"的一般理论 —— 正是把延拓推过收敛域的那一步。

## 边界

刚性只给**唯一性**，不给**存在性**。存在性是硬分析（对 ζ 靠函数方程）。
-/

universe u

namespace CIS

open Filter

/-- **刚性（单位定理）**：若 `f` 与 `g` 都在连通集 `V` 上解析，且 `g` 在一个非空开集
`U ⊆ V` 上与 `f` 一致，则 `g` 在整个 `V` 上与 `f` 一致。

注意必须假设 `f` 本身在 `V` 上解析 —— 否则 `g₁ = f` 于 `U₁`、`g₂ = f` 于 `U₂`
在 `U₁ ∩ U₂ = ∅` 时无法推出 `g₁ = g₂`。 -/
theorem analytic_rigid {V : Set ℂ} (hV : IsPreconnected V) {U : Set ℂ}
    (hUo : IsOpen U) (hUV : U ⊆ V) (hUne : U.Nonempty)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f V) (hg : AnalyticOnNhd ℂ g V)
    (e : ∀ x ∈ U, g x = f x) : ∀ x ∈ V, g x = f x := by
  obtain ⟨z₀, hz₀⟩ := hUne
  have hmem : U ∈ nhds z₀ := hUo.mem_nhds hz₀
  have heq : g =ᶠ[nhds z₀] f := by
    filter_upwards [hmem] with z hz
    exact e z hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hg hf hV (hUV hz₀) heq

/-- 约束族 `Θ U`：在 `V` 上解析、且在 `U` 上与参考函数 `f` 一致的那些函数。
对应测度模型里的 `Θ_U = {μ : μ(U) = F_C}`。 -/
def AgreeFamily (V : Set ℂ) (f : ℂ → ℂ) (U : Set ℂ) : Set (ℂ → ℂ) :=
  {g | AnalyticOnNhd ℂ g V ∧ ∀ x ∈ U, g x = f x}

/-- **核是子单点**：任取两个非空开集上的约束，它们的成员彼此在 `V` 上相等。

这是「解析延拓给出唯一值」的结构性来源。对照：测度族的成员之间没有这种强制相等关系。 -/
theorem agreeFamily_subsingleton {V : Set ℂ} (hV : IsPreconnected V) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f V)
    {U₁ U₂ : Set ℂ} (h₁o : IsOpen U₁) (h₂o : IsOpen U₂)
    (h₁V : U₁ ⊆ V) (h₂V : U₂ ⊆ V) (h₁ne : U₁.Nonempty) (h₂ne : U₂.Nonempty) :
    ∀ g₁ ∈ AgreeFamily V f U₁, ∀ g₂ ∈ AgreeFamily V f U₂,
      ∀ x ∈ V, g₁ x = g₂ x := by
  rintro g₁ ⟨a₁, e₁⟩ g₂ ⟨a₂, e₂⟩ x hx
  rw [analytic_rigid hV h₁o h₁V h₁ne hf a₁ e₁ x hx,
    analytic_rigid hV h₂o h₂V h₂ne hf a₂ e₂ x hx]

/-- **`ζ(-1) = -1/12`**：解析延拓给出的值（不是任何正项级数的和）。 -/
theorem riemannZeta_neg_one : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli' 1
  norm_num [bernoulli'_two] at h
  rw [h]
  norm_num

end CIS
