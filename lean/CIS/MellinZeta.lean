import Mathlib

/-!
# 函数方程 = 尺度反转，极点减除 = 重整化

## 调研结论（Mathlib 结构，已核对源码）

Mathlib 的 ζ **不是用级数延拓定义的，而是用函数方程结构定义的**：

```lean
-- Mathlib/NumberTheory/LSeries/HurwitzZetaEven.lean（namespace HurwitzZeta）
def completedHurwitzZetaEven (a : UnitAddCircle) (s : ℂ) : ℂ :=
  ((hurwitzEvenFEPair a).Λ (s / 2)) / 2
-- Mathlib/NumberTheory/LSeries/RiemannZeta.lean
def completedRiemannZeta (s : ℂ) : ℂ := completedHurwitzZetaEven 0 s
```

`WeakFEPair` 打包 `(f, g, ε, k, Λ)`，其中

```lean
def Λ₀ (s : ℂ) : E := mellin P.f_modif s                       -- ① Mellin 变换
def Λ  (s : ℂ) : E := P.Λ₀ s - (1 / s) • P.f₀ - (P.ε / (P.k - s)) • P.g₀   -- ② 减极点
```

函数方程本身（`AbstractFuncEq.lean`）：

```lean
theorem functional_equation_aux (s : ℂ) : mellin P.f (P.k - s) = P.ε • mellin P.g s
-- 证明注释原文：substitute `t ↦ t⁻¹` in `mellin P.g s`
```

**所以「反射」就是 Mellin 积分里的尺度反转 $t \mapsto t^{-1}$**：
小尺度 $\leftrightarrow$ 大尺度（紫外 $\leftrightarrow$ 红外）。ζ 取 `k = 1/2, ε = 1`，
在 `Λ(s/2)` 层变成 $s \mapsto 1-s$。

## 对本框架的三条含义

1. 邻域滤子只覆盖小尺度（$U$ 缩到点）＝ 只有紫外半边。函数方程说：**紫外数据决定红外**，
   这就是延拓存在且唯一的根源。注意 $t\mapsto t^{-1}$ 是**乘法**结构，
   加法拓扑的邻域滤子里长不出它 —— 这解释了之前为什么接不上。
2. `completedRiemannZeta = Λ₀ - 1/s - 1/(1-s)` 是字面意义的"减掉发散项"。
3. `completedRiemannZeta₀` 整（`differentiable_completedZeta₀`），即"减极点后的 Mellin 变换"。
-/

open MeasureTheory

namespace CIS

/-- **完成 ζ 就是热核的 Mellin 变换** —— 按定义成立（`rfl`）。 -/
theorem completedZeta₀_is_mellin (s : ℂ) :
    completedRiemannZeta₀ s
      = mellin (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (s / 2) / 2 :=
  rfl

/-- **极点减除 = 重整化**：`completedRiemannZeta` 是 `Λ₀` 减去 `1/s` 与 `1/(1-s)`。 -/
theorem completedZeta_pole_subtraction (s : ℂ) :
    completedRiemannZeta s = completedRiemannZeta₀ s - 1 / s - 1 / (1 - s) :=
  completedRiemannZeta_eq s

/-- **函数方程 = 反射** `s ↦ 1 - s`，底层是 $t \mapsto t^{-1}$。 -/
theorem completedZeta_reflection (s : ℂ) :
    completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

/-- **ζ 本身是 Mellin 变换**（减极点、再除以归一化因子）。

Mathlib 的 `riemannZeta_eq_completedRiemannZeta₀` 给出
$$\zeta(s)=\frac{\Lambda_0(s)-\tfrac1s-\tfrac1{1-s}}{\pi^{-s/2}\Gamma(s/2)},$$
与本文件的 `completedZeta₀_is_mellin`（$\Lambda_0(s)=\mathcal M[f](s/2)/2$）合起来，
就是"ζ = 热核 Mellin 变换 − 极点项，再除以归一化"的完整链条。 -/
theorem riemannZeta_eq_mellin_form {s : ℂ} (hs : s ≠ 0) :
    riemannZeta s
      = (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s))
        / ((Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)) :=
  riemannZeta_eq_completedRiemannZeta₀ hs

end CIS
