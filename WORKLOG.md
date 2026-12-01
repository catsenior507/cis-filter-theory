# 工作日志（自动续跑期间）

目标：自主工作到 2026-12-01 18:00（Asia/Shanghai）。

## ✅ 步骤 1 完成（14:10）：ζ = Mellin 变换，已入库

`CIS/MellinZeta.lean`，`lake build` = **8721 jobs, exit 0，零 warning**：

| 定理 | 内容 |
|---|---|
| `completedZeta₀_is_mellin` | `completedRiemannZeta₀ s = mellin (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (s/2) / 2`（`rfl` 级） |
| `completedZeta_pole_subtraction` | `completedRiemannZeta s = Λ₀ s - 1/s - 1/(1-s)`（重整化） |
| `completedZeta_reflection` | `completedRiemannZeta (1-s) = completedRiemannZeta s`（反射） |
| `riemannZeta_eq_mellin_form` | ζ = (Λ₀ - 极点)/归一化 |

**踩坑记录（重要）**：
- `hurwitzEvenFEPair` / `completedHurwitzZetaEven₀` 都在 **`namespace HurwitzZeta`** 里，
  根命名空间没有 —— 这是之前 "Unknown identifier" 的真正原因。
- 陈述里必须写 `(Real.pi : ℂ)` 和 `Complex.Gamma`；裸 `π`/`Gamma` 会解析到别的东西并报
  "Function expected"。
- `mellin` 要求 ℂ-值函数。

## 已完成（更早）

### 主线（CIS 滤子模型）
- 三角形正向 `bary_map_le_nhds`：`bary_* 𝒰_s ≤ 𝒩(s)`（`CIS/Triangle.lean`）
- 三角形反向 `nhds_le_bary_map`（需丰富性）（`CIS/TriangleReverse.lean`）
- 点质量族丰富性 `diracFamily_rich`（`CIS/DiracModel.lean`）
- 正性障碍 `bary_nonneg`（`CIS/ZetaBarrier.lean`）
- 解析延拓刚性 `analytic_rigid` + `agreeFamily_subsingleton` + `riemannZeta_neg_one`（`CIS/Continuation.lean`）

### 调研结论（关键，勿丢）
1. Mathlib **没有** `AnalyticContinuation` 结构；单位定理是 `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`。
2. Mathlib 的 ζ **是用函数方程结构定义的**：`Λ₀ = mellin P.f_modif`（Mellin），
   `Λ = Λ₀ - (1/s)•f₀ - (ε/(k-s))•g₀`（减极点），`functional_equation_aux` 的注释写着
   `substitute t ↦ t⁻¹` —— **反射就是尺度反转**。ζ 取 `k = 1/2`，故 `s ↦ 1-s`。
3. `hasSum_mellin` 直接实例化会 elaboration 爆炸（whnf timeout）。**不要再走**。

## 进行中
- [ ] 步骤 2：`ScaleFamily`（反射假设）+ 「反射 ⟹ 延拓由半平面数据唯一决定」

## 计划（若无数学进展）
- QM/QFT/量子引力的建模调研 + 可证伪结论

## 仓库状态
- HEAD 待更新，`lake build` = 8721 jobs, exit 0
- https://github.com/catsenior507/cis-filter-theory
