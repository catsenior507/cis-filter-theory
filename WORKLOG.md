# 工作日志（自动续跑期间）

目标：自主工作到 2026-12-01 18:00（Asia/Shanghai）。

## ✅ 步骤 1（14:10）：ζ = Mellin 变换，已入库

`CIS/MellinZeta.lean`：

| 定理 | 内容 |
|---|---|
| `completedZeta₀_is_mellin` | `completedRiemannZeta₀ s = mellin (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (s/2) / 2`（`rfl` 级） |
| `completedZeta_pole_subtraction` | `completedRiemannZeta s = Λ₀ s - 1/s - 1/(1-s)`（重整化） |
| `completedZeta_reflection` | `completedRiemannZeta (1-s) = completedRiemannZeta s`（反射） |
| `riemannZeta_eq_mellin_form` | ζ = (Λ₀ − 极点)/归一化 |

## ✅ 步骤 2（14:20）：ScaleFamily，已入库

`CIS/ScaleFamily.lean`：
- `structure ScaleFamily`：热核 `f` + 反射中心 `k` + 符号 `ε` + 反射律 `mellin f (k-s) = ε • mellin f s`
- `ScaleFamily.reflection_determines`：`Re s < 0` 时值由 `F (k-s)` 决定
- `ScaleFamily.continuation_unique`：**两个都满足反射律、且在 `Re s > k` 上一致 ⟹ 在 `Re s < 0` 与 `Re s > k` 上都相等**

### ⚠️ 这里纠正了一个真数学错误（重要，勿丢）
我原先写「反射 ⟹ 全平面唯一」是**错的**。反射 $\sigma(s)=k-s$ 只把
$\{\mathrm{Re}\,s>k\}$ 映到 $\{\mathrm{Re}\,s<0\}$，**中间带子 $0\le\mathrm{Re}\,s\le k$ 够不到**。
带子要靠全纯刚性（对 ζ 是 `Λ = Λ₀ − 极点` 的整性）。
所以：**反射管两侧，带子靠解析性**。这条已写进文件头。

## 已完成（更早）

### 主线（CIS 滤子模型）
- 三角形正向 `bary_map_le_nhds`（`CIS/Triangle.lean`）
- 三角形反向 `nhds_le_bary_map`（需丰富性）（`CIS/TriangleReverse.lean`）
- 点质量族丰富性 `diracFamily_rich`（`CIS/DiracModel.lean`）
- 正性障碍 `bary_nonneg`（`CIS/ZetaBarrier.lean`）
- 解析延拓刚性 `analytic_rigid` 等（`CIS/Continuation.lean`）

### 调研结论（勿丢）
1. Mathlib 没有 `AnalyticContinuation`；单位定理 = `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`。
2. Mathlib 的 ζ 是用函数方程结构定义的：`Λ₀ = mellin P.f_modif`，
   `Λ = Λ₀ - (1/s)•f₀ - (ε/(k-s))•g₀`，`functional_equation_aux` 注释写 `substitute t ↦ t⁻¹`。
3. `hasSum_mellin` 直接实例化会 whnf timeout —— 不要走。
4. 坑：`hurwitzEvenFEPair` 在 `namespace HurwitzZeta`；陈述里要写 `(Real.pi : ℂ)` 和 `Complex.Gamma`；
   `mellin` 要求 ℂ-值函数；PowerShell 写文件会有 BOM，只用 write 工具。

## 进行中
- [ ] 阶段 3：QM/QFT/量子引力建模调研 + 可证伪结论（写进 `QUANTUM.md`）

## 仓库状态
- https://github.com/catsenior507/cis-filter-theory
- `lake build` = 8722 jobs, exit 0
