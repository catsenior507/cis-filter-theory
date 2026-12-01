# 工作日志（自动续跑期间）

目标：自主工作到 2026-12-01 18:00（Asia/Shanghai）。

## 进度总览

| 步骤 | 状态 | 文件 |
|---|---|---|
| 1. ζ = Mellin 变换 | ✅ | `CIS/MellinZeta.lean` |
| 2. ScaleFamily（反射 + 刚性） | ✅ | `CIS/ScaleFamily.lean` |
| 3. 量子建模调研 | ✅（含自我纠正） | `QUANTUM.md` |
| 附加：符号质量 | ✅ | `CIS/Charge.lean` |

**`lake build` = 8723 jobs, exit 0, 零 warning；28 条主定理公理干净**
（`probe/AxiomsAll.lean`）。

## 关键结论（勿丢）

### 数学（已证）
1. `completedZeta₀_is_mellin`：ζ 的完成 = 热核的 Mellin 变换（`rfl` 级）。
   — **不需要 `hasSum_mellin`**，那条路 elaboration 爆炸。
2. `completedZeta_pole_subtraction`：`Λ = Λ₀ − 1/s − 1/(1−s)`，极点项 = 抵消项。
3. `completedZeta_reflection`：`Λ(1−s) = Λ(s)`；机制是 `t ↦ t⁻¹`（尺度反转）。
4. `ScaleFamily.continuation_unique`：反射 + 右半平面 ⟹ 两侧唯一。
5. `ScaleFamily.continuation_unique_analytic`：加整性 ⟹ 带子补上 ⟹ 全平面唯一。
   — **纠正**：反射只够到 `Re s < 0`，带子 `0 ≤ Re s ≤ k` 靠刚性，不是靠反射。
6. `bary_nonneg` + `charge_bary_neg`：正性障碍只在正测度上成立，符号质量绕开。
7. `ScaleFamily` 非空（`f ≡ 0`）；`ScaleFamily` 的反射律尚未从点态对称性推出。

### 物理（可证伪结论）
- Q1（弱）：非负 Wigner ⟺ 正线性描述（≈ Hudson 定理）。
- Q2′（**已纠正**）：正求和法无法复现 ζ(−1)；**这不是物理证伪**。
  Casimir 能是 −∂_β log Z，不属于"正线性泛函"，所以初版"Casimir 证伪本框架"是**错的**。
- Q3（中）：对偶 + 因果性缺一不可；缺因果性留下未定带子。
- Q4（弱）：UV 完备不必有固定点。

## 踩坑记录（勿重复）

- `hurwitzEvenFEPair`、`completedHurwitzZetaEven₀` 在 **`namespace HurwitzZeta`**。
- 陈述里必须写 `(Real.pi : ℂ)` 和 `Complex.Gamma`；裸 `π`/`Gamma` → "Function expected"。
- `mellin` 是**根命名空间**，不是 `MeasureTheory.mellin`；要求 ℂ-值函数。
- `HasSum.congr` 不存在；`EqOn` 在参数位置会报 "Function expected"（用显式 `∀ x ∈ U`）。
- PowerShell `Set-Content -Encoding UTF8` 写 BOM → Lean `expected token`。**只用 write 工具改 .lean**。
- `hasSum_mellin` 直接实例化 → whnf timeout（连陈述都超时）。

## 仓库状态
- HEAD `7f116db`（继续推进前先看一眼）
- https://github.com/catsenior507/cis-filter-theory

## 剩余时间可做
1. 从 `f(1/t) = ε t^k f(t)` 推出反射律（需 `volume.restrict (Ioi 0)` 在求逆下的不变性，Mathlib 无现成引理）。
2. `Charge` → 完整 `SignedMassFamily`。
3. 深化 `QUANTUM.md`（如 Osterwalder–Schrader 反射正性的对应）。
