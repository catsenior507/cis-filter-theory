# 工作日志（自动续跑期间）

目标：自主工作到 2026-12-01 18:00（Asia/Shanghai）。

## 进度总览

| 步骤 | 状态 | 文件 |
|---|---|---|
| 1. ζ = Mellin 变换 | ✅ | `CIS/MellinZeta.lean` |
| 2. ScaleFamily（反射 + 刚性） | ✅ | `CIS/ScaleFamily.lean` |
| 2b. 反射律可从热核推出 | ✅ | `CIS/ReflectionPointwise.lean` |
| 3. 量子建模调研 | ✅（含两处自我纠正） | `QUANTUM.md` |
| 附加：符号质量 | ✅ | `CIS/Charge.lean` |

**`lake build` = 8724 jobs, exit 0, 零 warning**
（每次改动后都跑过；最后一轮在 15:42 确认）。

## 最终定理清单（新增部分）

### `CIS/MellinZeta.lean`
| 定理 | 内容 |
|---|---|
| `completedZeta₀_is_mellin` | `completedRiemannZeta₀ s = mellin (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (s/2) / 2`（`rfl`） |
| `completedZeta_pole_subtraction` | `Λ = Λ₀ − 1/s − 1/(1−s)` |
| `completedZeta_reflection` | `Λ(1−s) = Λ(s)` |
| `riemannZeta_eq_mellin_form` | ζ = (Λ₀ − 极点)/归一化 |

### `CIS/ScaleFamily.lean`
| 定理 | 内容 |
|---|---|
| `reflection_determines` | `Re s < 0` 时值由 `F(k−s)` 定 |
| `continuation_unique` | 反射 + 右半平面 ⟹ 两侧唯一 |
| `continuation_unique_analytic` | 加整性 ⟹ 带子补上 ⟹ 全平面唯一 |
| `scaleFamily_nonempty` | 公理不空（`f ≡ 0`） |

### `CIS/ReflectionPointwise.lean`（今天最有价值的一条）
| 定理 | 内容 |
|---|---|
| `mellin_congr_ae` | `mellin` 只看 `Ioi 0` 上的值 |
| **`reflection_of_pointwise`** | **`f(1/t) = ε t^k f(t)` ⟹ `𝓜f(k−s) = ε 𝓜f(s)`** |
| `ScaleFamily.ofPointwise` | 由点态对称性造尺度族（反射律从公理变定理） |
| `scaleFamilyPow` | 非退化实例：`f(t) = t^(−k/2)` |

### `CIS/Charge.lean`
| 定理 | 内容 |
|---|---|
| `charge_bary_neg` | 符号重心可以为负 |
| `cbary_add` | 线性仍成立 |
| `Charge.map_mass` | 推移仍保质量 |

## 两处自我纠正（重要）

1. **反射不覆盖全平面**：$\sigma(s)=k-s$ 只把 $\{\mathrm{Re}\,s>k\}$ 映到 $\{\mathrm{Re}\,s<0\}$，
   中间带子 $0\le\mathrm{Re}\,s\le k$ 要靠整性。已改为两条定理。
2. **Casimir 不证伪本框架**：`bary_nonneg` 只管"正线性泛函作用在正密度上"，
   而 Casimir 能是 $-\partial_\beta\log Z$，不属于那一类。初版 Q2 是错的，已改。

## 踩坑记录（勿重复）

- `hurwitzEvenFEPair`、`completedHurwitzZetaEven₀` 在 **`namespace HurwitzZeta`**。
- 陈述里必须写 `(Real.pi : ℂ)` 和 `Complex.Gamma`。
- `mellin` 在**根命名空间**；要求 ℂ-值函数。
- `HasSum.congr` 不存在；`EqOn` 在参数位置报 "Function expected"。
- `Complex.inv_cpow` 要求 `x.arg ≠ π`，不是 `x ≠ 0`。
- PowerShell `Set-Content -Encoding UTF8` 写 BOM → 只用 write 工具改 .lean。
- `ae_restrict_iff'` 之后用 `filter_upwards with t ht`（不要再给 filter 参数）。
- `hasSum_mellin` 直接实例化 → whnf timeout，不要走。

## 最终状态（17:00 定稿）

- `lake build` = **8724 jobs, exit 0, 零 warning**
- **34 条主定理** `#print axioms` 全部只有 `propext / Classical.choice / Quot.sound`
  （见 `probe/AxiomsAll.lean`，无 `sorryAx`、无额外公理）
- 报告 `report/report.pdf` = 7 页
- 仓库：https://github.com/catsenior507/cis-filter-theory

## 今日新增定理总表

| 模块 | 定理 | 内容 |
|---|---|---|
| `MellinZeta` | `completedZeta₀_is_mellin` | ζ 的完成 = Mellin 变换（`rfl`） |
| | `completedZeta_pole_subtraction` | 极点减除 = 重整化 |
| | `completedZeta_reflection` | 函数方程 = 反射 |
| `ScaleFamily` | `continuation_unique` | 反射 + 右半平面 ⟹ 两侧唯一 |
| | `continuation_unique_analytic` | + 刚性 ⟹ 全平面唯一 |
| | `scaleFamily_nonempty` | 公理不空 |
| `ReflectionPointwise` | **`reflection_of_pointwise`** | **点态对称性 ⟹ 反射律** |
| | `ScaleFamily.ofPointwise` | 反射律从公理变定理 |
| | `scaleFamilyPow` | 非退化实例 $f=t^{-k/2}$ |
| `Charge` | `charge_bary_neg` / `charge_supported_neg` | 符号质量可为负 |
| | `cbary_add` / `Charge.map_mass` | 线性与守恒仍成立 |
| | `SignedMassFamily.theta_mono` | 滤子结构对符号不敏感 |
| | `SignedMassFamily.theta_iInter_nonempty` | **FIP 也照旧** |

## 仓库状态
- HEAD `5e33bcd`（本地 = 远端，已核对 `gh api`）
- `lake build` = 8724 jobs，exit 0，**0 warning**（两条 linter warning 已修）
- https://github.com/catsenior507/cis-filter-theory
