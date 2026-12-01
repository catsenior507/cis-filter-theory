# 今日工作总结（2026-12-01）

> 自动续跑期间完成。仓库：https://github.com/catsenior507/cis-filter-theory
> 最终状态：`lake build` = **8723 jobs, exit 0, 零 warning**；**28 条主定理**公理干净。

---

## 一、你交代的两步都做完了

### 步骤 1：ζ = Mellin 变换 ✅（`CIS/MellinZeta.lean`）

关键发现：**Mathlib 的 ζ 本来就是用函数方程结构定义的**，所以"ζ 是 Mellin 变换"是
**定义级**的，不需要 `hasSum_mellin`（那条路会 elaboration 爆炸）。

| 定理 | 内容 |
|---|---|
| `completedZeta₀_is_mellin` | `completedRiemannZeta₀ s = mellin (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (s/2) / 2`（`rfl`） |
| `completedZeta_pole_subtraction` | `completedRiemannZeta s = Λ₀ s - 1/s - 1/(1-s)`（极点减除 = 重整化） |
| `completedZeta_reflection` | `completedRiemannZeta (1-s) = completedRiemannZeta s`（反射） |
| `riemannZeta_eq_mellin_form` | ζ = (Λ₀ − 极点)/归一化 |

**之前失败的真正原因**：`hurwitzEvenFEPair` / `completedHurwitzZetaEven₀` 在
`namespace HurwitzZeta` 里，根命名空间没有。另外陈述里必须写 `(Real.pi : ℂ)` 和
`Complex.Gamma`，裸 `π`/`Gamma` 会解析到别的东西。

### 步骤 2：ScaleFamily ✅（`CIS/ScaleFamily.lean`）

```lean
structure ScaleFamily where
  f : ℝ → ℂ        -- 热核
  k : ℝ            -- 反射中心
  ε : ℂ            -- 反射符号
  hε : ε ≠ 0
  reflection : ∀ s : ℂ, mellin f (k - s) = ε * mellin f s
```

| 定理 | 内容 |
|---|---|
| `reflection_determines` | `Re s < 0` 时 `F s` 由 `F (k-s)` 决定 |
| `continuation_unique` | 反射 + 右半平面数据 ⟹ 两侧唯一 |
| `continuation_unique_analytic` | 再加整性 ⟹ 单位定理补带子 ⟹ 全平面唯一 |
| `scaleFamily_nonempty` | 该公理不空（`f ≡ 0`） |

### ⚠️ 过程中纠正了一个真数学错误

我原以为「反射 ⟹ 全平面唯一」是错的。反射 $\sigma(s)=k-s$ 只把
$\{\mathrm{Re}\,s>k\}$ 映到 $\{\mathrm{Re}\,s<0\}$，**中间带子 $0\le\mathrm{Re}\,s\le k$
够不到**，必须靠全纯刚性。

**一句话：反射管两侧，解析性管带子。** 这条已写进文件头和报告。

---

## 二、额外做的

### `CIS/Charge.lean`：正性障碍的唯一出口

```lean
structure Charge where pos : Measure α; neg : Measure α
noncomputable def cbary (c : Charge ℝ) : ℝ := (∫ x ∂c.pos) - ∫ x ∂c.neg
theorem charge_bary_neg : ∃ c : Charge ℝ, cbary c < 0     -- 已证
theorem cbary_add : 线性仍成立                                -- 已证
theorem Charge.map_mass : 推移仍保质量                        -- 已证
```

即：**放弃正性后，结构（线性、质量守恒、推移）全部保留**，只是允许了负值。
这是接 Wigner 准概率的最小改动。

### `QUANTUM.md`：量子建模分析（含一次自我纠正）

区分【已证】【类比】【可证伪】三类。结论：

- **Q1**（弱）：非负 Wigner ⟺ 正线性描述 —— 基本是 Hudson 定理的改写，不是新预言。
- **Q2′**（已证）：正求和法无法复现 $\zeta(-1)$ —— 这是定理，但**不是物理证伪**。
- **Q3**（中）：对偶 + 因果性缺一不可 —— 可构造检验。
- **Q4**（弱）：UV 完备不必有固定点。

**自我纠正**：初版我写「Casimir 力证伪了本框架」，**那是错的**。
`bary_nonneg` 只管"正线性泛函作用在正密度上"这一类；Casimir 能是配分函数之比的
对数导数 $-\partial_\beta\log Z$，取对数与求导跳出了那一类。**正测度不强迫导出的物理量为正。**
已在 `QUANTUM.md` 和报告里同时改正。

---

## 三、当前仓库状态

```
8793? 不是 —— lake build 8723 jobs, exit 0, 零 warning
28 条主定理 #print axioms: 只有 propext / Classical.choice / Quot.sound
```

模块清单（`lean/CIS/`）：
`Basic` `Strong` `Examples` `Model` `AE` `MeasureModel` `MeasureFilter`
`Barycenter` `Triangle` `TriangleReverse` `DiracModel` `ZetaBarrier`
`Continuation` `MellinZeta` `ScaleFamily` `Charge`

报告：`report/report.pdf`（7 页，已含解析延拓与量子边界两节）。

---

## 四、下一步建议（按价值）

1. **把反射公理从热核的点态对称性推出来**：若 `f(1/t) = ε t^k f(t)`，则
   $\mathcal Mf(k-s)=\varepsilon\mathcal Mf(s)$。这是标准的换元计算，但 Lean 里
   需要 `t ↦ 1/t` 下的测度不变性（`volume.restrict (Ioi 0)` 在求逆下不变），
   Mathlib 没有现成引理，估计要 100+ 行。**这是目前最值得做的一条。**
2. 把 `Charge` 推广成真正的 `SignedMassFamily`，并证明质量守恒的完整版。
3. 若要做量子方向：Wigner 函数就是我们说的"符号测度"，可以直接把 `Charge` 当成
   一维 Wigner 分布的最小模型。

---

## 五、诚实的结论

今天真正的定理只有数学部分：ζ 的完成就是热核的 Mellin 变换、极点项就是抵消项、
反射就是尺度反转（但它不覆盖带子，带子靠刚性）。

物理上，这套框架是**正测度/统计层**的语言：能描述"质量集中在哪"和"正线性平均"，
不能描述振幅叠加（干涉）。它**没有**被 Casimir 证伪——那个说法是我初版的错误。
