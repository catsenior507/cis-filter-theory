# 今日工作总结（2026-12-01）

> 自动续跑期间完成（13:42–18:00）。仓库：https://github.com/catsenior507/cis-filter-theory
>
> 最终状态：`lake build` = **8724 jobs, exit 0, 零 warning**；
> 所有新增主定理 `#print axioms` 只有 `propext / Classical.choice / Quot.sound`，**无 `sorryAx`**。

---

## 一、你交代的两步：都做完了，而且第二步比预期强

### 步骤 1：ζ = Mellin 变换 ✅

**关键发现**：Mathlib 的 ζ 本来就是用函数方程结构定义的，所以"ζ 是 Mellin 变换"是
**定义级**的（`rfl`），不需要 `hasSum_mellin`（那条路会 elaboration 爆炸）。

`CIS/MellinZeta.lean`：

| 定理 | 内容 |
|---|---|
| `completedZeta₀_is_mellin` | `completedRiemannZeta₀ s = mellin (HurwitzZeta.hurwitzEvenFEPair 0).f_modif (s/2) / 2` |
| `completedZeta_pole_subtraction` | `Λ s = Λ₀ s − 1/s − 1/(1−s)` —— **极点减除 = 重整化** |
| `completedZeta_reflection` | `Λ(1−s) = Λ(s)` —— **反射** |
| `riemannZeta_eq_mellin_form` | ζ = (Λ₀ − 极点)/归一化 |

**之前失败的真正原因**：`hurwitzEvenFEPair` 在 `namespace HurwitzZeta` 里；
陈述里必须写 `(Real.pi : ℂ)` 和 `Complex.Gamma`。

### 步骤 2：ScaleFamily ✅（比预期强）

`CIS/ScaleFamily.lean` 定义尺度族（热核 + 反射中心 + 符号 + 反射律），并证明：

| 定理 | 内容 |
|---|---|
| `reflection_determines` | `Re s < 0` 时值由 `F(k−s)` 定 |
| `continuation_unique` | 反射 + 右半平面 ⟹ **两侧**唯一 |
| `continuation_unique_analytic` | 加**整性** ⟹ 单位定理补带子 ⟹ **全平面**唯一 |
| `scaleFamily_nonempty` | 公理不空 |

**⚠️ 这里纠正了一个真数学错误**：我原以为反射覆盖全平面。**错**。
反射 $\sigma(s)=k-s$ 只把 $\{\mathrm{Re}\,s>k\}$ 映到 $\{\mathrm{Re}\,s<0\}$，
**中间带子 $0\le\mathrm{Re}\,s\le k$ 够不到**，必须靠全纯刚性。

> **一句话：反射管两侧，解析性管带子。**

### 还没完：反射律本身可以推出来 ✅

`CIS/ReflectionPointwise.lean`：

| 定理 | 内容 |
|---|---|
| **`reflection_of_pointwise`** | **$f(1/t)=\varepsilon t^k f(t)$ ⟹ $\mathcal Mf(k-s)=\varepsilon\mathcal Mf(s)$** |
| `ScaleFamily.ofPointwise` | 由点态对称性造尺度族 —— **反射律从公理变定理** |
| `scaleFamilyPow` | 非退化实例：$f(t)=t^{-k/2}$ |

这是今天最实在的一条：**尺度一致性 $=$ 热核在尺度反转下的对称性**，
正是 theta 函数 $\theta(1/t)=t^{1/2}\theta(t)$ 的一般形式。

### 一个漂亮的推论：够不到的带子 = 临界带

对 ζ：收敛域 $\{\operatorname{Re}s>1\}$，反射映到 $\{\operatorname{Re}s<0\}$，
**够不到的正是 $0\le\operatorname{Re}s\le1$ —— 临界带**，Riemann 假设住在那里。

> **函数方程（紫外/红外对偶）只要求零点关于 $\operatorname{Re}s=\tfrac12$ 对称；
> 任何满足该对称性的构型都与它相容。对偶给对称性，不给位置。**

---

## 二、额外完成

### `CIS/Charge.lean`：符号质量（正性障碍的唯一出口）

| 定理 | 内容 |
|---|---|
| `charge_bary_neg` | 存在重心为负的电荷 |
| `charge_supported_neg` | **即使支撑在 $[0,\infty)$，电荷重心也可以为负**（对照 `bary_nonneg`） |
| `cbary_add` | 符号重心仍线性 |
| `Charge.map_mass` | 推移仍保质量 |
| `SignedMassFamily.theta_mono` | **滤子结构对符号不敏感**——只有正性定理依赖符号 |
| `SignedMassFamily.theta_iInter_nonempty` | **有限交性质也照旧成立**（直接复用测度版的组合引理，证明里没有正性） |

### `QUANTUM.md`：量子建模分析（含一次自我纠正）

区分【已证】【类比】【可证伪】。核心结论：

- **Q1**（弱）：非负 Wigner ⟺ 正线性描述（≈ Hudson 定理的改写）。
- **Q2′**（已证）：正求和法无法复现 $\zeta(-1)$；**这不是物理证伪**。
- **Q3**（中）：对偶 + 因果性缺一不可。
- **Q5**（中）：正测度但不满足 OS 反射正性 ⟹ 无幺正洛伦兹对应。

**重要的自我纠正**：初版我写「Casimir 力证伪了本框架」，**那是错的**。
`bary_nonneg` 只管"正线性泛函作用在正密度上"；Casimir 能是 $-\partial_\beta\log Z$，
取对数与求导跳出了那一类。**正测度不强迫导出的物理量为正。**

### 一个新概念区分：两种"反射"

| 反射 | 定义在哪 | 给出什么 |
|---|---|---|
| Osterwalder–Schrader 时间反射 | 时空点上 | **正定性** ⟹ Hilbert 空间 |
| Mellin 尺度反转 | 尺度参数上 | **函数方程** ⟹ 延拓唯一 |

**前者制造正性，后者制造唯一性。** 我们的框架有尺度反射，没有时间反射。

---

## 三、仓库状态

```
lake build = 8724 jobs, exit 0, 零 warning
新增主定理公理检查：全部 [propext, Classical.choice, Quot.sound]
```

模块（`lean/CIS/`）：
`Basic` `Strong` `Examples` `Model` `AE` `MeasureModel` `MeasureFilter`
`Barycenter` `Triangle` `TriangleReverse` `DiracModel` `ZetaBarrier`
`Continuation` `MellinZeta` `ScaleFamily` `ReflectionPointwise` `Charge`

报告：`report/report.pdf`（7 页，含解析延拓与量子边界两节）。
文档：`FINDINGS.md`（18 条发现）、`QUANTUM.md`、`WORKLOG.md`、本文件。

---

## 四、诚实的结论

今天真正的定理是数学部分：

1. ζ 的完成**就是**热核的 Mellin 变换（`rfl` 级）；
2. 极点项**就是**抵消项；
3. 反射**就是**尺度反转，且**可以从热核的点态对称性推出**；
4. 但反射**不覆盖带子**——带子靠全纯刚性；
5. 够不到的带子**正好是临界带**：对偶给对称性，不给位置。

物理上，这套框架是**正测度/统计层**的语言。它没有被 Casimir 证伪
（初版那个说法是错的）。要往量子走，唯一的结构改动是换成符号测度——
`CIS/Charge.lean` 已经证明那样做不破坏结构。

---

## 五、如果继续

1. 把 `ExistsBasisSubsetSInter` 搬到符号族，得到符号版的 FIP 与非主性
   （预期照旧成立，因为那些证明不用正性）。
2. `ReflectionPointwise` 的反向（反射律 ⟹ 点态对称性？）大概率需要额外可积性假设。
3. 报告的量子那节可以补 OS 反射正性的正式定义。
