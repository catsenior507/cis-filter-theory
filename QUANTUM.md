# 用 CIS 滤子模型给量子力学 / 量子场论 / 量子引力建模

> 本文档区分三类陈述：**【已证】**（Lean 里形式化过，`lake build` 通过）、
> **【类比】**（结构性对应，未形式化）、**【可证伪】**（给出判据，实验/计算能否证）。
> 写作时间：2026-12-01。版本 2：**纠正了初版 Q2 的过度断言**（见 §2.4）。

---

## 0. 我们手里到底有什么

【已证】本仓库的硬结果：

| 定理 | 内容 | 文件 |
|---|---|---|
| `bary_map_le_nhds` | `bary_* 𝒰_s ≤ 𝒩(s)`（三角形正向） | `CIS/Triangle.lean` |
| `nhds_le_bary_map` | 反向（需丰富性） | `CIS/TriangleReverse.lean` |
| `bary_nonneg` | **正平均给不出负值** | `CIS/ZetaBarrier.lean` |
| `charge_bary_neg` | **符号质量可以给负值**（正性障碍的唯一出口） | `CIS/Charge.lean` |
| `analytic_rigid` | 全纯刚性（单位定理） | `CIS/Continuation.lean` |
| `ScaleFamily.continuation_unique` | 反射 + 半边数据 ⟹ 两侧唯一 | `CIS/ScaleFamily.lean` |
| `ScaleFamily.continuation_unique_analytic` | 加刚性 ⟹ 带子补上 ⟹ 全平面唯一 | `CIS/ScaleFamily.lean` |
| `completedZeta₀_is_mellin` | ζ 的完成 = 热核的 Mellin 变换 | `CIS/MellinZeta.lean` |
| `map` / `map_mem_theta` | 推移保质量、传局部化 | `CIS/MeasureModel.lean` |

一句话：**状态 = 一族"质量集中在某处"的约束构成的滤子；可观测值 = 正线性泛函（重心）；
推移保质量；正性是最硬的约束。**

---

## 1. 量子力学：正性是经典与量子的分界线

### 1.1 我们的模型是"正测度"模型

【已证】`bary_nonneg`：若概率测度把质量全放在 $[0,\infty)$，则 $\mathrm{bary}\,\mu \ge 0$。
更一般地：**正线性泛函作用在正测度上，只能给出支撑凸包内的值。**

这是一个关于**泛函**的陈述，不是关于"物理可观测量"的陈述 —— 这个区别在 §2.4 很关键。

### 1.2 量子力学恰恰需要符号测度

相空间表述里，量子态由 **Wigner 函数** $W(x,p)$ 描述，它一般**有负部**：
$$\langle A\rangle=\int A(x,p)\,W(x,p)\,\mathrm dx\,\mathrm dp .$$
经典概率要求 $W\ge 0$；量子力学的非经典性编码在 $W$ 的负部里。

【已证】`CIS/Charge.lean` 给出了最小的符号化实现：
```lean
structure Charge where pos : Measure α; neg : Measure α
noncomputable def cbary (c : Charge ℝ) : ℝ := (∫ x ∂c.pos) - ∫ x ∂c.neg
theorem charge_bary_neg : ∃ c : Charge ℝ, cbary c < 0        -- 已证
theorem cbary_add : cbary (c₁ + c₂) = cbary c₁ + cbary c₂      -- 已证（需可积性）
theorem Charge.map_mass : (c.map p).pos univ = c.pos univ      -- 已证（需可测）
```

所以：**放弃正性之后，结构（线性、质量守恒、推移）全部保留**，只多了负值。
这正是"经典 ⟶ 量子"的最小结构改动。

### 1.3 可证伪结论 Q1

> **【可证伪 Q1】** 存在一条可测的边界：Wigner 函数处处非负的态，其可观测量满足
> 正线性关系（可用经典概率的隐变量描述）；任何 Wigner 负部积分 $>0$ 的态违反它。

**判据**：量子态层析重建 $W$，测 $\min W$ 与负部积分 $\int_{W<0}|W|$。
**已知约束**：Hudson 定理说，纯态 $W\ge 0$ 当且仅当它是高斯态
（[有限维版本](https://www.osti.gov/biblio/20861553)、
[离散 Wigner 非负性](http://xxx.itp.ac.cn/abs/quant-ph/0602001v1)）。
所以这条边界在实验上就是**高斯态 / 非高斯态**的分界。

**若被否证**：找到一个 $W\ge0$ 但违反正线性关系的态 ⟹ "正性 = 经典性"判据错。

**诚实的标注**：这条几乎是把 Hudson 定理换了个说法。我们的增量只在于：
把"非负 Wigner"和"滤子模型可用"这两个说法对应起来。**它不是一个新预言。**

### 1.4 为什么叠加装不进来

`bary` 是线性平均：$\mathrm{bary}(\mu+\nu)=\mathrm{bary}\,\mu+\mathrm{bary}\,\nu$。
它只能把多条路径的**概率**相加，不能把**振幅**相加，因此天然没有干涉项。
这不是缺陷，而是模型的身份：**概率层模型，不是振幅层模型。**

---

## 2. 量子场论

### 2.1 欧氏 vs 洛伦兹

【类比】Osterwalder–Schrader 框架下，欧氏权重 $e^{-S_E}\ge 0$ 是**正测度**；
洛伦兹权重 $e^{iS}$ 不是。所以：
* **欧氏 QFT** 原则上落在"正测度 + 局部性 + 推移"能描述的范围；
* **洛伦兹 QFT** 不行。

### 2.2 重整化在我们的框架里长什么样（【已证】）

`CIS/MellinZeta.lean` 把 Mathlib 的 ζ 结构对上了：
* $\Lambda_0(s)=\mathcal M[f](s/2)/2$ —— **Mellin 变换**（尺度端口）；
* $\Lambda(s)=\Lambda_0(s)-\frac1s-\frac1{1-s}$ —— **极点减除 = 重整化**；
* 反射 $s\mapsto1-s$ 来自 $t\mapsto t^{-1}$ —— **尺度一致性**。

`CIS/ScaleFamily.lean` 说明：**反射 + 收敛半平面数据 ⟹ 两侧唯一**；
再加整性（刚性）⟹ 单位定理补上中间带子 ⟹ 全平面唯一。
一句话：**反射管两侧，解析性管带子。**

### 2.3 带子问题

【已证 + 纠正】反射 $\sigma(s)=k-s$ 只把 $\{\operatorname{Re}s>k\}$ 映到 $\{\operatorname{Re}s<0\}$；
中间带子 $0\le\operatorname{Re}s\le k$ 够不到，必须靠全纯刚性。

> **【可证伪 Q3】** 一个既有 UV/IR 对偶、又破坏因果性（无色散关系）的理论，
> 其低能有效参数会留下**未定的一段**。判据：构造这样的理论，查低能参数是否真的未被对偶确定。

### 2.4 ⚠️ 纠正：Casimir 并不证伪本框架（初版 Q2 是错的）

**初版我写了**："`bary_nonneg` ⟹ 正框架给不出 Casimir 的负真空能 ⟹ 框架被实验证伪。"
**这个推理是错的**，原因值得写清楚：

`bary_nonneg` 管的是**"把可观测量写成 $\int f\,\mathrm d\mu$、$f\ge0$"这种形式**。
而 Casimir 能不是这种形式：它是**配分函数之比的对数导数**
$$E=-\frac{\partial}{\partial\beta}\log Z,\qquad Z=\int e^{-S_E}\,\mathcal D\phi .$$
欧氏测度 $e^{-S_E}\ge 0$ 完全可以是正的，而 $E$ 照样为负 —— 因为取对数和求导
跳出了"正线性泛函"那一类。**正测度并不强迫导出的物理量为正。**

所以正确的说法只能是关于**求和法**的：

> **【已证 Q2′】** 若把发散的模式和 $\sum_n \omega_n$ 表示成对逐项贡献的**正平均**，
> 则结果只能是 $+\infty$ 或非负值；因此**任何正求和法都无法复现 $\zeta(-1)=-1/12$**。
> ζ 正则化本质上是**非正**的方法（解析延拓）。

这条是定理（`bary_nonneg` 的直接推论），但它**不构成对物理理论的证伪** ——
它只说明"用正平均去算那个和"这条路走不通。

**结论**：Casimir 效应**不是**对本框架的证伪。本框架仍然是"正测度/统计层"的语言，
它的边界是**求和法**，不是**物理**。

### 2.6 因此还剩下什么

真正立得住的只有两条：

1. **结构对应**（【已证】）：ζ 的完成 = Mellin 变换 − 极点；反射 = 尺度反转；
   刚性补带子。这些是**关于 ζ 本身的定理**，不管物理解释如何都成立。
2. **符号化是唯一出口**（【已证】）：`Charge` 说明放弃正性后结构不塌。

物理上能说的最多是：**如果**某个理论把可观测量定义为对正密度的正线性泛函，
**那么**它给不出 ζ 型（负）正则化值。这是一个条件句，不是一个预言。

---

## 2.5 两种"反射"：一个给正性，一个给唯一性

这里有一个容易混淆的点，值得单列。

量子场论里有两个完全不同的"反射"：

| 反射 | 定义在哪里 | 给出什么 |
|---|---|---|
| **Osterwalder–Schrader 时间反射** $\Theta:\ (t,\vec x)\mapsto(-t,\vec x)$ | 时空点上 | **反射正性** $\langle\Theta F,F\rangle\ge0$ $\Longrightarrow$ 存在 Hilbert 空间 |
| **Mellin 尺度反转** $t\mapsto t^{-1}$ | 尺度参数上 | **函数方程** $\mathcal Mf(k-s)=\varepsilon\mathcal Mf(s)$ $\Longrightarrow$ 延拓唯一 |

两者都叫反射，但作用相反：**前者制造正性，后者制造唯一性。**

我们的框架有什么、缺什么，现在可以说清楚了：

* **有**测度的正性（`bary_nonneg`）——这是 OS 的原料；
* **没有** OS 反射正性：正测度**不**自动给出 $\langle\Theta F,F\rangle\ge0$。
  （若 $\Theta$ 保测度，它只是自伴：$\langle F,\Theta G\rangle=\langle\Theta F,G\rangle$；
  正性是要额外加的**公理**，不是推论。）
* **有**尺度反射（`reflection_of_pointwise`，从热核的点态对称性推出）；
* **没有**时间反射，所以造不出 Hilbert 空间。

> **【可证伪 Q5】** 一个欧氏理论若其测度是正的但**不满足** OS 反射正性，
> 则不存在与它相容的幺正洛伦兹理论（没有 Hilbert 空间）。
> **判据**：先算欧氏 Schwinger 函数，再检验 OS 型的二次型是否非负；
> 若找到反例（正测度、OS 二次型有负特征值），则对应的洛伦兹理论必然不存在。
> 这是"构造性"判据，不是预言。

**一句话**：`bary_nonneg` 管的是"测度正 $\Rightarrow$ 正平均非负"，
OS 正性管的是"反射后的二次型非负"。**前者我们已经有了，后者是另一条公理。**
两者不能互相推出。



## 3. 量子引力

### 3.1 非主滤子 = 没有裸理论

【已证】`generate_not_principal`：`𝒰_s` 不是主滤子 —— 没有"最小元"。
用 RG 语言：**没有"裸理论"这种对象；只有一族尺度上的相容约束。**

### 3.2 与渐近安全的对照

渐近安全要求 UV 有固定点。我们的图景允许更弱的：**相容的滤子而无固定点**。

> **【可证伪 Q4】** 若 UV 完备**必须**经过固定点，则滤子图景是错的。
> **判据**：functional RG 数值里检查是否存在无固定点但满足有限交性质的 UV 轨迹族。

**诚实的标注**：这条最弱，依赖数值 RG 的具体实现。

---

## 4. 总结：哪些结论真的立得住

| 编号 | 结论 | 状态 | 强度 |
|---|---|---|---|
| — | ζ 完成 = Mellin − 极点；反射 = $t\mapsto t^{-1}$ | 【已证】 | **强**（数学定理） |
| — | 反射管两侧，刚性管带子 | 【已证】 | **强** |
| — | 正平均给不出负值；符号质量可以 | 【已证】 | **强** |
| Q2′ | 正求和法无法复现 $\zeta(-1)$（**不是**物理证伪） | 【已证】 | 中 |
| Q1 | 非负 Wigner ⟺ 正线性描述 | 【可证伪】 | 弱（≈ Hudson 定理重述） |
| Q3 | 对偶 + 因果性缺一不可 | 【可证伪】 | 中（可构造检验） |
| Q5 | 正测度但不满足 OS 正性 ⟹ 无幺正洛伦兹对应 | 【可证伪】 | 中 |
| Q4 | UV 完备不必有固定点 | 【可证伪】 | 弱 |

---

## 5. 我认为最重要的一条

**这套工作里真正的定理只有数学部分**：

* ζ 的完成就是热核的 Mellin 变换（`rfl` 级）；
* 极点项就是抵消项；
* 反射就是尺度反转，但它**不覆盖带子** —— 带子靠刚性。

物理上，这套框架是**正测度/统计层**的语言：它能描述"质量集中在哪"和"正线性平均"，
不能描述振幅叠加（干涉）。**它没有被 Casimir 证伪**——初版那个说法是错的，
因为导出的物理量不必是正线性泛函。

如果要往量子方向走，唯一的结构性改动是：**把非负测度换成符号测度**（`Charge`）。
这一步在数学上已经验证不破坏结构（线性、质量守恒都还在），只是允许了负值。

---

## 参考文献

- Hudson 定理：[有限维版本](https://www.osti.gov/biblio/20861553)、[离散 Wigner 非负性](http://xxx.itp.ac.cn/abs/quant-ph/0602001v1)
- Casimir 实验综述：[New developments in the Casimir effect](https://inspirebeta.net/literature/558120)
- 解析延拓：[Analytic continuation (Wikipedia)](https://en.wikipedia.org/wiki/Analytic_continuation)
- ζ 正则化：[Zeta function regularization (Wikipedia)](https://en.wikipedia.org/wiki/Zeta_function_regularization)
