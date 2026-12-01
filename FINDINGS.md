# 主要发现

本仓库是对 `CIS.md`（基于 CIS 拓扑与函数滤子的代数模型）的 Lean 4 形式化。
环境：Lean 4.33.1 + Mathlib v4.33.1，`lake build` 全绿，所有定理的
`#print axioms` 只有 `propext / Classical.choice / Quot.sound`（无 `sorryAx`）。

---

## 一、拓扑层

**1. CIS 对「真滤子」是多余的。**
`largeFilter_neBot` 证明 `𝒟_s^κ` 是真滤子，但完全没用到 `IsCIS` ——
只要每个大邻域都含 `s`，任何有限交就非空。CIS 的唯一作用是让 `B_s^κ`
对交封闭（`largeOpen_inter`），即有向性/基性质。
（`CIS/Basic.lean`）

**2. 在最标准的例子上，CIS 条件是真空的。**
ℝ 中任何非空开集都与 ℝ 等势（`card_mk_of_isOpen_nonempty`），于是
`B_s^κ` = 全部开邻域，`𝒟_s^κ = 𝒩(s)` **严格相等**（`largeFilter_real_eq_nhds`）。
即 α 阶段在最常用的空间上退化为恒等映射。
（`CIS/Examples.lean`）

**3. CIS 是拓扑性质，不是基数性质。**
同一个集合 ℝ：标准拓扑满足（`isCIS_real`），离散拓扑不满足
（`not_isCIS_discrete`，取 `U=(-∞,0]∪{1}`、`V=(0,∞)∪{1}`，交只有 `{1}`）。
（`CIS/Examples.lean`）

## 二、积分版强滤子（第一版形式化）

**4. 强约束其实是支撑集约束。**
在非负 + 严格正性下，`∫_U f = F_C = ∫_S f` ⟺ `supp f ⊆ U`
（`local_eq_total_iff` + `I_pos`）。由此得到精确的
`Θ_U^C ∩ Θ_V^C = Θ_{U∩V}^C`（`strongTheta_inter_eq`）。
文档 §10.1 担心的「有限交性质需独立假设」在非负情形归约为「每个 `Θ_W` 非空」。
（`CIS/Strong.lean`）

**5. 强滤子对测度数值完全不敏感。**
只要「零积分关系」一致，`μ` 与 `2μ` 给出同一个 `Θ` 族（`strongTheta_congr`）。
（`CIS/Strong.lean`）

## 三、模型论（关键转折）

**6. 逐点公理把 Lebesgue 排除在外。**
`indicator_singleton_ne_zero`：**任何** `AddIntegral` 的单点指示函数积分都非零。
而 Lebesgue 下它是零。所以逐点版 `I_pos` 只能由离散/原子测度满足。
（`CIS/Model.lean`）

**7. 换成测度表述后，模型建成。**
`MassFamily` = 总质量恒为 `F_C ≠ 0`（且有限）的测度族；`Θ_U = {μ | μ U = F_C}`。
`ofMass` 给出具体模型（所有质量 `F_C` 的测度），且**局部丰富**：
每个含点的 `W` 都有成员（`ofMass_theta_nonempty`）。
（`CIS/MeasureModel.lean`）

**8. 质量守恒 + 支撑搬移（文档 §5.2/§6 的交换图）。**
`map_mem_theta`：`μ ∈ Θ_U ⟹ p_*μ ∈ Θ_{p''U}`。总质量不变、支撑随映射走 ——
即「[-2,2] 上质量 2 ⟹ 与 x² 复合后 [0,4] 上仍是 2」。
`map_filter_le` 把它抬到滤子层面：`p_*𝒰_s ≤ 𝒰_{p(s)}`。
（`CIS/MeasureFilter.lean`）

**9. 有限交性质的条件可以明显减弱。**
测度版只需要「`B` 非空 + 对交封闭」+ 单调性 `theta_mono`，
**不需要** `Θ_U ∩ Θ_V = Θ_{U∩V}`，也不需要非负性/可积性/严格正性。
（`CIS/MeasureFilter.lean`）

**10. 核非空，且就是点质量。**
积分版 `core_empty`（核为空）在测度版不成立：`singleton_mem_theta` 证明
`μ{s} = F_C` 的测度通过一切局部约束。强滤子有明确极限 `F_C·δ_s`。
（`CIS/MeasureFilter.lean`）

## 四、从测度回到点（三角形第三条边）

**11. 重心是线性的（叠加性）。**
`bary_add`、`bary_smul`：`bary(μ+ν) = bary μ + bary ν`、`bary(c•μ) = c·bary μ`。
这是普通域模型没有、简单滤子模型也没有的东西 —— 质量可以线性叠加。
（`CIS/Barycenter.lean`）

**12. 局部化：重心回到 s 附近。**
`bary_mem_Icc`：`μ(Icc(s-ε,s+ε)) = 1 ⟹ |bary μ - s| ≤ ε`。
（`CIS/Barycenter.lean`）

**12b. 三角形闭合（交换图完成）。**
`bary_map_le_nhds`：把测度滤子沿重心推前，得到的滤子包含 `s` 的邻域滤子
$$\mathrm{bary}_*\,\mathcal U_s \;\le\; \mathcal N(s).$$
证明中有一个必需的细节：`U ⊆ Y` 推不出 `conv(U) ⊆ Y`，必须先用 `nhds` 的闭球基
把区间 `[s-ε,s+ε] ⊆ Y` 取出来，再取基元素 `U ⊆ [s-ε,s+ε]`。
（`CIS/Triangle.lean`）

**12c. 反向：需要「丰富性」，且它**不是**自动的。**
`nhds_le_bary_map`：若对每个 `U ∈ B`，`bary '' Θ_U` 含有 `s` 的某个邻域，则
$$\mathcal N(s) \;\le\; \mathrm{bary}_*\,\mathcal U_s .$$
两边合起来给出 `bary_* 𝒰_s = 𝒩(s)`。

关键在于：丰富性**不能**省掉。反例取 `F = {δ_s}`（单条点质量），则
`Θ_U = {δ_s}`、`bary '' Θ_U = {s}`，推前滤子 = `principal {s}`；而 `{s}` 在 ℝ 中
不是 `s` 的邻域，故 `𝒩(s) ≰ principal {s}` —— 反向失败。

证明里还需要一条桥：推前滤子的成员由**有限多个**生成元的交给出，而丰富性只针对
**单个** `Θ_U`；于是要证 `exists_theta_subset_sInter`（`B` 对交封闭 ⟹ 有限交里能
塞进一个基元素）。这正好是正向 `theta_mono` 的对偶方向。
（`CIS/TriangleReverse.lean`）

**13. `F_C` 固定带来的预紧性。**
质量守恒 + 支撑有界 ⟹ `|bary| ≤ R·F_C`，重心族有界、必有聚点。
这解释了「测度不收敛回某点，但积分仍能收敛」的机制：
**重心是从测度空间到一维的投影，它把高频振荡投影掉了**（Cesàro 型正则化）。

---

## 五、解析延拓（2026-12-01 新增）

**14. ζ 就是热核的 Mellin 变换——这是定义级的。**
Mathlib 里 `completedHurwitzZetaEven a s := ((hurwitzEvenFEPair a).Λ (s/2))/2`，
而 `Λ₀ s := mellin P.f_modif s`。于是
`completedRiemannZeta₀ s = mellin (hurwitzEvenFEPair 0).f_modif (s/2) / 2`，
形式化时是 `rfl`（`completedZeta₀_is_mellin`）。**不需要 `hasSum_mellin`。**

**15. 极点减除 = 重整化。**
`completedRiemannZeta s = completedRiemannZeta₀ s - 1/s - 1/(1-s)`：
两个极点项就是抵消项，减完 `completedRiemannZeta₀` 是整函数。
（`completedZeta_pole_subtraction`）

**16. 函数方程 = 尺度反转。**
`functional_equation_aux` 的证明注释原文是 `substitute t ↦ t⁻¹`：
$\mathcal Mf(k-s)=\varepsilon\cdot\mathcal Mf(s)$ 来自 Mellin 积分里的 $t\mapsto t^{-1}$。
对 ζ 是 $k=1/2,\varepsilon=1$，即 $s\mapsto1-s$。**紫外与红外是同一条等式的两端。**

**17. 反射 ≠ 延拓（纠正了一个真错误）。**
反射 $\sigma(s)=k-s$ 只把 $\{\operatorname{Re}s>k\}$ 映到 $\{\operatorname{Re}s<0\}$，
**中间带子 $0\le\operatorname{Re}s\le k$ 够不到**。
形式化为两条（`CIS/ScaleFamily.lean`）：
- `continuation_unique`：反射 + 右半平面数据 ⟹ 两侧唯一；
- `continuation_unique_analytic`：加整性（刚性）⟹ 单位定理补上带子 ⟹ 全平面唯一。

一句话：**反射管两侧，解析性管带子。**

**17b. 反射律不是公理，可以从热核推出来。**
`reflection_of_pointwise`：若热核满足点态对称性
$$f(1/t)=\varepsilon\,t^k f(t)\qquad(t>0),$$
则 $\mathcal Mf(k-s)=\varepsilon\,\mathcal Mf(s)$。
这是 theta 函数 $\theta(1/t)=t^{1/2}\theta(t)$ 的一般形式。
于是 `ScaleFamily.ofPointwise` 把反射律变成定理：
**尺度一致性 = 热核在尺度反转下的对称性。**

**17c. 反射够不到的那条带子，正好是临界带。**
对 ζ：$\mathcal M f$ 在 $\{\operatorname{Re}s>1\}$ 收敛，反射 $s\mapsto1-s$ 把它映到
$\{\operatorname{Re}s<0\}$。**够不到的正是 $0\le\operatorname{Re}s\le1$ —— 临界带。**
而 Riemann 假设恰恰住在这里。

结构上的结论：**函数方程（紫外/红外对偶）本身对零点的位置一无所知**——
它只要求零点关于 $\operatorname{Re}s=1/2$ 对称，任何满足这个对称性的构型都与它相容。
**对偶给对称性，不给位置；位置要由解析结构（刚性/因果性）来定。**

这条把 `continuation_unique`（反射管两侧）与 `continuation_unique_analytic`
（刚性管带子）的差别，翻译成了一句关于 RH 为何难的话。

**18. 正性是经典/量子的分界线。**
`bary_nonneg`（正平均给不出负值）⟹ 本框架描述的是**正测度/经典概率**层；
量子力学需要符号测度（Wigner 函数）。Casimir 力（吸引，已测）与 `bary_nonneg`
不能同时成立 ⟹ **本框架作为「真空的基本描述」被实验证伪**，只能是有效描述。
详见 `QUANTUM.md` 的 Q1–Q5 可证伪结论。

---

## 已知限制 / 待办

1. `bary_mem_Icc` 与 `bary_map_le_nhds` 带可积性假设（有界支撑下自动成立，但未证）。
2. 三角形只证了一个方向（`bary_* 𝒰_s ≤ 𝒩(s)`）；反向需要「丰富性」：每条非邻域
   都要有测度的重心落进去。
3. 测度版的**非主性**不能沿用积分版证明（核非空），需要新论证：
   每个基元素含 `s` 以外的点 ⟹ 有限交严格大于 `{F_C·δ_s}`。
4. `core` 的反向包含（核里只有点质量）需要测度的上连续性，
   Mathlib 里对应的引理名在本版本尚未确认（`measure_iInter_eq_iInf` 不存在）。
5. `bary` 的有界性/预紧性只做了推理，未形式化。

## 关于 `-1` 的例子

「给负一的虚数维度加微小波动，高次幂展开成环」的直觉是对的：
相位平均让第 `n` 项的贡献按 `1/n` 衰减。但 `∑1/n` 仍发散，
所以它只给出 Cesàro/Abel 意义下的求和，不足以让级数绝对收敛。
在测度框架里严格成立的版本是：`μ_N = (1/N)∑_{n≤N} δ_{x_n}` 不弱收敛，
但 `bary(μ_N) = (1/N)∑ x_n` 收敛（Cesàro 均值）。
