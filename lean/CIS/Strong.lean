import Mathlib
import CIS.Basic

/-!
# 第 3、4 步：强滤子模型的代数结构

对应 `CIS.md` 第 8–11 节与第 19.2、20.2 节。

积分这里抽象成 `AddIntegral`：只保留加性、零函数给零积分、以及非负函数的严格正性。
这正是 `CIS.md` 第 15 节建议的做法（先不引入完整 Lebesgue 积分）。

主结果：
* `local_eq_total_iff` —— 第 9 节核心等价（原文第 15 节定理的真实版本）
* `strong_inter` —— 非负强函数族对「交」封闭，于是有限交性质不再是独立假设
* `supported_at` / `total_eq_singleton` —— 强滤子在点可分离空间上退化，见文件末尾说明
-/

universe u

namespace CIS

variable {α : Type u}

/-- 抽象积分：加性 + 非负严格的零判别。 -/
structure AddIntegral (α : Type u) where
  /-- 在每个可测集上的积分值 -/
  I : (α → ℝ) → Set α → ℝ
  /-- 函数可积性，对应 `MeasureTheory.Integrable`。

  真实模型里 `I f s` 只对可积的 `f` 与可测的 `s` 有意义；这里把可积性
  作为显式结构保留下来，而不是隐式假定。由 L¹ 的标准理论，`f ∈ L¹(μ)`
  自动给出「在任意可测区域上可积」。 -/
  Integrable : (α → ℝ) → Prop
  I_empty : ∀ f : α → ℝ, I f ∅ = 0
  I_union : ∀ (f : α → ℝ) {s t : Set α}, Disjoint s t → I f (s ∪ t) = I f s + I f t
  /-- 在零函数上积分为零 -/
  I_zero : ∀ (f : α → ℝ) {s : Set α}, (∀ x ∈ s, f x = 0) → I f s = 0
  /-- 非负函数积分为零 ⟹ 函数在该集合上处处为零（Lebesgue 版本里是几乎处处） -/
  I_pos : ∀ (f : α → ℝ), (∀ x, 0 ≤ f x) → ∀ {s : Set α}, I f s = 0 → ∀ x ∈ s, f x = 0

namespace AddIntegral

theorem disjoint_self_compl {α : Type u} (U : Set α) : Disjoint U (Set.univ \ U) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext x
  simp

variable (A : AddIntegral α)

/-- 整体积分 = 局部 + 补集。 -/
theorem I_compl (f : α → ℝ) (U : Set α) :
    A.I f Set.univ = A.I f U + A.I f (Set.univ \ U) := by
  have h := A.I_union f (disjoint_self_compl U)
  have hu : U ∪ (Set.univ \ U) = (Set.univ : Set α) := by
    ext x; simp
  rwa [hu] at h

/-- **第 9 节的核心等价**：整体积分恒为 `C` 时，局部积分等于 `C` 当且仅当补集积分为零。 -/
theorem local_eq_total_iff (f : α → ℝ) (C : ℝ) (U : Set α)
    (htot : A.I f Set.univ = C) :
    A.I f U = C ↔ A.I f (Set.univ \ U) = 0 := by
  have h := A.I_compl f U
  rw [htot] at h
  constructor
  · intro hU
    rw [hU] at h
    linarith
  · intro hc
    rw [hc] at h
    linarith

/-- **第 3 步的核心**：非负强函数族对交封闭。

`f` 在两个区域上各自拿到全部积分 `C`，则它在交集上也拿到 `C`。
证明只用「非负函数零积分 ⟹ 逐点为 0」，不需要任何测度论。 -/
theorem strong_inter (f : α → ℝ) (hpos : ∀ x, 0 ≤ f x) (C : ℝ)
    (htot : A.I f Set.univ = C) {U V : Set α}
    (hU : A.I f U = C) (hV : A.I f V = C) :
    A.I f (U ∩ V) = C := by
  have hzeroU : ∀ x ∈ Set.univ \ U, f x = 0 :=
    fun x hx => A.I_pos f hpos ((A.local_eq_total_iff f C U htot).mp hU) x hx
  have hzeroV : ∀ x ∈ Set.univ \ V, f x = 0 :=
    fun x hx => A.I_pos f hpos ((A.local_eq_total_iff f C V htot).mp hV) x hx
  have hset : Set.univ \ (U ∩ V) = (Set.univ \ U) ∪ (Set.univ \ V) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_inter_iff, Set.mem_union]
    tauto
  have hzero : ∀ x ∈ Set.univ \ (U ∩ V), f x = 0 := by
    intro x hx
    rw [hset] at hx
    exact hx.elim (fun h => hzeroU x h) (fun h => hzeroV x h)
  exact (A.local_eq_total_iff f C (U ∩ V) htot).mpr (A.I_zero f hzero)

/-- 补集积分为零 ⟹ 该点处函数为零。 -/
theorem eq_zero_of_not_mem (f : α → ℝ) (hpos : ∀ x, 0 ≤ f x) (C : ℝ)
    (htot : A.I f Set.univ = C) {U : Set α} (hU : A.I f U = C) {y : α} (hy : y ∉ U) :
    f y = 0 :=
  A.I_pos f hpos ((A.local_eq_total_iff f C U htot).mp hU) y (by simp [hy])

/-- 单调性：区域越大，能「拿到全部积分」的非负函数越多。

`U ⊆ V` 时 `Θ_U^C ⊆ Θ_V^C` —— 因为支撑集落在 `U` 里也就落在 `V` 里。 -/
theorem strong_mono {U V : Set α} (hUV : U ⊆ V) (f : α → ℝ) (hpos : ∀ x, 0 ≤ f x) (C : ℝ)
    (htot : A.I f Set.univ = C) (hU : A.I f U = C) :
    A.I f V = C := by
  have hzeroU : ∀ x ∈ Set.univ \ U, f x = 0 :=
    fun x hx => A.I_pos f hpos ((A.local_eq_total_iff f C U htot).mp hU) x hx
  have hzero : ∀ x ∈ Set.univ \ V, f x = 0 := by
    intro x hx
    apply hzeroU x
    have hxV : x ∉ V := by simpa using hx
    have hxU : x ∉ U := fun h => hxV (hUV h)
    simpa using hxU
  exact (A.local_eq_total_iff f C V htot).mpr (A.I_zero f hzero)

/-- **退化定理（第一形态）**：若每个与 `x` 不同的点都被某个「拿到全部积分」的区域排除，
则函数在所有那些点上为零 —— 支撑集被压进 `{x}`。 -/
theorem supported_at (f : α → ℝ) (hpos : ∀ x, 0 ≤ f x) (C : ℝ)
    (htot : A.I f Set.univ = C) {x : α}
    (hsep : ∀ y, y ≠ x → ∃ U : Set α, A.I f U = C ∧ y ∉ U) :
    ∀ y, y ≠ x → f y = 0 := by
  intro y hy
  obtain ⟨U, hU, hUy⟩ := hsep y hy
  exact A.eq_zero_of_not_mem f hpos C htot hU hUy

/-- **退化定理（第二形态）**：支撑集被压进 `{x}` 之后，整个积分只由 `{x}` 决定。
也就是说，强滤子描述的「分布」退化成 `x` 处的一个点质量，不再携带任何局部统计信息。 -/
theorem total_eq_singleton (f : α → ℝ) (hpos : ∀ x, 0 ≤ f x) (C : ℝ)
    (htot : A.I f Set.univ = C) {x : α}
    (hsep : ∀ y, y ≠ x → ∃ U : Set α, A.I f U = C ∧ y ∉ U) :
    A.I f Set.univ = A.I f ({x} : Set α) := by
  have hzero : ∀ y ∈ Set.univ \ ({x} : Set α), f y = 0 := by
    intro y hy
    have hyx : y ≠ x := by
      have : y ∉ ({x} : Set α) := hy.2
      simpa using this
    exact A.supported_at f hpos C htot hsep y hyx
  have h0 : A.I f (Set.univ \ ({x} : Set α)) = 0 := A.I_zero f hzero
  have h := A.I_compl f ({x} : Set α)
  rw [h0, add_zero] at h
  exact h

end AddIntegral

/-- **强约束只看得见「零积分」这一关系。**

两个积分只要在「积分为零」上一致，强函数集 `Θ_U^C` 就完全一样。
换句话说：强滤子对测度的具体数值完全不敏感（`μ` 与 `2μ` 给出同一个强滤子），
它只记得零测集结构。 -/
theorem strongTheta_congr (A B : AddIntegral α) (f : α → ℝ) (C : ℝ) {U : Set α}
    (hnull : ∀ (g : α → ℝ) (s : Set α), A.I g s = 0 ↔ B.I g s = 0)
    (hA : A.I f Set.univ = C) (hB : B.I f Set.univ = C) :
    A.I f U = C ↔ B.I f U = C := by
  rw [A.local_eq_total_iff f C U hA, B.local_eq_total_iff f C U hB]
  exact hnull f (Set.univ \ U)

/-- 强函数集 `Θ_U^C`（原文第 17 节）。 -/
def StrongTheta (F : Set (α → ℝ)) (A : AddIntegral α) (U : Set α) (C : ℝ) :
    Set (α → ℝ) :=
  {f | f ∈ F ∧ A.I f U = C}

/-- **第 4 步**：对非负强函数族，`Θ_U^C ∩ Θ_V^C ⊆ Θ_{U∩V}^C`。

于是 `CIS.md` 第 10.1 节担心的「有限交性质需要独立假设」，
在非负函数情形下对**已经落在强族里的函数**是自动的。 -/
theorem strongTheta_inter_subset (F : Set (α → ℝ)) (A : AddIntegral α) (C : ℝ)
    (hFtot : ∀ f ∈ F, A.I f Set.univ = C)
    (hFpos : ∀ f ∈ F, ∀ x, 0 ≤ f x)
    {U V : Set α} :
    StrongTheta F A U C ∩ StrongTheta F A V C ⊆ StrongTheta F A (U ∩ V) C := by
  intro f hf
  obtain ⟨hfF, hfU⟩ := hf.1
  obtain ⟨_, hfV⟩ := hf.2
  exact ⟨hfF, A.strong_inter f (hFpos f hfF) C (hFtot f hfF) hfU hfV⟩

/-- **第 4 步的精确形式**：`Θ_U^C ∩ Θ_V^C = Θ_{U∩V}^C`。

于是 `U ↦ Θ_U^C` 把「基族对交封闭」（CIS！）变成「函数集族对交封闭」，
强滤子的有限交性质只剩下一个条件：每个 `Θ_W^C` 非空。 -/
theorem strongTheta_inter_eq (F : Set (α → ℝ)) (A : AddIntegral α) (C : ℝ)
    (hFtot : ∀ f ∈ F, A.I f Set.univ = C)
    (hFpos : ∀ f ∈ F, ∀ x, 0 ≤ f x)
    {U V : Set α} :
    StrongTheta F A U C ∩ StrongTheta F A V C = StrongTheta F A (U ∩ V) C := by
  refine Set.Subset.antisymm (strongTheta_inter_subset F A C hFtot hFpos) ?_
  rintro f ⟨hfF, hfUV⟩
  exact ⟨⟨hfF, A.strong_mono Set.inter_subset_left f (hFpos f hfF) C (hFtot f hfF) hfUV⟩,
    ⟨hfF, A.strong_mono Set.inter_subset_right f (hFpos f hfF) C (hFtot f hfF) hfUV⟩⟩

end CIS

/-!
## 强函数族（按修正后的定义）

上面那一节是机器。这里把 `CIS.md` 的强模型按正确的落点写出来：

* 定义在**一个函数族** `F` 上，不是逐个函数各配一个常数；
* 其中每个 `f` 在**整个空间**上的积分都等于**同一个常数** `F_C`，且 `F_C ≠ 0`；
* 对含 `s` 的开集 `U`（取自基族 `B_s^κ`），要求 `∫_U f = F_C` 也成立；
* 于是每个 `f` 都是**处处有定义的全函数**，但它的积分质量被滤子逐步压进 `s` 附近。

这就是 `Θ_U` 序列：`U` 越靠近 `s`，能同时满足局部约束的函数越少。
-/

namespace CIS

/-- 强函数族：函数族 `F`、统一的总积分常数 `F_C ≠ 0`、以及非负性。 -/
structure StrongFamily (A : AddIntegral α) where
  /-- 函数族 `F = {f}` -/
  F : Set (α → ℝ)
  /-- 全空间上的统一积分值 `F_C` -/
  FC : ℝ
  /-- `F_C` 不是加法单位元 -/
  FC_ne_zero : FC ≠ 0
  /-- 每个 `f` 的全空间积分都等于 `F_C` -/
  total : ∀ f ∈ F, A.I f Set.univ = FC
  /-- 族里每个函数都在整个空间上 Lebesgue 可积（因而在每个可测区域上可积） -/
  inte : ∀ f ∈ F, A.Integrable f
  /-- 每个 `f` 非负（概率解释所需要的那一条） -/
  nonneg : ∀ f ∈ F, ∀ x, 0 ≤ f x

namespace StrongFamily

variable {A : AddIntegral α} (S : StrongFamily A)

/-- 局部约束集：在 `U` 上积分仍等于 `F_C` 的那些 `f ∈ F`。 -/
def theta (U : Set α) : Set (α → ℝ) := StrongTheta S.F A U S.FC

theorem mem_theta {U : Set α} {f : α → ℝ} :
    f ∈ S.theta U ↔ f ∈ S.F ∧ A.I f U = S.FC :=
  Iff.rfl

/-- 局部约束与区域反向单调：区域越小，能通过的函数越少。 -/
theorem theta_mono {U V : Set α} (hUV : U ⊆ V) : S.theta U ⊆ S.theta V := by
  rintro f ⟨hf, hfU⟩
  exact ⟨hf, A.strong_mono hUV f (S.nonneg f hf) S.FC (S.total f hf) hfU⟩

/-- **准确对交闭合**：`Θ_U ∩ Θ_V = Θ_{U∩V}`。

配合 CIS 让 `B_s^κ` 对交封闭，可知强族的有限交性质等价于
「每个基元素对应的 `Θ_W` 非空」这一条。 -/
theorem theta_inter_eq {U V : Set α} :
    S.theta U ∩ S.theta V = S.theta (U ∩ V) :=
  strongTheta_inter_eq S.F A S.FC S.total S.nonneg

/-- `Θ_W` 非空，就是「`F` 里有一个函数的支撑落在 `W` 内且总积分为 `F_C`」。 -/
theorem theta_nonempty_iff {W : Set α} :
    S.theta W ≠ ∅ ↔ ∃ f ∈ S.F, A.I f W = S.FC := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr h
    exact ⟨f, hf.1, hf.2⟩
  · rintro ⟨f, hf, hfW⟩ h
    have hmem : f ∈ S.theta W := ⟨hf, hfW⟩
    rw [h] at hmem
    exact hmem

/-- 一个函数在每给一个能把 `y` 排除掉的开集上都能拿到 `F_C`，则它在 `y` 处为零。 -/
theorem eq_zero_off {s : α} {f : α → ℝ} (hf : f ∈ S.F)
    (hsep : ∀ y, y ≠ s → ∃ U : Set α, A.I f U = S.FC ∧ y ∉ U) :
    ∀ y, y ≠ s → f y = 0 := by
  intro y hy
  obtain ⟨U, hU, hyU⟩ := hsep y hy
  exact A.eq_zero_of_not_mem f (S.nonneg f hf) S.FC (S.total f hf) hU hyU

/-- **核是空的** —— 「向点处收紧」的精确含义。

若点 `s` 本身没有质量（`∫_{s} f = 0`，Lebesgue 里恒成立），
而基族又能把 `s` 与任一点 `y` 分开，那么**没有任何 `f ∈ F`**
能同时通过所有局部约束：`⋂_{U} Θ_U = ∅`。

也就是说强滤子在每个有限阶段都非空（只要 `F` 在 `s` 附近足够丰富），
但它的全部约束没有公共解 —— 这正是「向点收紧、极限退化」的结构，
而不是「存在一个函数代表整个状态」。 -/
theorem core_empty {s : α} {f : α → ℝ} (hf : f ∈ S.F)
    (hs : A.I f ({s} : Set α) = 0)
    (hsep : ∀ y, y ≠ s → ∃ U : Set α, A.I f U = S.FC ∧ y ∉ U) :
    False := by
  have hzero : ∀ y ∈ Set.univ \ ({s} : Set α), f y = 0 := by
    intro y hy
    have hys : y ≠ s := by
      have : y ∉ ({s} : Set α) := hy.2
      simpa using this
    exact S.eq_zero_off hf hsep y hys
  have h0 : A.I f (Set.univ \ ({s} : Set α)) = 0 := A.I_zero f hzero
  have h := A.I_compl f ({s} : Set α)
  rw [h0, add_zero] at h
  have htot0 : A.I f Set.univ = 0 := by
    rw [h, hs]
  exact S.FC_ne_zero (by rw [← S.total f hf]; exact htot0)

/-- 滤子只会用到可积函数：`Θ_U` 的每个成员都在全空间上可积。 -/
theorem theta_integrable {U : Set α} {f : α → ℝ} (hf : f ∈ S.theta U) :
    A.Integrable f :=
  S.inte f hf.1

/-! ### 有限交性质：归纳补完

`B` 是基族（在 CIS 空间里就是 `B_s^κ`）。只用到两条：`B` 非空、`B` 对交封闭。
**不需要**「大」这个基数条件。 -/

variable {B : Set (Set α)}

/-- 有限个基元素的交仍被某个基元素包含。 -/
theorem exists_basis_subset_sInter (hBne : B.Nonempty)
    (hB : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B)
    {t : Set (Set α)} (ht : t ⊆ B) (hfin : t.Finite) :
    ∃ W ∈ B, W ⊆ ⋂₀ t := by
  classical
  have key : ∀ (u : Finset (Set α)), (∀ U ∈ u, U ∈ B) →
      ∃ W ∈ B, W ⊆ ⋂₀ (u : Set (Set α)) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro _
        obtain ⟨W, hW⟩ := hBne
        exact ⟨W, hW, by simp⟩
    | insert a u ha ih =>
        intro hu
        obtain ⟨W, hWB, hWsub⟩ := ih (fun U hU => hu U (Finset.mem_insert_of_mem hU))
        refine ⟨W ∩ a, hB W hWB a (hu a (Finset.mem_insert_self a u)), ?_⟩
        rw [Finset.coe_insert, Set.sInter_insert]
        exact fun x hx => ⟨hx.2, hWsub hx.1⟩
  obtain ⟨W, hWB, hWsub⟩ := key hfin.toFinset (fun U hU => ht (hfin.mem_toFinset.mp hU))
  exact ⟨W, hWB, by rwa [hfin.coe_toFinset] at hWsub⟩

/-- **有限交性质**：只要每个 `Θ_W` 非空，任意有限多个 `Θ_U` 就有公共成员。 -/
theorem theta_iInter_nonempty (hBne : B.Nonempty)
    (hB : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B)
    (hrich : ∀ W ∈ B, S.theta W ≠ ∅)
    {t : Set (Set α)} (ht : t ⊆ B) (hfin : t.Finite) :
    (⋂₀ (S.theta '' t)).Nonempty := by
  obtain ⟨W, hWB, hWsub⟩ := exists_basis_subset_sInter hBne hB ht hfin
  obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr (hrich W hWB)
  refine ⟨f, ?_⟩
  rw [Set.mem_sInter]
  rintro V ⟨U, hUt, rfl⟩
  exact S.theta_mono (fun x hx => (Set.mem_sInter.mp (hWsub hx)) U hUt) hf

/-- **`CIS.md` 第 10.1 节的答案**：有限交性质 ⟺ 每个 `Θ_W` 非空。

左边是文档里那个「对任意有限个 `U_1,…,U_n` 都有 `⋂ Θ_{U_i} ≠ ∅`」，
右边是单个条件。证明只用 `B` 对交封闭（CIS 给的那一条）与非负性。 -/
theorem fip_iff (hBne : B.Nonempty) (hB : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B) :
    (∀ W ∈ B, S.theta W ≠ ∅) ↔
      ∀ t ⊆ B, t.Finite → (⋂₀ (S.theta '' t)).Nonempty := by
  constructor
  · intro hrich t ht hfin
    exact S.theta_iInter_nonempty hBne hB hrich ht hfin
  · intro h W hW
    have hfin : ({W} : Set (Set α)).Finite := Set.finite_singleton W
    have := h {W} (by simpa using hW) hfin
    rw [Set.image_singleton, Set.sInter_singleton] at this
    exact Set.Nonempty.ne_empty this

/-! ### 严格下降

`U ⊆ V` 时 `Θ_U ⊆ Θ_V`（`theta_mono`）。要严格，必须额外要求 `F` 里有
「支撑在 `V` 内、且在 `V\U` 的某点上非零」的函数 —— 这是 `C_c^∞` 的抽象对应。
**现有公理（非负 + 可积 + 统一总积分）不够**：若 `F` 里所有函数都支撑在同一个
小集合上，所有 `Θ_U` 就会彼此相等。 -/

/-- 最弱形式：只针对具体的一对 `(U,V)` 和一个点 `y ∉ U` 提要求。

注意**不需要**假设 `y ∈ V`：函数支撑在 `V` 内且 `f y ≠ 0` 已经蕴含 `y ∈ V`。 -/
theorem theta_ssubset_of_point {U V : Set α} (hUV : U ⊆ V) {y : α}
    (hyU : y ∉ U)
    (hy : ∃ f ∈ S.F, (∀ x, x ∉ V → f x = 0) ∧ f y ≠ 0) :
    S.theta U ⊆ S.theta V ∧ S.theta U ≠ S.theta V := by
  obtain ⟨f, hfF, hfsup, hfy⟩ := hy
  have hfV : f ∈ S.theta V :=
    ⟨hfF, (A.local_eq_total_iff f S.FC V (S.total f hfF)).mpr
      (A.I_zero f (fun x hx => hfsup x (by simpa using hx)))⟩
  refine ⟨S.theta_mono hUV, fun heq => ?_⟩
  have hfU : f ∈ S.theta U := heq.symm ▸ hfV
  have hzero : A.I f (Set.univ \ U) = 0 :=
    (A.local_eq_total_iff f S.FC U (S.total f hfF)).mp hfU.2
  exact hfy (A.I_pos f (S.nonneg f hfF) hzero y (by simp [hyU]))

/-- 全局版本：`F` 对每个区域和每个点，都有一支「支撑在区域内、该点非零」的函数。 -/
def Spread (S : StrongFamily A) : Prop :=
  ∀ (V : Set α) (y : α), ∃ f ∈ S.F, (∀ x, x ∉ V → f x = 0) ∧ f y ≠ 0

/-- 在 `Spread` 下，`Θ` 沿区域**严格**单调递增：区域真的变大，可用的函数就真的变多。 -/
theorem theta_ssubset_of_spread (hsp : S.Spread) {U V : Set α} (hUV : U ⊆ V) {y : α}
    (hyU : y ∉ U) :
    S.theta U ⊆ S.theta V ∧ S.theta U ≠ S.theta V :=
  S.theta_ssubset_of_point hUV hyU (hsp V y)

/-! ### 非主性

`𝒰_s^C := Filter.generate (Θ '' B)`。前面已证：

* `fip_iff`：它非空（proper）当且仅当每个 `Θ_W` 非空；
* `core_empty`：`s` 无质量 + 基族分离点 ⟹ 没有函数同时属于所有 `Θ_U`。

两者一合，就得到非主性：若 `𝒰 = principal X`，则 `X` 落在每个 `Θ_U` 里，
于是 `X` 的任一元素都属于所有 `Θ_U`，与 `core_empty` 矛盾，故 `X = ∅`；
但空集不可能属于 `𝒰`（FIP），矛盾。
-/

/-- 有限交性质，**函数族一侧**：任意有限多个 `Θ_U` 都有公共成员。

上一版按 `B` 的有限子集陈述（`theta_iInter_nonempty`）。这里允许族里出现
同一个 `Θ` 的重复、或者不指明是哪一个 `U` 给出的 —— 证明对族做归纳，
每一步从 `t ⊆ Θ '' B` 里取出一个具体原像，不需要经典选择。 -/
theorem theta_iInter_image_nonempty (hBne : B.Nonempty)
    (hB : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B)
    (hrich : ∀ W ∈ B, S.theta W ≠ ∅)
    {t : Set (Set (α → ℝ))} (ht : t ⊆ S.theta '' B) (hfin : t.Finite) :
    (⋂₀ t).Nonempty := by
  classical
  have key : ∀ (u : Finset (Set (α → ℝ))), (∀ V ∈ u, V ∈ S.theta '' B) →
      ∃ W ∈ B, S.theta W ⊆ ⋂₀ (u : Set (Set (α → ℝ))) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro _
        obtain ⟨W, hW⟩ := hBne
        exact ⟨W, hW, by simp⟩
    | insert a u ha ih =>
        intro hu
        obtain ⟨Ua, hUaB, hUaθ⟩ := hu a (Finset.mem_insert_self a u)
        obtain ⟨W, hWB, hWsub⟩ := ih (fun V hV => hu V (Finset.mem_insert_of_mem hV))
        refine ⟨W ∩ Ua, hB W hWB Ua hUaB, ?_⟩
        intro g hg
        rw [Finset.coe_insert, Set.sInter_insert]
        refine ⟨?_, ?_⟩
        · have hgt : g ∈ S.theta Ua := S.theta_mono Set.inter_subset_right hg
          rwa [hUaθ] at hgt
        · exact hWsub (S.theta_mono Set.inter_subset_left hg)
  obtain ⟨W, hWB, hWsub⟩ := key hfin.toFinset (fun V hV => ht (hfin.mem_toFinset.mp hV))
  obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr (hrich W hWB)
  refine ⟨f, ?_⟩
  rw [← hfin.coe_toFinset]
  exact hWsub hf

/-- **非主性**：`𝒰_s^C` 不是任何主滤子。

此时它没有最小元素，结构与 `ℕ` 上的 Fréchet 滤子同型：
每个有限阶段都非空，但不存在一个「最小的状态集合」。

注意分离条件只需要是**空间**意义下的 `y ∉ U`：`f ∈ Θ_U` 已经蕴含
`∫_U f = F_C`，不需要在假设里重复。 -/
theorem generate_not_principal {s : α} (hBne : B.Nonempty)
    (hB : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B)
    (hrich : ∀ W ∈ B, S.theta W ≠ ∅)
    (hatom : ∀ f ∈ S.F, A.I f ({s} : Set α) = 0)
    (hsep : ∀ y, y ≠ s → ∃ U ∈ B, y ∉ U)
    {X : Set (α → ℝ)} :
    Filter.generate (S.theta '' B) ≠ Filter.principal X := by
  intro heq
  -- properness：空集不属于 𝒰
  have hfip : ∀ t ⊆ S.theta '' B, t.Finite → (⋂₀ t).Nonempty :=
    fun t ht hfin => S.theta_iInter_image_nonempty hBne hB hrich ht hfin
  -- 若 𝒰 = principal X，则 X 被每个生成元 Θ_U 包含
  have hXsub : ∀ U ∈ B, X ⊆ S.theta U := by
    intro U hU
    have hgen : S.theta U ∈ Filter.generate (S.theta '' B) := by
      rw [Filter.mem_generate_iff]
      refine ⟨{S.theta U}, ?_, Set.finite_singleton _, by simp⟩
      rintro V rfl
      exact ⟨U, hU, rfl⟩
    have hX : S.theta U ∈ Filter.principal X := heq ▸ hgen
    rwa [Filter.mem_principal] at hX
  have hXmem : X ∈ Filter.generate (S.theta '' B) :=
    heq.symm ▸ Filter.mem_principal.mpr (subset_refl X)
  -- 于是 X 的任一元素都属于所有 Θ_U，被 core_empty 排除
  have hXempty : X = ∅ := by
    by_contra hne
    obtain ⟨f, hf⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨U₀, hU₀⟩ := hBne
    have hfF : f ∈ S.F := (hXsub U₀ hU₀ hf).1
    refine S.core_empty hfF (hatom f hfF) (fun y hy => ?_)
    obtain ⟨U, hUB, hyU⟩ := hsep y hy
    exact ⟨U, (hXsub U hUB hf).2, hyU⟩
  -- 但空集不属于一个真滤子
  have hempty : (∅ : Set (α → ℝ)) ∉ Filter.generate (S.theta '' B) := by
    intro hmem
    rw [Filter.mem_generate_iff] at hmem
    obtain ⟨t, ht, hfin, hsub⟩ := hmem
    obtain ⟨f, hf⟩ := hfip t ht hfin
    exact hsub hf
  rw [hXempty] at hXmem
  exact hempty hXmem

end StrongFamily

end CIS
