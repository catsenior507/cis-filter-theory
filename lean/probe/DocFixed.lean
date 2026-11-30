import Mathlib

universe u

/-! ### 13. CIS 空间定义 —— 修正版

原文档写作 `Cardinal.mk (U ∩ V)`，Lean 在期望类型 `Type u` 下
把 `∩` 解析成 `Inter (Type u)`，报 synthInstanceFailed。
必须显式写 coercion `↥(U ∩ V)`。 -/

/-- CIS: Cardinality-Intersection Stability -/
def IsCIS (S : Type u) [TopologicalSpace S] : Prop :=
  ∀ U V : Set S,
    IsOpen U →
    IsOpen V →
    Cardinal.mk U = Cardinal.mk S →
    Cardinal.mk V = Cardinal.mk S →
    Disjoint U V ∨
      Cardinal.mk (↥(U ∩ V)) = Cardinal.mk S

/-- 含有指定点、且与整个空间等势的开邻域 -/
def LargeOpenNeighborhoods
    (S : Type u) [TopologicalSpace S]
    (x : S) : Set (Set S) :=
  {U | IsOpen U ∧ x ∈ U ∧
    Cardinal.mk U = Cardinal.mk S}

/-! ### 14. CIS 邻域交稳定性 -/

theorem cis_neighborhood_inter
    {S : Type u}
    [TopologicalSpace S]
    (hcis : IsCIS S)
    (x : S)
    {U V : Set S}
    (hU : U ∈ LargeOpenNeighborhoods S x)
    (hV : V ∈ LargeOpenNeighborhoods S x) :
    U ∩ V ∈ LargeOpenNeighborhoods S x := by
  rcases hU with ⟨hUopen, hxU, hUcard⟩
  rcases hV with ⟨hVopen, hxV, hVcard⟩

  have hnonempty : ¬ Disjoint U V := by
    intro hd
    have hx : x ∈ U ∩ V := ⟨hxU, hxV⟩
    exact (Set.disjoint_left.mp hd) hxU hxV

  have hlarge :=
    hcis U V hUopen hVopen hUcard hVcard

  rcases hlarge with hdisj | hcard
  · exact False.elim (hnonempty hdisj)
  · exact ⟨hUopen.inter hVopen,
      ⟨hxU, hxV⟩, hcard⟩

/-! ### 15. 抽象积分的可加性 -/

def IntegralLike (α : Type u) :=
  Set α → ℝ

theorem local_eq_total_iff_complement_zero
    {α : Type u}
    (I : IntegralLike α)
    (S U : Set α)
    (C : ℝ)
    (hadd : I U + I (S \ U) = I S)
    (htotal : I S = C) :
    I U = C ↔ I (S \ U) = 0 := by
  constructor
  · intro h
    rw [htotal] at hadd
    rw [h] at hadd
    linarith
  · intro h
    rw [htotal] at hadd
    rw [h] at hadd
    linarith

/-! ### 16-18. 强函数族 / 集合 / 滤子推前 -/

def StrongFamily
    {α : Type u}
    (F : Set (α → ℝ))
    (I : (α → ℝ) → ℝ)
    (C : ℝ) : Prop :=
  ∀ f ∈ F, I f = C

def StrongTheta
    {α : Type u}
    (F : Set (α → ℝ))
    (I : (α → ℝ) → Set α → ℝ)
    (U : Set α)
    (C : ℝ) : Set (α → ℝ) :=
  {f | f ∈ F ∧ I f U = C}

def WeakTheta
    {α : Type u}
    (F : Set (α → ℝ))
    (I : (α → ℝ) → Set α → ℝ)
    (U : Set α) : Set (α → ℝ) :=
  {f | f ∈ F ∧ I f U ≠ 0}

def FunctionFilterPushforward
    {α β : Type u}
    (P : α → β)
    (F : Filter α) : Filter β :=
  Filter.map P F

/-! ### 附加检查：文档 1.2 节的断言 —— `S` 本身属于该邻域族（基非空）。 -/

example (S : Type u) [TopologicalSpace S] (x : S) :
    (Set.univ : Set S) ∈ LargeOpenNeighborhoods S x := by
  refine ⟨isOpen_univ, Set.mem_univ x, ?_⟩
  exact Cardinal.mk_congr (Equiv.Set.univ S)
