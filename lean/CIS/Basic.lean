import Mathlib

/-!
# 第 1 步：CIS 空间与分点邻域滤子

对应 `CIS.md` 第 1 节与第 19.1 节。

* `IsCIS`：CIS 条件（基数交稳定）
* `LargeOpenNeighborhoods`：与全空间等势的开邻域族 `B_s^κ`
* `largeFilter`：由 `B_s^κ` 生成的滤子 `D_s^κ`
* `largeFilter_neBot`：它是真滤子（CIS 只在这里被用到）
* `nhds_le_largeFilter`：`D_s^κ ⊆ N(s)`（滤子序下即 `𝓝 x ≤ D_s^κ`）
* `largeFilter_ne_of_exists`：只要有一个大邻域不含 `y`，`D_x ≠ D_y`
-/

universe u

namespace CIS

open Filter

variable {S : Type u}

/-- CIS 条件：两个与全空间等势的开集，其交要么为空，要么仍与全空间等势。 -/
def IsCIS (S : Type u) [TopologicalSpace S] : Prop :=
  ∀ U V : Set S, IsOpen U → IsOpen V →
    Cardinal.mk U = Cardinal.mk S → Cardinal.mk V = Cardinal.mk S →
    Disjoint U V ∨ Cardinal.mk ↥(U ∩ V) = Cardinal.mk S

/-- 含指定点、且与整个空间等势的开邻域族。 -/
def LargeOpenNeighborhoods (S : Type u) [TopologicalSpace S] (x : S) : Set (Set S) :=
  {U | IsOpen U ∧ x ∈ U ∧ Cardinal.mk U = Cardinal.mk S}

variable [TopologicalSpace S]

@[simp]
theorem mem_largeOpenNeighborhoods {x : S} {U : Set S} :
    U ∈ LargeOpenNeighborhoods S x ↔
      IsOpen U ∧ x ∈ U ∧ Cardinal.mk U = Cardinal.mk S :=
  Iff.rfl

/-- 全空间本身属于该族：所以它不是空的。 -/
theorem largeOpen_univ_mem (x : S) : (Set.univ : Set S) ∈ LargeOpenNeighborhoods S x :=
  ⟨isOpen_univ, Set.mem_univ x, Cardinal.mk_univ⟩

theorem largeOpen_nonempty (x : S) : (LargeOpenNeighborhoods S x).Nonempty :=
  ⟨Set.univ, largeOpen_univ_mem x⟩

/-- **CIS 的全部作用**：大邻域族对交封闭。 -/
theorem largeOpen_inter (hcis : IsCIS S) {x : S} {U V : Set S}
    (hU : U ∈ LargeOpenNeighborhoods S x) (hV : V ∈ LargeOpenNeighborhoods S x) :
    U ∩ V ∈ LargeOpenNeighborhoods S x := by
  obtain ⟨hUo, hxU, hUc⟩ := hU
  obtain ⟨hVo, hxV, hVc⟩ := hV
  rcases hcis U V hUo hVo hUc hVc with hd | hc
  · have hbot : U ∩ V = ∅ := by
      rw [Set.disjoint_iff_inter_eq_empty] at hd
      exact hd
    exact absurd hbot (Set.Nonempty.ne_empty ⟨x, hxU, hxV⟩)
  · exact ⟨hUo.inter hVo, ⟨hxU, hxV⟩, hc⟩

/-- 由 `B_s^κ` 生成的滤子 `D_s^κ`。 -/
def largeFilter (S : Type u) [TopologicalSpace S] (x : S) : Filter S :=
  Filter.generate (LargeOpenNeighborhoods S x)

theorem largeFilter_mem_iff {x : S} {U : Set S} :
    U ∈ largeFilter S x ↔
      ∃ t ⊆ LargeOpenNeighborhoods S x, t.Finite ∧ ⋂₀ t ⊆ U :=
  Filter.mem_generate_iff

/-- 滤子的每个成员都含 `x`。 -/
theorem mem_largeFilter_of_mem (x : S) {U : Set S} (hU : U ∈ largeFilter S x) : x ∈ U := by
  rw [largeFilter_mem_iff] at hU
  obtain ⟨t, ht, -, hsub⟩ := hU
  exact hsub (Set.mem_sInter.mpr fun W hW => (ht hW).2.1)

theorem largeOpen_subset_largeFilter (x : S) {U : Set S}
    (hU : U ∈ LargeOpenNeighborhoods S x) : U ∈ largeFilter S x := by
  rw [largeFilter_mem_iff]
  exact ⟨{U}, by simpa using hU, Set.finite_singleton U, by simp⟩

/-- **第 1 步的主定理**：`D_s^κ` 是真滤子。

注意：这一步**不需要** CIS —— 只要每个成员都含 `x`，任意有限交就非空。
CIS 的真正作用在下一条：它保证 `B_s^κ` 是有向的（对交封闭），从而是一个滤子基。 -/
theorem largeFilter_neBot (x : S) : (largeFilter S x).NeBot := by
  rw [largeFilter, Filter.generate_neBot_iff]
  intro t ht _
  exact ⟨x, Set.mem_sInter.mpr fun W hW => (ht hW).2.1⟩

/-- `D_s^κ ⊆ N(s)`。 -/
theorem nhds_le_largeFilter (x : S) : nhds x ≤ largeFilter S x := by
  intro U hU
  rw [largeFilter_mem_iff] at hU
  obtain ⟨t, ht, hfin, hsub⟩ := hU
  have hopen : IsOpen (⋂₀ t) := hfin.isOpen_sInter fun W hW => (ht hW).1
  have hx : x ∈ ⋂₀ t := Set.mem_sInter.mpr fun W hW => (ht hW).2.1
  exact Filter.mem_of_superset (hopen.mem_nhds hx) hsub

/-- 第 19.3 节：只要有某个大邻域含 `x` 而不含 `y`，两个滤子就不同。 -/
theorem largeFilter_ne_of_exists {x y : S}
    (h : ∃ U ∈ LargeOpenNeighborhoods S x, y ∉ U) :
    largeFilter S x ≠ largeFilter S y := by
  obtain ⟨U, hU, hyU⟩ := h
  intro heq
  have hUy : U ∈ largeFilter S y := heq ▸ (largeOpen_subset_largeFilter x hU)
  exact hyU (mem_largeFilter_of_mem y hUy)

end CIS
