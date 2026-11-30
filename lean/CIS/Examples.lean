import Mathlib
import CIS.Basic

/-!
# 第 2 步：CIS 的例子与反例

对应 `CIS.md` 第 1.4 节的表格。

* `card_mk_of_isOpen_nonempty`：ℝ 中非空开集的基数是连续统
* `isCIS_real`：ℝ 的标准拓扑满足 CIS
* `largeOpenNeighborhoods_real`：在 ℝ 上「大」这个条件是**自动满足**的，
  于是 `B_s^κ` 就是全部开邻域、`D_s^κ` 就是普通邻域滤子 `N(s)`
* `not_isCIS_discrete`：同一个集合 ℝ 换成离散拓扑后 CIS 失败
-/

universe u

namespace CIS

/-- ℝ 中非空开集与全空间等势。 -/
theorem card_mk_of_isOpen_nonempty {U : Set ℝ} (hUo : IsOpen U) (hne : U.Nonempty) :
    Cardinal.mk U = Cardinal.mk ℝ := by
  obtain ⟨a, b, hab, hsub⟩ := hUo.exists_Ioo_subset hne
  refine le_antisymm ?_ ?_
  · calc Cardinal.mk ↥U ≤ Cardinal.mk ↥(Set.univ : Set ℝ) :=
          Cardinal.mk_le_mk_of_subset (Set.subset_univ U)
      _ = Cardinal.mk ℝ := Cardinal.mk_univ
  calc Cardinal.mk ℝ = Cardinal.continuum := Cardinal.mk_real
    _ = Cardinal.mk ↥(Set.Ioo a b) := (Cardinal.mk_Ioo_real hab).symm
    _ ≤ Cardinal.mk ↥U := Cardinal.mk_le_mk_of_subset hsub

/-- **ℝ 的标准拓扑满足 CIS**。

注意证明里完全没用到 `|U| = |V| = |S|` 这两个假设：ℝ 里只要两个开集非空，
交要么空、要么是非空开集、基数为连续统。 -/
theorem isCIS_real : IsCIS ℝ := by
  intro U V hUo hVo _ _
  by_cases hne : (U ∩ V).Nonempty
  · exact Or.inr (card_mk_of_isOpen_nonempty (hUo.inter hVo) hne)
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))

/-- 在 ℝ 上 `B_s^κ` 退化成**全部开邻域**：基数条件自动成立。 -/
theorem largeOpenNeighborhoods_real (x : ℝ) :
    LargeOpenNeighborhoods ℝ x = {U : Set ℝ | IsOpen U ∧ x ∈ U} := by
  ext U
  exact ⟨fun h => ⟨h.1, h.2.1⟩,
    fun h => ⟨h.1, h.2, card_mk_of_isOpen_nonempty h.1 ⟨x, h.2⟩⟩⟩

/-- **ℝ 的标准拓扑下 `D_s^κ = N(s)`**：CIS 的限制在这里什么也没筛掉。 -/
theorem largeFilter_real_eq_nhds (x : ℝ) : largeFilter ℝ x = nhds x := by
  have hle : nhds x ≤ largeFilter ℝ x := nhds_le_largeFilter x
  have hge : largeFilter ℝ x ≤ nhds x := by
    intro U hU
    obtain ⟨V, ⟨hxV, hVo⟩, hVU⟩ := (nhds_basis_opens x).mem_iff.mp hU
    rw [largeFilter_mem_iff]
    refine ⟨{V}, ?_, Set.finite_singleton V, ?_⟩
    · intro W hW
      rw [Set.mem_singleton_iff] at hW
      subst hW
      exact ⟨hVo, hxV, card_mk_of_isOpen_nonempty hVo ⟨x, hxV⟩⟩
    · simpa using hVU
  exact le_antisymm hge hle

/-- 交的基数是 1，不可能等于连续统。 -/
theorem mk_singleton_ne_mk_real (a : ℝ) :
    Cardinal.mk ↥({a} : Set ℝ) ≠ Cardinal.mk ℝ := by
  intro heq
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  have hsub : e.symm 0 = e.symm 1 := by
    refine Subtype.ext ?_
    exact (Set.mem_singleton_iff.mp (e.symm 0).2).trans
      (Set.mem_singleton_iff.mp (e.symm 1).2).symm
  exact zero_ne_one (e.symm.injective hsub)

/-- **不可数离散空间不满足 CIS**。

这里用的是同一个集合 ℝ 换离散拓扑：`U = (-∞,0] ∪ {1}` 与 `V = (0,∞) ∪ {1}`
都与 ℝ 等势，但交只有 `{1}`。 -/
theorem not_isCIS_discrete [DiscreteTopology ℝ] : ¬ IsCIS ℝ := by
  intro hcis
  set U : Set ℝ := Set.Iio 0 ∪ {1} with hUdef
  set V : Set ℝ := Set.Ioi 0 ∪ {1} with hVdef
  have hUo : IsOpen U := isOpen_discrete U
  have hVo : IsOpen V := isOpen_discrete V
  have hUc : Cardinal.mk ↥U = Cardinal.mk ℝ := by
    refine le_antisymm ?_ ?_
    · calc Cardinal.mk ↥U ≤ Cardinal.mk ↥(Set.univ : Set ℝ) :=
            Cardinal.mk_le_mk_of_subset (Set.subset_univ U)
        _ = Cardinal.mk ℝ := Cardinal.mk_univ
    calc Cardinal.mk ℝ = Cardinal.continuum := Cardinal.mk_real
      _ = Cardinal.mk ↥(Set.Iio (0 : ℝ)) := (Cardinal.mk_Iio_real 0).symm
      _ ≤ Cardinal.mk ↥U := by
        rw [hUdef]
        exact Cardinal.mk_le_mk_of_subset Set.subset_union_left
  have hVc : Cardinal.mk ↥V = Cardinal.mk ℝ := by
    refine le_antisymm ?_ ?_
    · calc Cardinal.mk ↥V ≤ Cardinal.mk ↥(Set.univ : Set ℝ) :=
            Cardinal.mk_le_mk_of_subset (Set.subset_univ V)
        _ = Cardinal.mk ℝ := Cardinal.mk_univ
    calc Cardinal.mk ℝ = Cardinal.continuum := Cardinal.mk_real
      _ = Cardinal.mk ↥(Set.Ioi (0 : ℝ)) := (Cardinal.mk_Ioi_real 0).symm
      _ ≤ Cardinal.mk ↥V := by
        rw [hVdef]
        exact Cardinal.mk_le_mk_of_subset Set.subset_union_left
  have hinter : U ∩ V = ({1} : Set ℝ) := by
    rw [hUdef, hVdef]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · linarith
      · exact h2
      · exact h1
      · exact h1
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inr rfl⟩
  rcases hcis U V hUo hVo hUc hVc with hd | hc
  · have hemp : U ∩ V = ∅ := Set.disjoint_iff_inter_eq_empty.mp hd
    rw [hinter] at hemp
    have hmem : (1 : ℝ) ∈ ({1} : Set ℝ) := Set.mem_singleton 1
    rw [hemp] at hmem
    exact hmem
  · rw [hinter] at hc
    exact mk_singleton_ne_mk_real 1 hc

end CIS
