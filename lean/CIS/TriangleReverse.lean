import Mathlib
import CIS.MeasureModel
import CIS.MeasureFilter
import CIS.Barycenter
import CIS.Triangle

/-!
# 三角形的反向：`𝒩(s) ≤ bary_* 𝒰_s`

正向（`bary_map_le_nhds`，见 `CIS/Triangle.lean`）说明推前滤子**包含**邻域滤子。
反向要求更强的东西：推前滤子不能比邻域滤子更细，也就是
「推前滤子的每个成员都是 `s` 的邻域」。

## 为什么需要「丰富性」

推前滤子的生成元是 `bary '' Θ_U`。若这些像**含有** `s` 的某个邻域，
那么滤子的任一成员（含有某个生成元）也就含有 `s` 的邻域，从而是邻域。反之则不成立：

> **反例**：取 `F = {δ_s}`（单条点质量）。则 `Θ_U = {δ_s}` 对一切 `U ∋ s` 成立，
> `bary '' Θ_U = {s}`，推前滤子 = `principal {s}`。`{s}` 不是 `s` 的邻域
> （在 ℝ 中），故 `𝒩(s) ≰ principal {s}` —— 反向失败。

所以反向必须假设：对每个 `U ∈ B`，`bary '' Θ_U` 含有 `s` 的一个邻域。
在这条假设下，"质量可以取凸组合"的模型（例如全部概率测度）是满足的：
`bary '' Θ_U = conv(U)`，而 `s ∈ U ⊆ conv(U)`。

## 证明里的一步

推前滤子的成员由**有限多个**生成元的交给出，而丰富性只针对**单个** `Θ_U`。
中间需要一条桥：`B` 对交封闭 ⟹ 有限交里能塞进一个基元素。
这就是 `exists_theta_subset_sInter`。
-/

universe u

namespace CIS

open MeasureTheory

namespace MassFamily

variable {α : Type u} [MeasurableSpace α]

/-- 有限多个生成元的交里，总能找到一个**单个**生成元。

这是反向证明的桥：正向用 `theta_mono` 把小集合推进大集合，
这里反过来，把"有限交"收缩成一个基元素。 -/
theorem exists_theta_subset_sInter (S : MassFamily α) {B : Set (Set α)}
    (hBne : B.Nonempty) (hB : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B)
    {t : Set (Set (Measure α))} (ht : t ⊆ S.theta '' B) (hfin : t.Finite) :
    ∃ U ∈ B, S.theta U ⊆ ⋂₀ t := by
  classical
  have key : ∀ (u : Finset (Set (Measure α))), (∀ V ∈ u, V ∈ S.theta '' B) →
      ∃ U ∈ B, S.theta U ⊆ ⋂₀ (u : Set (Set (Measure α))) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
        intro _
        obtain ⟨U, hU⟩ := hBne
        exact ⟨U, hU, by simp⟩
    | insert a u ha ih =>
        intro hu
        obtain ⟨Ua, hUaB, hUaθ⟩ := hu a (Finset.mem_insert_self a u)
        obtain ⟨W, hWB, hWsub⟩ := ih (fun V hV => hu V (Finset.mem_insert_of_mem hV))
        refine ⟨W ∩ Ua, hB W hWB Ua hUaB, ?_⟩
        intro μ hμ
        rw [Finset.coe_insert, Set.sInter_insert]
        refine ⟨?_, ?_⟩
        · have h1 : μ ∈ S.theta Ua := S.theta_mono Set.inter_subset_right hμ
          rwa [hUaθ] at h1
        · exact hWsub (S.theta_mono Set.inter_subset_left hμ)
  obtain ⟨U, hU, hUsub⟩ := key hfin.toFinset
    (fun V hV => ht (hfin.mem_toFinset.mp hV))
  exact ⟨U, hU, by rwa [hfin.coe_toFinset] at hUsub⟩

end MassFamily

/-- **三角形的反向**：在「丰富性」下，`𝒩(s) ≤ bary_* 𝒰_s`。

与正向合起来，`bary_* 𝒰_s = 𝒩(s)`。

`hrich` 说：每个 `bary '' Θ_U` 都含有 `s` 的一个邻域。
这是真实内容 —— 见文件头的反例：`F = {δ_s}` 时它不成立，反向也失败。 -/
theorem nhds_le_bary_map (S : MassFamily ℝ) {B : Set (Set ℝ)} {s : ℝ}
    (hBne : B.Nonempty) (hB : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B)
    (hrich : ∀ U ∈ B, ∃ W ∈ nhds s, W ⊆ (fun μ => bary μ) '' (S.theta U)) :
    nhds s ≤ Filter.map bary (Filter.generate (S.theta '' B)) := by
  intro Y hY
  rw [Filter.mem_map, Filter.mem_generate_iff] at hY
  obtain ⟨t, ht, hfin, hsub⟩ := hY
  obtain ⟨U, hUB, hUsub⟩ := S.exists_theta_subset_sInter hBne hB ht hfin
  obtain ⟨W, hW, hWsub⟩ := hrich U hUB
  refine Filter.mem_of_superset hW ?_
  intro x hx
  obtain ⟨μ, hμ, rfl⟩ := hWsub hx
  exact hsub (hUsub hμ)

end CIS
