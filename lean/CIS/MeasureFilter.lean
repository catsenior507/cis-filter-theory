import Mathlib
import CIS.MeasureModel

/-!
# 测度版：滤子层面的交换图、有限交性质、核

* **交换图**（文档 §5.2/§6）：`map_mem_theta` 是生成元层面；这里抬到 `Filter.map`。
* **有限交性质**：只需要 `theta_mono` + 「`B` 对交封闭」，不需要 `Θ_{U∩V}` 的精确等式。
* **核**：与积分版相反，点质量**就在**核里（上连续性给出反向，见文末说明）。
-/

universe u

namespace CIS

open MeasureTheory

/-- 基族沿 `p` 的像：`{p '' U | U ∈ B}`。注意 `B` 是「集合的集合」，所以要用
`Set.image p` 逐点作用，而不是 `p '' B`。 -/
def BasisImage {α β : Type u} (p : α → β) (B : Set (Set α)) : Set (Set β) :=
  {V | ∃ U ∈ B, V = p '' U}

namespace MassFamily

variable {α : Type u} [MeasurableSpace α]

/-- 推移把单个局部约束集送进目标约束集（集合层面）。 -/
theorem theta_image (S : MassFamily α) {β : Type u} [MeasurableSpace β]
    {p : α → β} (hp : Measurable p) {U : Set α} (hU : MeasurableSet (p '' U)) :
    (fun μ => Measure.map p μ) '' (S.theta U) ⊆ (S.map p hp).theta (p '' U) := by
  rintro _ ⟨μ, hμθ, rfl⟩
  exact S.map_mem_theta hp hμθ.1 hμθ hU

/-! ### 滤子层面的交换图 -/

variable {B : Set (Set α)}

/-- 目标侧的有限族可以拉回成源侧的有限族。 -/
theorem exists_preimage_family (S : MassFamily α) {β : Type u} [MeasurableSpace β]
    {p : α → β} (hp : Measurable p)
    (hmeas : ∀ U ∈ B, MeasurableSet (p '' U))
    (u : Finset (Set (Measure β)))
    (hu : ∀ V ∈ u, V ∈ (S.map p hp).theta '' (BasisImage p B)) :
    ∃ u₀ : Finset (Set (Measure α)),
      (∀ W ∈ u₀, W ∈ S.theta '' B) ∧
      ⋂₀ (u₀ : Set (Set (Measure α))) ⊆
        (Measure.map p) ⁻¹' (⋂₀ (u : Set (Set (Measure β)))) := by
  induction u using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert a u ha ih =>
      obtain ⟨V, ⟨U₀, hU₀B, rfl⟩, hVθ⟩ := hu a (Finset.mem_insert_self a u)
      obtain ⟨u₀, hu₀, hsub₀⟩ := ih fun V hV => hu V (Finset.mem_insert_of_mem hV)
      refine ⟨insert (S.theta U₀) u₀, ?_, ?_⟩
      · intro W hW
        rw [Finset.mem_insert] at hW
        rcases hW with rfl | hW
        · exact ⟨U₀, hU₀B, rfl⟩
        · exact hu₀ W hW
      · intro μ hμ
        rw [Finset.coe_insert, Set.sInter_insert] at hμ
        obtain ⟨hμ₁, hμ₂⟩ := hμ
        rw [Set.mem_preimage, Finset.coe_insert, Set.sInter_insert]
        refine ⟨?_, hsub₀ hμ₂⟩
        rw [← hVθ]
        exact S.map_mem_theta hp hμ₁.1 hμ₁ (hmeas U₀ hU₀B)

/-- **滤子层面的交换图**：`s` 处的强滤子沿 `p` 推进去，落在 `p(s)` 处的滤子里。

生成元逐个被送过去（`map_mem_theta`），于是整条滤子也被送过去。 -/
theorem map_filter_le (S : MassFamily α) {β : Type u} [MeasurableSpace β]
    {p : α → β} (hp : Measurable p)
    (hmeas : ∀ U ∈ B, MeasurableSet (p '' U)) :
    Filter.map (Measure.map p) (Filter.generate (S.theta '' B)) ≤
      Filter.generate ((S.map p hp).theta '' (BasisImage p B)) := by
  intro Y hY
  rw [Filter.mem_map]
  rw [Filter.mem_generate_iff] at hY ⊢
  obtain ⟨u, hu, hfin, hsub⟩ := hY
  obtain ⟨u₀, hu₀, hsub₀⟩ := S.exists_preimage_family hp hmeas hfin.toFinset
    (fun V hV => hu (hfin.mem_toFinset.mp hV))
  rw [hfin.coe_toFinset] at hsub₀
  exact ⟨u₀, hu₀, Finset.finite_toSet u₀, hsub₀.trans (Set.preimage_mono hsub)⟩

/-! ### 有限交性质 -/

omit [MeasurableSpace α] in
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

/-- **有限交性质**：每个 `Θ_W` 非空 ⟹ 任意有限多个 `Θ_U` 有公共成员。 -/
theorem theta_iInter_nonempty (S : MassFamily α) (hBne : B.Nonempty)
    (hB : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B)
    (hrich : ∀ W ∈ B, S.theta W ≠ ∅)
    {t : Set (Set α)} (ht : t ⊆ B) (hfin : t.Finite) :
    (⋂₀ (S.theta '' t)).Nonempty := by
  obtain ⟨W, hWB, hWsub⟩ := exists_basis_subset_sInter hBne hB ht hfin
  obtain ⟨μ, hμ⟩ := Set.nonempty_iff_ne_empty.mpr (hrich W hWB)
  refine ⟨μ, ?_⟩
  rw [Set.mem_sInter]
  rintro V ⟨U, hUt, rfl⟩
  exact S.theta_mono (fun x hx => (Set.mem_sInter.mp (hWsub hx)) U hUt) hμ

/-- 有限交性质 ⟺ 每个 `Θ_W` 非空。 -/
theorem fip_iff (S : MassFamily α) (hBne : B.Nonempty)
    (hB : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B) :
    (∀ W ∈ B, S.theta W ≠ ∅) ↔
      ∀ t ⊆ B, t.Finite → (⋂₀ (S.theta '' t)).Nonempty := by
  constructor
  · intro hrich t ht hfin
    exact S.theta_iInter_nonempty hBne hB hrich ht hfin
  · intro h W hW
    have hfin : ({W} : Set (Set α)).Finite := Set.finite_singleton W
    have hmem := h {W} (by simpa using hW) hfin
    rw [Set.image_singleton, Set.sInter_singleton] at hmem
    exact Set.Nonempty.ne_empty hmem

/-! ### 核：点质量就在核里

积分版里核是空的（`core_empty`）；测度版里核至少包含**点质量**：
只要 `μ {s} = F_C`，`μ` 就通过所有局部约束。这正是「质量向 s 收紧」的极限。 -/

/-- 质量压在 `s` 上的测度，通过一切把 `s` 包住的局部约束。 -/
theorem singleton_mem_theta (S : MassFamily α) {U : ℕ → Set α} {s : α}
    (hcover : (⋂ n, U n) = ({s} : Set α))
    {μ : Measure α} (hμ : μ ∈ S.F) (hs : μ ({s} : Set α) = S.FC) :
    ∀ n, μ ∈ S.theta (U n) := by
  intro n
  refine ⟨hμ, ?_⟩
  have hmem : s ∈ U n := by
    have hs' : s ∈ ⋂ n, U n := by rw [hcover]; exact Set.mem_singleton s
    exact Set.mem_iInter.mp hs' n
  have hsub : ({s} : Set α) ⊆ U n := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact hmem
  have h1 : μ ({s} : Set α) ≤ μ (U n) := measure_mono hsub
  have h2 : μ (U n) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
  rw [hs] at h1
  rw [S.total μ hμ] at h2
  exact le_antisymm h2 h1

end MassFamily

end CIS
