import Mathlib
import CIS.MeasureModel

/-!
# 核的精确刻画：`⋂ Θ_{Uₙ}` 就是「在 `s` 处有原子」的测度

之前我们只知道两条定性结论：

* `core_empty`（积分版）：原子测度不存在时核为空；
* `ofMass_theta_nonempty`（构造）：点质量给出非空核。

本文件把它们升级成**精确等式**。设 `U : ℕ → Set α` 递减、交为 `{s}`，则

$$\bigcap_n \Theta_{U_n} \;=\; \{\mu\in\mathcal F:\ \mu\{s\}=F_C\}.$$

证明只用一次测度上连续性（`tendsto_measure_iInter_atTop`）：
`μ(Uₙ)` 恒等于 `F_C`，故其极限 `μ(⋂Uₙ) = μ{s}` 也等于 `F_C`。

## 这条的意义

「核 = 在 `s` 处原子化的测度」把**滤子结构**与**测度的原子性**精确接了起来：
核的非空性就是「质量能不能整个压在一点上」。
在 Choquet 理论里，这正是"重心映射的极端点"的玩具版本。
-/

universe u

namespace CIS

open MeasureTheory Filter

variable {α : Type u} [MeasurableSpace α]

/-- **核的精确刻画**：沿递减到 `{s}` 的序列，局部约束的交恰是「在 `s` 处有质量 `F_C`」的测度。 -/
theorem MassFamily.theta_iInter_eq (S : MassFamily α) {U : ℕ → Set α} {s : α}
    (hmeas : ∀ n, MeasurableSet (U n)) (hmono : Antitone U)
    (hinter : (⋂ n, U n) = {s}) :
    ⋂ n, S.theta (U n) = {μ ∈ S.F | μ {s} = S.FC} := by
  ext μ
  constructor
  · -- ⊆：μ 在每个 Uₙ 上的质量都是 F_C，故极限 μ{s} 也是
    intro hμ
    have hmem : ∀ n, μ ∈ S.theta (U n) := Set.mem_iInter.mp hμ
    have hF : μ ∈ S.F := (hmem 0).1
    have hval : ∀ n, μ (U n) = S.FC := fun n => (hmem n).2
    refine ⟨hF, ?_⟩
    -- 上连续性
    have hnull : ∀ n, NullMeasurableSet (U n) μ := fun n => (hmeas n).nullMeasurableSet
    have hfin : ∃ n, μ (U n) ≠ ⊤ := by
      refine ⟨0, ?_⟩
      rw [hval 0]
      exact ne_of_lt S.FC_lt_top
    have htend := tendsto_measure_iInter_atTop (μ := μ) (s := U) hnull hmono hfin
    have htend' : Tendsto (fun n => μ (U n)) atTop (nhds (μ (⋂ n, U n))) := htend
    have hconst : (fun n => μ (U n)) = fun _ => S.FC := funext hval
    rw [hconst] at htend'
    have hlim : μ (⋂ n, U n) = S.FC :=
      tendsto_nhds_unique htend' tendsto_const_nhds
    rwa [hinter] at hlim
  · -- ⊇：μ{s} = F_C 且 {s} ⊆ Uₙ ⟹ μ(Uₙ) = F_C
    rintro ⟨hF, hs⟩
    have hsub : ∀ n, ({s} : Set α) ⊆ U n := by
      intro n x hx
      have hx' : x ∈ ⋂ n, U n := by rw [hinter]; exact hx
      exact Set.mem_iInter.mp hx' n
    refine Set.mem_iInter.mpr fun n => ⟨hF, ?_⟩
    refine le_antisymm ?_ ?_
    · rw [← S.total μ hF]
      exact measure_mono (Set.subset_univ _)
    · rw [← hs]
      exact measure_mono (hsub n)

end CIS
