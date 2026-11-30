import Mathlib
import CIS.MeasureModel
import CIS.MeasureFilter
import CIS.Barycenter

/-!
# 三角形的闭合：重心把测度滤子送回邻域滤子

三段齐了：

```
点 s ──α──▶ 邻域滤子 𝒟_s ──β──▶ 测度滤子 𝒰_s ──bary──▶ 点
```

这里补最后一段：把 `𝒰_s` 沿 `bary` 推前，得到的滤子**包含** `s` 的邻域滤子
（滤子序下更细）。

直观：`Θ_U` 里的每条测度把全部质量压在 `U` 里，`U` 又落在某个以 `s` 为中心的
对称区间内，于是 `bary` 把 `Θ_U` 整个送进那个区间；而任给 `s` 的邻域 `Y`，
总有一个闭球 `[s-ε, s+ε] ⊆ Y`，再取基元素 `U ⊆ [s-ε,s+ε]` 即可。

> 注意「凸性」这一步是必需的：`U ⊆ Y` 本身推不出 `conv(U) ⊆ Y`，
> 必须先把 `Y` 换成它内部的**凸**邻域（区间）。

反过来（推前滤子 ⊆ 邻域滤子）需要「丰富性」：每条非邻域都要有测度的重心落进去。
这里未证。
-/

universe u

namespace CIS

open MeasureTheory

/-- **三角形的闭合**：`bary_* 𝒰_s` 包含 `𝒩(s)`。

假设：
* `F` 里每条测度都是概率测度，且 `x ↦ x`、`x ↦ |x - s|` 可积；
* `B` 里有任意小的、以 `s` 为中心的对称区间。
-/
theorem bary_map_le_nhds (S : MassFamily ℝ) {B : Set (Set ℝ)} {s : ℝ}
    (hprob : ∀ μ ∈ S.F, μ Set.univ = 1)
    (hint : ∀ μ ∈ S.F, Integrable (fun x : ℝ => x) μ)
    (hint' : ∀ μ ∈ S.F, Integrable (fun x : ℝ => |x - s|) μ)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ U ∈ B, U ⊆ Set.Icc (s - ε) (s + ε)) :
    Filter.map bary (Filter.generate (S.theta '' B)) ≤ nhds s := by
  intro Y hY
  rw [Filter.mem_map]
  -- 先把一个闭球取到 `Y` 里面
  obtain ⟨ε, hεpos, hεY⟩ := (Metric.nhds_basis_closedBall (x := s)).mem_iff.mp hY
  rw [Real.closedBall_eq_Icc] at hεY
  obtain ⟨U, hUB, hUε⟩ := hconv ε hεpos
  rw [Filter.mem_generate_iff]
  refine ⟨{S.theta U}, ?_, Set.finite_singleton _, ?_⟩
  · rintro W rfl
    exact ⟨U, hUB, rfl⟩
  · intro μ hμ
    rw [Set.sInter_singleton] at hμ
    rw [Set.mem_preimage]
    have hFC1 : S.FC = 1 := by
      rw [← S.total μ hμ.1]
      exact hprob μ hμ.1
    -- `μ` 的质量全在 `U ⊆ [s-ε,s+ε]` 里，故该区间质量为一
    have hle : μ (Set.Icc (s - ε) (s + ε)) ≤ 1 := by
      rw [← hprob μ hμ.1]
      exact measure_mono (Set.subset_univ _)
    have hge : (1 : ENNReal) ≤ μ (Set.Icc (s - ε) (s + ε)) := by
      rw [← hFC1, ← hμ.2]
      exact measure_mono hUε
    have hb : |bary μ - s| ≤ ε :=
      @bary_mem_Icc μ ⟨hprob μ hμ.1⟩ s ε (le_antisymm hle hge) (hint μ hμ.1) (hint' μ hμ.1)
    apply hεY
    rw [Set.mem_Icc]
    constructor
    · have := (abs_le.mp hb).1
      linarith
    · have := (abs_le.mp hb).2
      linarith

end CIS
