import Mathlib
import CIS.Continuation
import CIS.MellinZeta

/-!
# 尺度族与反射：延拓能走多远

## 结构

把 `WeakFEPair` 里真正起作用的部分抽出来，就是**尺度族**：

* `f : ℝ → ℂ` —— 尺度侧的热核（$t>0$ 是尺度）；
* `k : ℝ` —— 反射中心；
* `ε : ℂ` —— 反射符号（$\zeta$ 的情形 `ε = 1`）；
* **反射律** `mellin f (k - s) = ε • mellin f s` —— 这就是"尺度一致性"。

Mathlib 里这条律是 `functional_equation_aux`，靠 Mellin 积分里换元 $t \mapsto t^{-1}$。
对 ζ 有 `k = 1/2, ε = 1`。

## 一个必须说清的细节（本文件纠正的数学错误）

我最初以为反射 $\sigma(s)=k-s$ 能把整个平面覆盖掉。**这是错的。**

$\mathcal M f$ 只在 $\{\operatorname{Re}s>k\}$ 收敛。反射把 $\sigma$ 作用在这片上：

$$\sigma\bigl(\{\operatorname{Re}s>k\}\bigr)=\{\operatorname{Re}s<0\}.$$

所以反射**只够到** $\{\operatorname{Re}s<0\}$，**中间那条带子** $0\le\operatorname{Re}s\le k$ 够不到！
要跨过带子必须另有机制（对 ζ 是 `Λ = Λ₀ - 极点` 的整性，即全纯刚性）。

**这就是"反射 ≠ 延拓"的精确分界**：反射管两侧，带子靠解析性。

## 与滤子框架的对照

* 邻域滤子：只在小尺度一侧，**没有** $t\mapsto 1/t$，所以连反射都没有；
  它只能给出"核是子单点"（`analytic_rigid`）。
* 尺度族：多了反射，于是**远端（$\operatorname{Re}s<0$）也被钉死**；
  但带子仍然要靠刚性。
-/

open MeasureTheory

namespace CIS

/-- **尺度族**：热核 + 反射中心 + 反射符号 + 反射律（尺度一致性）。 -/
structure ScaleFamily where
  /-- 尺度侧的热核 -/
  f : ℝ → ℂ
  /-- 反射中心 -/
  k : ℝ
  /-- 反射符号 -/
  ε : ℂ
  /-- 符号非零（否则反射不可逆） -/
  hε : ε ≠ 0
  /-- 反射律：尺度反转 $t \mapsto t^{-1}$ 在 Mellin 侧的体现 -/
  reflection : ∀ s : ℂ, mellin f (k - s) = ε * mellin f s

/-- **反射把远端搬回已知区**：`Re s < 0` 时，`F s` 由 `F (k - s)` 决定，
而后者在收敛半平面里。 -/
theorem ScaleFamily.reflection_determines (S : ScaleFamily) {F : ℂ → ℂ}
    (hF : ∀ s : ℂ, S.k < s.re → F s = mellin S.f s)
    (rF : ∀ s : ℂ, F (S.k - s) = S.ε * F s) :
    ∀ s : ℂ, s.re < 0 → F s = S.ε⁻¹ * mellin S.f (S.k - s) := by
  intro s hs
  have hks : S.k < (↑(S.k) - s : ℂ).re := by
    have h : (↑(S.k) - s : ℂ).re = S.k - s.re := by simp
    linarith
  have h1 : F s = S.ε⁻¹ * F (S.k - s) := by
    rw [rF s, ← mul_assoc, inv_mul_cancel₀ S.hε, one_mul]
  rw [h1, hF (S.k - s) hks]

/-- **主定理：反射把收敛半平面上的数据复制到左半平面。**

两个函数 `F, G` 若都在 `Re s > k` 上与 `mellin S.f` 一致、且都满足反射律，
则在左半平面 `Re s < 0` **以及**收敛半平面 `Re s > k` 上都相等。

注意**带子** $0\le\operatorname{Re}s\le k$ 不在结论里 —— 见文件头的说明。 -/
theorem ScaleFamily.continuation_unique (S : ScaleFamily) {F G : ℂ → ℂ}
    (hF : ∀ s : ℂ, S.k < s.re → F s = mellin S.f s)
    (hG : ∀ s : ℂ, S.k < s.re → G s = mellin S.f s)
    (rF : ∀ s : ℂ, F (S.k - s) = S.ε * F s)
    (rG : ∀ s : ℂ, G (S.k - s) = S.ε * G s) :
    ∀ s : ℂ, s.re < 0 ∨ S.k < s.re → F s = G s := by
  intro s hs
  rcases hs with hneg | hpos
  · -- 左半平面：用反射搬到右半边
    have hks : S.k < (↑(S.k) - s : ℂ).re := by
      have h : (↑(S.k) - s : ℂ).re = S.k - s.re := by simp
      linarith
    have h1 : F s = S.ε⁻¹ * F (S.k - s) := by
      rw [rF s, ← mul_assoc, inv_mul_cancel₀ S.hε, one_mul]
    have h2 : G s = S.ε⁻¹ * G (S.k - s) := by
      rw [rG s, ← mul_assoc, inv_mul_cancel₀ S.hε, one_mul]
    rw [h1, h2, hF (S.k - s) hks, hG (S.k - s) hks]
  · -- 收敛半平面：直接用数据
    rw [hF s hpos, hG s hpos]

/-- **刚性补上带子**：若 `F, G` 都是**整函数**，则反射 + 右半平面数据给出全平面唯一。

这就是"反射管两侧、解析性管带子"的精确合成：

* 在 $\{\operatorname{Re}s>k\}$ 上两者都等于 $\mathcal Mf$；
* 那是一个**非空开集**，于是单位定理（`analytic_rigid`）把相等推到整个平面。

对照：没有整性时只有 `continuation_unique`（两侧），带子 $0\le\operatorname{Re}s\le k$ 悬空。 -/
theorem ScaleFamily.continuation_unique_analytic (S : ScaleFamily) {F G : ℂ → ℂ}
    (hF : ∀ s : ℂ, S.k < s.re → F s = mellin S.f s)
    (hG : ∀ s : ℂ, S.k < s.re → G s = mellin S.f s)
    (hFana : AnalyticOnNhd ℂ F Set.univ) (hGana : AnalyticOnNhd ℂ G Set.univ) :
    ∀ s : ℂ, F s = G s := by
  have hUo : IsOpen {s : ℂ | S.k < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hUne : ({s : ℂ | S.k < s.re} : Set ℂ).Nonempty :=
    ⟨↑(S.k + 1), by simp⟩
  have h := analytic_rigid (V := Set.univ) (U := {s : ℂ | S.k < s.re})
    isPreconnected_univ hUo (fun _ _ => Set.mem_univ _) hUne hGana hFana
    (fun x hx => (hF x hx).trans (hG x hx).symm)
  intro s
  exact h s (Set.mem_univ s)

/-- **`ScaleFamily` 非空**：退化例子 `f ≡ 0` 满足反射律（两边都是 `0`）。

这说明反射公理不是空的 —— 它与"有非平凡热核"并不冲突，
`hurwitzEvenFEPair` 就给出非平凡实例（见 `CIS/MellinZeta.lean`）。 -/
theorem scaleFamily_nonempty : Nonempty ScaleFamily := by
  have hzero : ∀ t : ℂ, mellin (fun _ : ℝ => (0 : ℂ)) t = 0 := by
    intro t
    simp [mellin]
  refine ⟨⟨fun _ => 0, 1, 1, one_ne_zero, ?_⟩⟩
  intro s
  rw [hzero, hzero]
  simp

end CIS
