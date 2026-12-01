import Mathlib
import CIS.ScaleFamily

/-!
# 反射律从哪里来：热核的点态对称性

`ScaleFamily` 把「反射律」当作公理：
$$\mathcal M f(k-s)=\varepsilon\cdot\mathcal M f(s).$$

本文件证明它可以从**热核自身的一个点态对称性**推出来：

$$f(1/t)=\varepsilon\,t^{k}\,f(t)\qquad(t>0).$$

这就是 theta 函数那条 $\theta(1/t)=t^{1/2}\theta(t)$ 的一般形式。

## 推导（三步，全部用 Mathlib 现成引理）

1. `mellin_comp_rpow`（取 $a=-1$）：$\mathcal M[f(1/\cdot)](s)=\mathcal M f(-s)$；
2. 点态对称性 $\Rightarrow f(1/t)=\varepsilon t^k f(t)$，再用
   `mellin_cpow_smul`：$\mathcal M[t^k f](s)=\mathcal M f(s+k)$，
   `mellin_const_smul` 把 $\varepsilon$ 提出来；
3. 合并：$\mathcal M f(-s)=\varepsilon\,\mathcal M f(s+k)$，令 $s\mapsto s-k$ 即得
   $\mathcal M f(k-s)=\varepsilon\,\mathcal M f(s)$。

**这条把 `ScaleFamily` 的公理变成了可检验的条件**：只要热核满足点态对称性，
延拓的唯一性定理就适用。
-/

open MeasureTheory

namespace CIS

/-- `mellin` 只依赖函数在 `Ioi 0` 上的值（几乎处处意义）。 -/
theorem mellin_congr_ae {f g : ℝ → ℂ}
    (h : f =ᵐ[volume.restrict (Set.Ioi 0)] g) (s : ℂ) : mellin f s = mellin g s := by
  simp only [mellin]
  exact integral_congr_ae (h.mono fun t ht => by simp [ht])

/-- **主定理：点态对称性 ⟹ 反射律。**

若热核满足 $f(1/t)=\varepsilon\,t^{k}f(t)$（$t>0$），则
$\mathcal Mf(k-s)=\varepsilon\,\mathcal Mf(s)$。
-/
theorem reflection_of_pointwise {f : ℝ → ℂ} {k : ℝ} {ε : ℂ}
    (h : ∀ t : ℝ, 0 < t → f (t⁻¹) = ε * ((t : ℂ) ^ (k : ℂ)) * f t) :
    ∀ s : ℂ, mellin f ((k : ℂ) - s) = ε * mellin f s := by
  -- 第一步：`mellin (f ∘ inv) s = mellin f (-s)`
  have h2 : ∀ s : ℂ, mellin (fun t : ℝ => f (t ^ (-1 : ℝ))) s = mellin f (-s) := by
    intro s
    rw [mellin_comp_rpow f s (-1)]
    have harg : (s / ↑(-1 : ℝ) : ℂ) = -s := by push_cast; ring
    rw [harg]
    norm_num
  -- 把 `t ^ (-1)` 换成 `t⁻¹`（只在 `Ioi 0` 上需要）
  have hswap : ∀ s : ℂ, mellin (fun t : ℝ => f (t⁻¹)) s = mellin f (-s) := by
    intro s
    have hae : (fun t : ℝ => f (t⁻¹)) =ᵐ[volume.restrict (Set.Ioi 0)]
        (fun t : ℝ => f (t ^ (-1 : ℝ))) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
      filter_upwards with t ht
      rw [Real.rpow_neg_one]
    rw [mellin_congr_ae hae s, h2 s]
  -- 第二步：点态对称性 ⟹ `mellin (f ∘ inv) s = ε * mellin f (s + k)`
  have h3 : ∀ s : ℂ, mellin (fun t : ℝ => f (t⁻¹)) s = ε * mellin f (s + (k : ℂ)) := by
    intro s
    -- 在 `Ioi 0` 上把被积函数改写成 `ε • (t^k • f t)`
    have hae : (fun t : ℝ => f (t⁻¹)) =ᵐ[volume.restrict (Set.Ioi 0)]
        (fun t : ℝ => ε • ((t : ℂ) ^ (k : ℂ) • f t)) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
      filter_upwards with t ht
      rw [h t ht]
      simp [mul_assoc]
    rw [mellin_congr_ae hae s, mellin_const_smul, mellin_cpow_smul, smul_eq_mul]
  -- 合并
  intro s
  have hk := h3 (s - (k : ℂ))
  rw [hswap (s - (k : ℂ))] at hk
  have harg : -(s - (k : ℂ)) = (k : ℂ) - s := by ring
  rw [harg] at hk
  have harg2 : s - (k : ℂ) + (k : ℂ) = s := by ring
  rw [harg2] at hk
  exact hk

/-- **由点态对称性构造尺度族**：反射律不再是公理，而是定理。

这是本文件的主要用处：只要热核满足 $f(1/t)=\varepsilon t^kf(t)$，
`ScaleFamily` 的延拓唯一性定理就直接适用。 -/
noncomputable def ScaleFamily.ofPointwise (f : ℝ → ℂ) (k : ℝ) (ε : ℂ) (hε : ε ≠ 0)
    (h : ∀ t : ℝ, 0 < t → f (t⁻¹) = ε * ((t : ℂ) ^ (k : ℂ)) * f t) : ScaleFamily where
  f := f
  k := k
  ε := ε
  hε := hε
  reflection := reflection_of_pointwise h

/-- **非退化实例**：`f(t) = t^{-k/2}` 满足点态对称性（取 `ε = 1`），因此给出一个
真正的 `ScaleFamily`。

验证：$f(1/t)=(t^{-1})^{-k/2}=t^{k/2}$，而 $t^k f(t)=t^k t^{-k/2}=t^{k/2}$ ✓。

（这个 `f` 的 Mellin 积分处处发散，`mellin` 取的是 Mathlib 的约定值；
反射律仍然成立——它只依赖点态对称性，不依赖收敛性。） -/
noncomputable def scaleFamilyPow (k : ℝ) : ScaleFamily :=
  ScaleFamily.ofPointwise (fun t : ℝ => (t : ℂ) ^ (-(k : ℂ) / 2)) k 1 one_ne_zero (by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hz : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0
    have harg : (t : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg ht0.le]
      exact Real.pi_ne_zero.symm
    simp only [one_mul]
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ harg, ← Complex.cpow_neg]
    rw [← Complex.cpow_add _ _ hz]
    congr 1
    ring)

end CIS
