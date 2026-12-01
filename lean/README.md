# CIS / Lean 4 工程

`CIS.md`（工作区根目录）的 Lean 4 形式化工程。工具链与依赖已装好，`lake build` 全绿、无 `sorry`。

## 已验证的环境

| 项 | 值 |
|---|---|
| Lean | 4.33.1（`~/.elan/toolchains/leanprover--lean4---v4.33.1`） |
| Lake | 5.0.0-src+819816b |
| Mathlib | v4.33.1（commit `0df444a360eaa60ab8c11dca51a86af692955474`） |
| 依赖 | plausible / LeanSearchClient / importGraph / proofwidgets / aesop / Qq / batteries / Cli，按 mathlib 的 pin |
| olean 缓存 | 8690 个 `.ltar` 已解压 |

Mathlib 与 Lean 版本精确对应（mathlib 有 `v4.33.1` tag），不需要再下工具链。

## 怎么编译

```powershell
cd D:\deepseek_harness\CIS\lean
lake build            # 全库，工程已验证 exit 0（8723 jobs）
```

单文件检查（不产 olean，只做类型检查）：

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File .\build.ps1 probe\Axioms.lean
```

`import Mathlib` 的文件约 60–150 秒、峰值 ~3 GB 内存。

## 三个环境坑（都已绕过）

1. **Windows TLS 栈（schannel）在这里是坏的**：`curl` / `elan` / 默认 git 访问 https 都会报
   `schannel: AcquireCredentialsHandle failed: SEC_E_NO_CREDENTIALS`。
   → git 用 `GIT_CONFIG_GLOBAL` 指向本目录的 `gitconfig`（`sslBackend = openssl`）。
2. **`~/.curlrc` 把 curl 全局指向 `127.0.0.1:12343` 代理**，连 localhost 都走代理。
   → `.curlenv\_curlrc`（`noproxy = *`）+ `$env:CURL_HOME`。
3. **`lake update` 会静默卡死**（它 spawn 的 git 拿不到 TLS 配置）。依赖是手工按 mathlib 的
   `lake-manifest.json` 逐个 `git fetch --depth 1 <rev>` 预置的，根 `lake-manifest.json` 也是手写的。
   换 mathlib 版本时照此办理，不要用 `lake update`。

Mathlib 缓存本身也走 curl，所以用 `tools/cache-proxy.cjs`：node 走 HTTPS 取 Azure blob，
再以明文 HTTP 喂给 curl（8690 个文件 / ~420 MB / 约 20 分钟）。

## 代码结构

```
lean/
  lean-toolchain leanfile lake-manifest.json gitconfig .curlenv/ tools/ build.ps1
  CIS.lean                    入口：import 三个模块
  CIS/Basic.lean              第 1 步：IsCIS、B_s^κ、D_s^κ
  CIS/Examples.lean           第 2 步：ℝ 满足 CIS、ℝ 离散拓扑不满足
  CIS/Strong.lean             第 3、4 步：强滤子的代数结构、有限交性质、严格下降、非主性
  CIS/Model.lean              具体模型：计数积分 + 「Lebesgue 不是模型」的阻碍定理
  CIS/AE.lean                 a.e. 修正版（最小）：I_pos 改成几乎处处
  CIS/MeasureModel.lean       测度版：质量守恒的子概率族 + 推移交换图
  CIS/MeasureFilter.lean      测度版滤子：滤子层交换图、有限交性质、核
  CIS/Barycenter.lean         重心：叠加性与局部化
  CIS/Triangle.lean           三角形闭合：bary_* 𝒰_s ≤ 𝒩(s)
  CIS/TriangleReverse.lean    反向：𝒩(s) ≤ bary_* 𝒰_s（需丰富性）+ 桥引理
  CIS/DiracModel.lean         丰富性的具体实例：点质量族
  CIS/ZetaBarrier.lean        正性障碍：bary_nonneg（正平均给不出负值）
  CIS/Continuation.lean       解析延拓的刚性（单位定理）+ ζ(-1) = -1/12
  CIS/MellinZeta.lean         ζ = 热核的 Mellin 变换 + 极点减除 + 反射
  CIS/ScaleFamily.lean        尺度族：反射 + 刚性 ⟹ 延拓唯一
  CIS/Charge.lean             符号质量：正性障碍的唯一出口
  probe/                      探测与验证脚本（不属于库）
    DocVerbatim.lean          CIS.md 原文代码 —— 编译失败（1 处 coercion）
    DocFixed.lean             修正后 —— exit 0
    Axioms.lean               #print axioms，确认无 sorryAx
    Api.lean                  Mathlib API 探测
```

## 形式化的结果

`lake build` 8723 jobs 全绿；**28 条主定理** `#print axioms` 只有
`propext / Classical.choice / Quot.sound`，**没有 `sorryAx`**（见 `probe/AxiomsAll.lean`）。

### Basic.lean（第 1 步）

| 名字 | 内容 |
|---|---|
| `largeOpen_inter` | CIS ⟹ `B_s^κ` 对交封闭 |
| `largeFilter` | `D_s^κ := Filter.generate B_s^κ` |
| `largeFilter_neBot` | `D_s^κ` 是真滤子 —— **不需要 CIS** |
| `nhds_le_largeFilter` | `D_s^κ ⊆ N(s)`，即滤子序下 `nhds x ≤ D_s^κ` |
| `mem_largeFilter_of_mem` | 每个成员都含 `x` |
| `largeFilter_ne_of_exists` | 有大邻域含 x 不含 y ⟹ `D_x ≠ D_y` |

### Examples.lean（第 2 步）

| 名字 | 内容 |
|---|---|
| `card_mk_of_isOpen_nonempty` | ℝ 中非空开集与全空间等势 |
| `isCIS_real` | ℝ 标准拓扑满足 CIS（证明里用不到基数的两个假设） |
| `largeOpenNeighborhoods_real` | ℝ 上基数条件是**真空**的：`B_s = 全部开邻域` |
| `largeFilter_real_eq_nhds` | 于是 ℝ 上 `D_s = N(s)`，严格相等 |
| `not_isCIS_discrete` | ℝ 换离散拓扑后 CIS 失败（`U=(-∞,0]∪{1}`，`V=(0,∞)∪{1}`，交为 `{1}`） |

### Strong.lean（第 3、4 步）

积分抽象成 `AddIntegral`：`I_empty`、`I_union`、`I_zero`、`I_pos`
（第 15 节建议的做法，不引入完整 Lebesgue 积分）。

| 名字 | 内容 |
|---|---|
| `local_eq_total_iff` | 第 9 节核心等价：`I f U = C ↔ I f (S\U) = 0` |
| `strong_inter` | `Θ_U^C ∩ Θ_V^C ⊆ Θ_{U∩V}^C` |
| `strong_mono` | `U ⊆ V ⟹ Θ_U^C ⊆ Θ_V^C` |
| `strongTheta_inter_eq` | 更强的精确形式：`Θ_U^C ∩ Θ_V^C = Θ_{U∩V}^C` |
| `strongTheta_congr` | 强约束只看「零积分」关系：测度数值变了但零测集不变时，`Θ` 不变 |
| `supported_at` | 核里的函数被压在 `{x}` 上 |
| `total_eq_singleton` | 于是 `I f S = I f {x}`：点质量 |

### 强函数族（修正后的定义）

`StrongFamily A` 把强模型按正确的落点写死：一个**全局固定**的函数族 `F`、一个统一常数
`FC`（带 `FC_ne_zero : FC ≠ 0`）、每个 `f` 的全空间积分都等于 `FC`、每个 `f` 在
全空间上 Lebesgue 可积（`inte`）、以及非负性。
`theta U` 是「在含 `s` 的开集 `U` 上积分仍等于 `FC`」的那些 `f`。

| 名字 | 内容 |
|---|---|
| `theta_mono` | `U ⊆ V ⟹ Θ_U ⊆ Θ_V`：区域越小约束越紧 |
| `theta_inter_eq` | `Θ_U ∩ Θ_V = Θ_{U∩V}`（在族自己的记号下重述） |
| `theta_nonempty_iff` | `Θ_W ≠ ∅ ⟺ F` 里有函数把质量 `FC` 整个塞进 `W` |
| `theta_integrable` | `Θ_U` 的每个成员都在全空间上可积 |
| `eq_zero_off` | 能通过所有局部约束的函数，在 `s` 之外处处为零 |
| `core_empty` | **核是空的**：`s` 无质量 + 基族分离点 ⟹ 没有 `f` 能同时通过所有 `Θ_U` |

有限交性质与严格下降（`B` 为基族）：

| 名字 | 内容 |
|---|---|
| `exists_basis_subset_sInter` | 有限个基元素的交仍被某个基元素包含（对 `B` 归纳） |
| `theta_iInter_nonempty` | 每个 `Θ_W` 非空 ⟹ 任意有限多个 `Θ_U` 有公共成员 |
| `fip_iff` | **有限交性质 ⟺ 每个 `Θ_W` 非空**（§10.1 的答案） |
| `theta_ssubset_of_point` | 最弱的严格下降条件：一个点 `y ∉ U` + 一支支撑在 `V` 内、`y` 处非零的函数 |
| `Spread` / `theta_ssubset_of_spread` | 全局版本，对应 `C_c^∞` 的存在性 |
| `theta_iInter_image_nonempty` | 函数族一侧的有限交性质（对族归纳，不需要选择） |
| `generate_not_principal` | **非主性**：`𝒰_s^C` 不是任何主滤子 |

`fip_iff` 只用到「`B` 非空」+「`B` 对交封闭」两条，**不需要 CIS 的基数条件**。
严格下降**必须**额外假设：现有公理（非负 + 可积 + 统一总积分）不足 ——
若 `F` 里所有函数都支撑在同一个集合上，所有 `Θ_U` 会彼此相等。

### Model.lean（具体模型）

| 名字 | 内容 |
|---|---|
| `countingI` / `countingIntegral` | 有限类型上的计数积分，验证 `AddIntegral` 四条公理全部成立 |
| `modelFamily` | 该模型上的 `StrongFamily` 实例（常函数 1，`F_C = \|α\|`） |
| `indicator_singleton_ne_zero` | **阻碍定理**：任何 `AddIntegral` 的单点指示函数积分都非零 |

最后一条说明：**Lebesgue 测度不是当前公理的模型**（单点零测，指示函数积分恰为 0）。
现有公理刻画的是离散/带原子的积分。要让 ℝ 上的例子进来，必须把 `I_pos` 改成
几乎处处版本（并把 `I_union` 限制在可积函数上），届时所有定理都要重写成 a.e. 形式。

## 关于 CIS.md 里的原始 Lean 代码
第 15 行 `Cardinal.mk (U ∩ V)` 编译不过：`Cardinal.mk` 期望 `Type u`，Lean 在该期望类型下
把 `∩` 解析成 `Inter (Type u)`，报 `synthInstanceFailed`。必须显式 coercion：

```lean
Cardinal.mk (↥(U ∩ V)) = Cardinal.mk S
```

改这一处后，文档第 13–18 节全部通过（见 `probe/DocFixed.lean`）。
