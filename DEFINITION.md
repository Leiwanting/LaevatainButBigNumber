# DEFINITION — Laevatain's Number & Laevatain hierarchy

**版本**：0.1-draft
**状态**：定义草稿；证据等级见 [STATUS.md](STATUS.md)
**语言**：中文（术语保留英文原名以便与社区对接）

---

## 0. 记号与总览

```
R₀     := id_ℕ
Rₖ₊₁   := RR(Rₖ)                  (k ∈ ℕ，有限步递推)
L      := R₁₀(10^100)             = Laevatain's Number = Λ₁
Λ₁ < Λ₂ < Λ₃ < Λ₄ < Λ₅          = Laevatain hierarchy（5 层）
Λ₅                               建议名 Laevatain's Garden Number
```

`RR` = 给 Rayo 微语言加一层 oracle 公式后重新做 Rayo 式对角化的算子（Fish number 7 中的 `RR`）。

**记号约定**：对角化算子统一写 `RR`（`RRᵏ` 为复合 k 次）；`Θ` **只**保留给 `Λ₃` 打开的 Henkin 常数族（`ZFCHL`）。完整展开式见 [docs/FORMAL_EXPANSION.md](docs/FORMAL_EXPANSION.md)，社区写法惯例见 [docs/COMMUNITY_FORMAT.md](docs/COMMUNITY_FORMAT.md)。

## 1. 元理论约定（固定 Rayo 原始定义的语义含混）

Rayo 原始定义中"二阶集合论"未指定，Googology Wiki 因此把 Rayo's Number 标为 *Partially* ill-defined。本定义显式固定：

- **论域**：ZFC 的全集 `V`。一阶语言 `L = {∈}`，变量符号 `x₁, x₂, …`（`xᵢ` 整体算**一个**符号，不拆成 `x` 和 `i`）。
- **公式编码**：显式 Gödel 对应，把 `L`-公式编码为自然数；"至多 n 个符号"与 Rayo 函数采用同一套计数约定。计数取 **inclusive**（`|φ| ≤ n`），长度即有限字母表上符号串内符号个数（变元整体、括号、逗号各算一个符号，`O_f` 整体算一个符号）。
- **满足关系**：`Sat([φ], s)` 用 Tarski 归纳定义，其中
  `∀R { (R 满足 ∈ / = / ¬ / ∧ / ∃ 的归纳条件) ⇒ R([φ], s) }`。
  `∀R` 是对 `V` 中**所有集合**的一阶量化，故 `Sat` 是 ZFC 的一阶公式，不依赖任何"哲学上真实世界所满足的公式集合"。
- **变量赋值** `s` 把变量映到 `V` 中的集合。

在此约定下，标准形式化的 Rayo 函数与 Fish 的 `R₁` **相等**（Googology Wiki: "R₁(n) is equal to Rayo's function"），于是 `Rayo's Number = R₁(10^100)` 是等式而非量级上的"大致相当"。

## 2. Oracle 微语言 μ_f 与算子 RR

对任意 `f : ℕ → ℕ`，在 Rayo 的原始微语言（原子公式 `xᵢ ∈ xⱼ`、`xᵢ = xⱼ`，连接词 `¬`、`∧`，量词 `∃`）中新增一个原子关系符号 `O_f`：

> `O_f(xᵢ, xⱼ)` 在赋值 `s` 下为真 ⟺ `s(xᵢ), s(xⱼ) ∈ ℕ` 且 `f(s(xᵢ)) = s(xⱼ)`。

即 Fish 的 `"f(a)=b"`。`O_f` 的语义在元理论中给出，语法上只花 **1 个符号**——用 1 个符号换取整个函数的图，这是每层 oracle 能带来跃升的原因。`Sat_f` 只在 `Sat` 的归纳子句中补这一条，其余不变。

**定义（可命名集）**：设 `Form₁(μ_f)` 为至多含一个自由变元 `x₁` 的公式，`|φ|` 为符号串长度，写 `V ⊨_f φ(m)` 表示 `Sat_f([φ], s[x₁↦m])`。

```
Nam_f(n) := { m ∈ ℕ : ∃φ ∈ Form₁(μ_f), |φ| ≤ n,
              V ⊨_f φ(m)  ∧  ∀m'∈ℕ (m' ≠ m → V ⊭_f φ(m')) }
```

即"m 是 `(f, n)`-可命名"：存在赋值 `s(x₁) = m` 使 `Sat_f([φ], s)`；且对任意赋值 `t`，若 `Sat_f([φ], t)` 则 `t(x₁) = m`（唯一性）。

**定义（RR）**：大于所有 `(f, n)`-可命名自然数的最小自然数，写成等式：

```
RR(f)(n) := 1 + max Nam_f(n)          (约定 max ∅ := 0)
          = min{ N ∈ ℕ : ∀m ∈ Nam_f(n), m < N }
```

即"大于所有 `(f,n)`-可命名数的最小自然数"，与 Rayo 原版表述等价；`max+1` 不需要可命名集向下封闭（集合中的空隙本来就被跳过）。

**RR 良定义**：符号数至多 `n` 的公式只有有限多个（符号表有限，变量索引在长度限制下只有有限种可能）；每个公式由唯一性条件至多命名一个数；故 `Nam_f(n)` 有限，其最小严格上界存在且唯一（对应 [STATUS.md](STATUS.md) #1 的 P 级推导）。

## 3. 有限层 Rayo hierarchy 与 Λ₁

`R₁ = RR(id)` 中 `O_id` 不新增表达力，故 `R₁` 即 Rayo 函数；`R₂` 把 `R₁` 的图作为原子谓词，`R₃` 再把 `R₂` 的图作为原子谓词……`Λ₁ = L = R₁₀(10^100)` 用第 10 层。

**完全展开式**（`K := 10`，`N := 10^100`）：

```
L = RR¹⁰(id_ℕ)(10^100)
  = RR(RR(RR(RR(RR(RR(RR(RR(RR(RR(id_ℕ)))))))))))(10^100)
```

把最外层单独拆开，oracle 为 `O_{RR⁹(id)}`：

```
L = 1 + max{ m ∈ ℕ : ∃φ ∈ Form₁(μ_{RR⁹(id)}), |φ| ≤ 10^100,
             V ⊨_{RR⁹(id)} φ(m) ∧ ∀m' ≠ m  V ⊭_{RR⁹(id)} φ(m') }
```

即第 10 层用 1 个原子符号装下前 9 层的整个函数，再在 `10^100` 符号预算下重做一次 Rayo 式对角化。上述两式只是**纯符号展开**，与第 0 节递推定义等价，不新增数学内容；推导细节与取舍见 [docs/FORMAL_EXPANSION.md](docs/FORMAL_EXPANSION.md)。

递推只走 10 步、每步只作用在前一步已完全定义好的函数上，因此**无循环、有限步、逐层良定义**；极限序数规则 `R_α(n) = R_{α[n]}(n)` 不出现，不依赖基本序列系统的选取。序数索引层属 `F₇` 路线，本构造只做有限 10 次迭代。

## 4. 五层扩展 Λ₁…Λ₅

**核心防 salad 原则**：每层是 LNGN 定义中某个组件的**受限片段**，不是现成大数的迭代/堆砌。每层都在同一 `10^100` 符号预算内做一次 Rayo 式对角化。每 `Λₖ` 都只是对应组件的**有限截断**，没有任何组件被完整使用。

| 层 | 打开的 LNGN 组件 | 构造 |
|---|---|---|
| `Λ₁` | ZFC 闭式在 `U(0)` 的解释（"嵌入"段最弱档） | `L = R₁₀(10^100)`：语言 `{∈}` + 10 层 oracle |
| `Λ₂` | "可数多常数/函数/关系符号的闭式也能在 `U(0)` 解释为 `T` 的闭式" | 加入符号表**有限前段** `Σ₂ = {c₀..c₉, F₀..F₉, R₀..R₉}`，语义由显式 Gödel 对应固定；对 `Σ₂`-公式对角化 |
| `Λ₃` | Henkin 常数族 `Θ`（`ZFCHL`） | 加入一元函数符号 `Θ`，只放**有限多个** Henkin 公理实例（公式编码 `n ≤ 10^100`）"若 ∃x P(x) 则 `Θ(n)` 满足 P"；再对角化 |
| `Λ₄` | `U₁, U₂, U₃`（宇宙塔） | 有限高传递模型塔 `U(0) ⊂ … ⊂ U(10)`，每个 `U(i)` 满足前一层理论、`Uᴜ(i) = U(i−1)`、`|U(i)| = V_β` 且 ∈ 与真实 ∈ 一致；在塔顶对角化 |
| `Λ₅` | `CNF : ℕ→ε₀` + `Definable` + `f` | 迷你花园：`f_{≤N}(n) := Σ{ m : i ≤ n, 编码(P) ≤ n, Definable(m,i,P) 且 U(CNF(i)) 落在 Λ₄ 的有限塔内 }`，取 `Λ₅ := f_{≤N}¹⁰(10↑¹⁰10)` |

**严格递增链**：`Λ₁ < Λ₂ < Λ₃ < Λ₄ < Λ₅`。每层把前一层语言/理论作为可解释片段包含，额外增加一个符号族或一截模型塔，然后再做一次 Rayo 式对角化——语言严格扩张 ⇒ 可命名数集严格变大的单调性依据与第 7 节 (a) 相同。

## 5. "最后一层接近 LNGN"的准确含义

`Λ₅` 与 LNGN 共用 `T`、`ZFCHL`、`Definable`、`f` 的**同一套形式化**，只在三处截成有限：

1. 宇宙塔 `U₁` 的"∀序数 α" → 只到 `i ≤ 10`；
2. `CNF` 的完整 `ε₀` 编码 → 有限初段（保守取 `CNF(i) < ω↑↑10`）；
3. `Definable` 求和范围 → 受 `n` 与编码长度界住。

LNGN 的 `f` 对 `ε₀` 索引的整条宇宙塔做 definability 对角化，`Λ₅` 只对有限片段做，故 `Λ₅ < LNGN` 有**结构性理由**，比 "`F₇ < LNGN` 靠社区共识"硬一档——但**仍不是 ZFC 内的形式化大小定理**，见 [STATUS.md](STATUS.md) 的 U 级条目。

## 6. 良定义性检查清单

| 检查项 | 结论 |
|---|---|
| 语义是否固定 | 是：`Sat` 的 `∀R` 在 `V` 上一阶量化，oracle 语义由给定的 `f` 显式给出 |
| 是否依赖元理论约定 | 是，但约定已显式固定（第 1 节），且在该约定下 `R₁` = Rayo 函数 |
| 是否依赖大基数/宇宙公理 | 单点 `L` 否；`Λ₄–Λ₅` 是（ZFC + Grothendieck 宇宙公理，用于有限传递模型塔） |
| 是否存在唯一值 | 是：每层可命名集有限，`RR(f)(n)` 唯一 |
| 是否循环/自指 | 否：`Rₖ₊₁` 只依赖 `Rₖ`，10 步有限递推 |
| 是否引用已有大数的值 | 否：输入只有 `10^100`，不调用 Rayo's Number / F₇ / LNGN |
| 是否依赖未定义概念 | 否：不用基本序列、不用 ζ₀ 编码、不用"任意数学系统"的整体对角化 |
| 是否为 salad number | 否：不是把现成大数做阶乘/幂塔等堆砌，而是独立的语言层级构造 |

结论：**`L` 的良定义性不低于（且严格高于原始表述下的）Rayo's Number 与 Fish number 7 的标准形式化**。

## 7. 大小关系与依据

**(a) `Rayo's Number < L`** — 同一符号计数约定下 `Rayo's Number = R₁(10^100)`，`R₁₀(10^100)` 比它多 9 层 oracle。Googology Wiki 对 Fish number 7 的说明给出更硬的依据：`R₂(n)` 强于任何"只用原始 Rayo 函数及更弱函数"定义的函数，例如 `Rayo^{Rayo(n)}(n)`、以及以 Rayo 函数为 `f₀` 的快速迭代层级；`R₃` 又远强于 `R₂`。

**(b) `L ≪ F₇`** — `F₇ := F₇⁶³(10^100) ≈ R_{ζ₀}⁶³(10^100)`，`ζ₀` 是 Fish number 6 达到的序数层级，还额外迭代 63 次；`L` 只是有限层 `R₁₀` 的一次取值。

**(c) `F₇ < LNGN`** — LNGN `= f¹⁰(10↑¹⁰10)`，理论 `T = ZFL ∪ {U₁,U₂,U₃}` 通过 `U` 与 Henkin 常数族 `Θ` 建立模型层级，把 ZFC、MK 集合论乃至"ZFC + 可数多常数/函数/关系符号"的闭式都嵌入 `U(0)` 处，并用 `U(CNF(i)) ⊨ IsDefinition(P)`（`i < ε₀` 编码）对 definability 做超限对角化。社区把 LNGN 列为当前 **largest valid googologism**，Fish number 7 只是它之前的候选者之一；BIG FOOT、Little Bigeddon、Sasquatch 已因理论不一致或定义错误被判 ill-defined，不构成两者之间的有效竞争者。

## 8. 限定（必须随定义一起引用）

- 与 `Rayo's Number`、`F₇` 的比较是在固定元理论约定下的层级论证；`F₇ < LNGN` 属 **googology 社区当前的评估共识**——LNGN 尚未被证明 ill-defined，但 LNGN 与 `F₇` 之间没有 ZFC 内的形式化大小证明。
- `Λ₄/Λ₅` 的良定义性依托 **ZFC + Grothendieck 宇宙公理**；Googology Wiki 在 LNGN 的"嵌入"一节指出这种严格递增序列可由 ZFC 加宇宙公理构造、"在通常的数学中出现"，属大基数公理的标准用法，但强于第 1 节的约定。
- 若未来 LNGN 被判定 ill-defined，需重估的只是上限这一环，而非 `L` 本身。
- 原始要求仍成立：`Laevatain's Number` 作为 `Λ₁` 严格介于 `Rayo's Number` 与 LNGN 之间且良定义；5 层是层化扩展，不是替换。
- 对外行文遵循 [docs/COMMUNITY_FORMAT.md](docs/COMMUNITY_FORMAT.md)：社区用 `≈ / > / ≥ / (limit)` 表述比较，且明确声明"列表顺序不等于增长率顺序"；本文的 `≪` 为非形式化量级表述。

## 参考资料

- Googology Wiki: *Rayo's number*（定义、`Sat`、`Rayo(n)` 与已知下界）；Wolfram MathWorld: *Rayo's Number*，https://mathworld.wolfram.com/RayosNumber.html
- Googology Wiki: *Fish number 7* / *Fish number 7: Difference between revisions*（`RR`、Rayo hierarchy、`R₁` = Rayo 函数、`R₂` 强度、`F₇ ≈ R_{ζ₀}⁶³(10^100)`）
- Googology Wiki: *Large Number Garden Number* / *大数花园数*（`ZFL`、`ZFCHL`、`Θ`、`U₁/U₂/U₃`、`T`、`Definable`、`f¹⁰(10↑¹⁰10)`）；中文镜像 https://wiki.googology.top/index.php/大数花园数
- Googology Wiki: *Largest valid googologism*、*List of googolisms/Uncomputable*、*Salad number*、*Little Bigeddon*、*LNGN salad*、*Bro LNGN is still below Rayo's function*、*Grothendieck universe*、*序数记号编写指南*
- Googology Wiki: *Googology Wiki:Policy*（`#Blog_posts`、`#Personal website`、`#Voting`）、*Googology Wiki:Guideline*、*条目编写指南*（参考资料格式）、*List of numbers* / *List of googolisms*（三列表）、*List of functions* / *函數列表*（比较记号）

> 正式条目化时，本节需按 [docs/COMMUNITY_FORMAT.md](docs/COMMUNITY_FORMAT.md) 补全 AMS 变体作者格式、年份、`(retrieved at Z)` 检索日期与网页存档。
