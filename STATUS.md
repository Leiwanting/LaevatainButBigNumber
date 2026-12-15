# STATUS — 断言分级表

**版本**：0.1-draft ｜ 与 [DEFINITION.md](DEFINITION.md) 同步维护

本表是本仓库的核心纪律：**每条断言必须带等级**。修改定义、写博客、发 issue、做 README 时，不得把 C、U 级断言写成定理或"显然"。

## 等级定义

| 等级 | 名称 | 判定标准 |
|---|---|---|
| **P** | 已证明 | 定义内部的有限步推导，或 ZFC 内可直接验证的形式论证 |
| **A** | 层级论证 | 依赖"语言严格扩张 ⇒ 对角化单调性"等结构性理由，有文献依据但非本仓库内的形式化定理 |
| **C** | 社区共识 | googology 社区当前评估/收录状态，可随讨论改变 |
| **U** | 未证明 | 只有结构性理由或 intuition，无形式化大小证明；明示为开放 |

## 主表

| # | 断言 | 等级 | 依据 | 风险 / 备注 |
|---|---|---|---|---|
| 1 | `RR(f)(n)` 唯一存在 | **P** | 长度 ≤ n 的公式有限，唯一性条件使每个公式至多命名一数 | 依赖符号表有限与符号计数约定 |
| 2 | `Rₖ` 对有限 k 逐层良定义 | **P** | 10 步有限递推，无循环、无极限序数规则 | 无 |
| 3 | `L = R₁₀(10^100)` 是良定义自然数 | **P** | 由 1、2 得 | 元理论约定已显式固定（DEFINITION 第 1 节） |
| 4 | 在该约定下 `R₁` = Rayo 函数 | **P** | Googology Wiki: "R₁(n) is equal to Rayo's function"；`O_id` 不新增表达力 | 与 Rayo 原始"二阶集合论未指定"的表述不同，属显式约定 |
| 5 | `Rayo's Number = R₁(10^100)` | **P** | 由 4 得，同一符号计数约定 | 若采用 MathWorld 的 strict-length 变体需换记号，不影响层级结论 |
| 6 | `Rayo's Number < L` | **A** | `R₂` 强于 `Rayo^{Rayo(n)}(n)` 等；`R₃` 远强于 `R₂`；语言扩张单调性 | 仓库内未给出形式化大小证明，属层级论证 |
| 7 | `L ≪ F₇` | **A** | `F₇ ≈ R_{ζ₀}⁶³(10^100)`，`L` 为有限层单次取值 | "≪" 为非形式化的量级表述 |
| 8 | `Λ₁ < Λ₂ < Λ₃ < Λ₄ < Λ₅` | **A** | 每层包含前一层为可解释片段并额外增加符号族/模型塔，再对角化 | 与 #6 同类依据，非独立定理 |
| 9 | `Λ₁–Λ₃` 良定义性在 ZFC 内可论证 | **P** | 只用有限符号表、有限 Henkin 公理实例、有限公式集 | 需把 Gödel 编码写成完全显式无歧义规则（见 #15） |
| 10 | `Λ₄/Λ₅` 良定义需 ZFC + Grothendieck 宇宙公理 | **P** | 有限传递模型塔；LNGN "嵌入"节指出该序列可由 ZFC + 宇宙公理构造 | 大基数依赖，是本仓库最强的元理论假设 |
| 11 | `F₇ < LNGN` | **C** | LNGN 为当前 largest valid googologism；F₇ 是此前候选；BIG FOOT/Little Bigeddon/Sasquatch 已判 ill-defined | 社区评估，无 ZFC 内形式化大小证明 |
| 12 | LNGN 是当前最大有效 googologism、尚未被证明 ill-defined | **C** | Googology Wiki: *Largest valid googologism* | 存在争议页面（*Bro LNGN is still below Rayo's function*）与 `f` 迭代的 standardness/absoluteness 疑虑 |
| 13 | `Λ₅ < LNGN` | **U**（结构性理由 + C） | `Λ₅` 与 LNGN 同套形式化，只在塔高、`ε₀` 编码初段、`Definable` 求和范围三处截成有限 | **不是定理**；ZFC 内无形式化大小证明，且随 #12 的评估变化 |
| 14 | 整体夹逼 `Rayo's Number < L < LNGN` | **A + C** | 左半 #6（A），右半经 `L ≪ F₇ < LNGN`（A + C） | 右半继承 #11、#12 的共识性质 |
| 15 | 构造非 salad number | **C**（主观） | 每层为 LNGN 组件受限片段；非现成大数的迭代/堆砌 | *Salad number* 判定本身在社区高度主观；与 *LNGN salad* 的"在 LNGN 之上堆"反向 |

## 升级条件（什么情况下可以提级）

| 从 → 到 | 需要做到 |
|---|---|
| U → A/C | 把 `Λ₅` 与 LNGN 的编码放到同一形式化框架内，给出"截断不增"的可检查论证 |
| A → P | 在 Coq/Lean 中把 `Sat`、`Sat_f`、`RR`、有限层递推全部形式化，并机器检查相应引理 |
| C → 稳定 | 社区讨论后未见有效反驳，且 Wiki 条目/列表收录 |

## 禁止事项

- 禁止把 #11–#14 写成 "已证明" 或 "显然小于"。
- 禁止在未更新本表的情况下给 `Λ₅` 再叠层、叠 oracle、叠迭代（salad 方向）。
- 禁止把 `Λ₄/Λ₅` 的大基数依赖隐藏进"良定义"的一概陈述里。

## 修订记录

- `0.1-draft (revised)`：`DEFINITION.md` 第 2、3 节补入 `Nam_f` 等式、10 层嵌套式与最外层拆开式，并新增 `docs/FORMAL_EXPANSION.md`、`docs/COMMUNITY_FORMAT.md`。三者均为**纯符号展开与格式调研，不新增数学内容**；本表 15 条断言的等级**一条未变**，无需提级或新增条目。
- `0.1-draft (policy recheck)`：复核 Googology Wiki 现行 Policy，修正 `COMMUNITY_FORMAT.md` 中 AI 条款的出处（正式条款在 `Googology Wiki:Policy`，非 TNWiki 页面），补 `{{AI}}` 模板、autoconfirmed、`<ref>` 位置、COD/3RR、反复提交与许可规则；`PUBLISHING.md`、`README.md` 同步。**无数学内容变化，断言等级不变**。
