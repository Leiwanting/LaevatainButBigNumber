# Laevatain's Number & Laevatain hierarchy

> 一个刻意夹在 **Rayo's Number** 与 **Large Number Garden Number (LNGN)** 之间、以良定义为第一优先的 googologism，及其 5 层层化扩展。

```
Laevatain's Number  L := R₁₀(10^100)

Rayo's Number = R₁(10^100)  <  L  ≪  F₇ ≈ R_{ζ₀}⁶³(10^100)  <  Λ₅  <  LNGN = f¹⁰(10↑¹⁰10)
                                                     （Λ₅ < LNGN 为 U 级：结构性理由 + 社区共识，非定理）
```

**本仓库的性质**：定义草稿 + 形式化占位 + 发布材料。**不是**"新最大数"的宣称，`Λ₅ < LNGN` 也不是定理，所有断言按证据强度分级，见 [STATUS.md](STATUS.md)。

**Creator**: `LaevatainAwA`
**Created by**: This number and its name were created by `LaevatainAwA`.
**GitHub account**: `Leiwanting`（仅仓库归属，与创造者名不同，无冲突）
**Repo**: https://github.com/Leiwanting/LaevatainButBigNumber
**Blog (first publication)**: 发布用户博客后把链接填到这里，例如 `https://googology.fandom.com/wiki/User_blog:LaevatainAwA/...`。注意：**博客不自动等于 Wiki 的有效来源**，见 [docs/PUBLISHING.md](docs/PUBLISHING.md) 阶段 C。
**Branch**: 只要默认分支 `main`，**不需要 master 备份、不需要任何额外分支**；落地方式见 [docs/PUBLISHING.md](docs/PUBLISHING.md) 阶段 B。

---

## 索引

| 文件 | 用途 |
|---|---|
| [DEFINITION.md](DEFINITION.md) | 完整形式化定义（元理论约定、`RR`、有限层 `Rₖ`、`Λ₁…Λ₅`、良定义性检查） |
| [STATUS.md](STATUS.md) | **分级表**：每条断言属于「已证明 / 层级论证 / 社区共识 / 未证明」 |
| [docs/FORMAL_EXPANSION.md](docs/FORMAL_EXPANSION.md) | 三个精选复杂表达：可命名集等式、10 层嵌套式、最外层拆开式 |
| [docs/COMMUNITY_FORMAT.md](docs/COMMUNITY_FORMAT.md) | **社区格式调研**：条目结构、三列表达表、比较记号、参考资料格式、来源规则 |
| [docs/PUBLISHING.md](docs/PUBLISHING.md) | **投稿与发布流程**（googology 社区惯例、source 规则、审查应对） |
| [blog/draft.md](blog/draft.md) | 叙述版博客草稿，用于社区首发与讨论 |
| [formalization/](formalization/README.md) | 形式化占位目录与路线图（Coq / Lean） |

**记号约定**：对角化算子统一写 `RR`（`RRᵏ` 为复合 k 次）；`Θ` 只保留给 `Λ₃` 的 Henkin 常数族，避免撞名。

## 三条先读的约定

1. **元理论已显式固定**：`Sat` 的 `∀R` 在 `V` 上一阶量化，不再依赖 Rayo 原始定义里未指定的"二阶集合论"；在该约定下 `R₁` = Rayo 函数。
2. **防 salad**：5 层不是拿现成大数堆砌，而是逐层打开 LNGN 定义中一个组件的**受限片段**；与 Googology Wiki 上 "LNGN salad" 那种在 LNGN 之上继续堆的方向相反。
3. **有限优先**：`Λ₁–Λ₃` 的良定义性在 ZFC 内论证即可；`Λ₄–Λ₅` 需要 ZFC + Grothendieck 宇宙公理（有限传递模型塔），已单独标注。

## 状态分级速览

| 等级 | 含义 | 代表断言 |
|---|---|---|
| **P** 已证明 | 构造内部的有限步推导 | `RR(f)(n)` 唯一存在、`L` 良定义 |
| **A** 层级论证 | 语言严格扩张 ⇒ 对角化单调性 | `Rayo's Number < L`、`Λ₁<…<Λ₅` |
| **C** 社区共识 | googology 社区当前评估 | `F₇ < LNGN`、LNGN 为最大有效 googologism |
| **U** 未证明 | 无 ZFC 内形式化大小证明 | `Λ₅ < LNGN`（仅结构性理由 + 共识） |

完整表见 [STATUS.md](STATUS.md)。**任何 PR / issue 都不得把 C、U 级断言写成定理。**

## 发布流程速览

详细版见 [docs/PUBLISHING.md](docs/PUBLISHING.md)。六步：

1. **自检**：对照 `STATUS.md` 与 `DEFINITION.md` 第 6 节检查表，确认每条断言都有等级、定义无歧义；再按 [docs/COMMUNITY_FORMAT.md](docs/COMMUNITY_FORMAT.md) 核对条目格式与参考资料写法。
2. **本仓库存档**：打 tag（如 `v0.1-draft`），README 声明草稿状态，开 issue 收集质疑。
3. **用户博客首发**：把 `blog/draft.md` 发到 Googology Wiki 用户博客，正文与仓库互引 —— 这一步是**首发与讨论场**；博客要成为主命名空间条目的有效来源需过投票，见流程文档阶段 C。
4. **社区讨论/审查**：预期会被问"良定义性""是否 salad""凭什么小于 LNGN"，按 `docs/PUBLISHING.md` 的应对清单准备。
5. **形式化推进**：Coq/Lean 片段逐步落地，每完成一段更新 `STATUS.md`，不跳级宣称。
6. **收录评估**：由社区决定是否进入 Wiki 条目/列表；不收录也不影响定义本身成立。

## 贡献与质疑

- 质疑请开 issue，标题前缀 `[definition]` / `[status]` / `[formalization]` / `[publishing]`。
- 修改 `DEFINITION.md` 必须同步更新 `STATUS.md` 与 `blog/draft.md` 的版本号；修错时保留旧 tag 与旧描述，追加新描述与新检索日期。
- 不接受"把 Λ₅ 再套一层/oracle 再叠几次"式的 PR（salad 方向）。

## 许可

仓库文档：CC BY-SA 4.0；`formalization/` 下代码：MIT。见 [LICENSE](LICENSE)。注意 Googology Wiki 正文为 **CC BY-SA 3.0**（Fandom 的 Editing Card 明确投稿即以此发布），一旦把正文贴进 Wiki 即以 3.0 贡献，详见 [docs/COMMUNITY_FORMAT.md](docs/COMMUNITY_FORMAT.md)。
