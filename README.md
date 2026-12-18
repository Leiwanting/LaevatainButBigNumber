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
| [native_check/](native_check/README.md) | 独立 C++ 数值交叉验证（第三条路线，非证明） |

## 形式化构建与 CI

- **Lean**：`formalization/lean/lean-toolchain` 固定 `leanprover/lean4:v4.20.0`；`lakefile.toml` 声明裸 Lean 库（无 mathlib、无 lake 联网）。`cd formalization/lean && lake build` 编译全部模块。
- **Coq**：`formalization/coq/All.v` 为 16 个 `.v` 的单一加载链，用 jsCoq SDK 内核检查；F1/F2 退出、F3 语法+组合侧到顶、`F4_ConcreteStep.v`/`F4_AdequateInstance.v`/`F4_TowerSkeleton.v`/`F4_StructuralBarrier.v` 给出退化模型 G1′ 可居留实例、真实步 G2 闭合与 G1′ 证伪、轻量塔组合骨架对账、以及不动点刻画的结构化推广；`F4_AdequateInstance.v` 闭合真实层次步 G2 并证出该实例下 G1′ 不可居留，`F4_TowerSkeleton.v` 做轻量塔纯组合骨架交叉对账（非第二座塔），命令见 `formalization/coq/README.md`。
- **Native 数值交叉验证**：`native_check/checker.cpp` 用 g++ 11.4.0（CI 另用 clang++）把 F1 编码、F2 `satStr`/`RR`、F3 `Rk` 递推与 A 级 toy 实例在小预算下重算成真实数字，12 项检查全绿、`Rk` 表出现第一个真实增长台阶（`Rk2=2`）；详见该目录 README（**非证明**，不替代 Lean/Coq 定理）。
- **CI**：`.github/workflows/ci.yml` 跑 Lean 全量编译、负例对照、禁止项卫生（无 `axiom` / `sorry` / `import Mathlib`）与 `STATUS.md` 15 条等级行数校验；Native job 做 g++/clang++ 双编 + 数值检查 + 负例控制；Coq job 为 best-effort（jsCoq SDK 布局不固定）。
- **资源获取通道（实测约定）**：整仓源码/目录用 `https://codeload.github.com/<owner>/<repo>/tar.gz/refs/tags/<tag>` 可整包自取且稳定，已实测两例：mathlib4 v4.20.0（18,081,244 字节、sha256 `c58365ba…`，与用户代下的 `mathlib4-4.20.0.tar.gz` 逐字节一致）、**llvm/llvm-project `llvmorg-23.1.8`（277,561,125 字节、197267 条目、gzip 完整）**；`api.github.com` 查 tag 亦通。单文件源码用 `https://raw.githubusercontent.com/<owner>/<repo>/<tag>/<path>` 时通时断，不稳。腾讯 Ubuntu 镜像（`mirrors.tencent.com`）的 `apt-get download` 可下 `.deb` 包组，已实测解出可用 `clang++ 14.0.0` 并与 g++ 双编结果逐字节一致。**挂在 GitHub Releases 的资产**（`.tar.zst` / `.tar.xz` 预编译工具链等，302 到资源域名）与 `cache.mathlib.org` 仍取不到（403），只能由用户代下后传入；但这类包对本仓库结论非必需（见 `native_check/README.md`）。给链接时优先 codeload / raw 格式，Release 资产直接给本地文件。
- 以上纯属**复现性改善**，不改变 `STATUS.md` 任何断言等级。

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
