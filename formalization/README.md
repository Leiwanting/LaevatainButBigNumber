# formalization/ — 形式化占位目录与路线图

**当前状态**：Coq 路线 **F1 已退出 → F2 已退出（`F2_RR` 闭合 #1 语义半边）→ F3 开工（`F3_Hierarchy` 十步递推）**，Lean 路线 **F1 退出 → F2 退出（参数化模型版语义）→ F3 语法侧退出 → F4 参数化骨架（宇宙塔未构造）+ 逐层初等传播链 + 可居留有限实例 + 累积层级真语义塔（外延属于商）+ TG/GU 公理清单对账 + 具体 ZF 代数 + 语义接口具体实例 + 真实层次步 G1′/G2 具体闭合 + AdequateStep 真实例 + 层次链首步实例化 + Λ₅ 迷你花园接口**。`coq/` 下 17 个 `.v` 加单一入口 `All.v` 已通过 jsCoq SDK 的 Coq 内核实编译（`F1_Syntax` / `F1_Assign` / `F1_Enum` / `F1_EnumExact` 含精确 `|φ| ≤ n` 口径与严格超集反例，Coq F1 已退出；`F2_Nam` 闭合 #1 组合半边与 `RR_exists_unique`，`F2_Sat` 给出参数化模型 + Tarski 子句 + `sat_unique`，`F2_Oracle` 给出字符串↔AST 编码桥、`encode_inj`、`satStr` 与 `O_f` 子句，`F2_RR` 把 `satStr` 代入 `RR` 并给出 `rr_exceeds_bounded` / `F2_exit`，`F3_Hierarchy` 以 `Fixpoint` 结构递归给出 `Rk` 十步递推 / `RRf_step_upper` / `L_expanded`，**不是单调性定理**）；`lean/` 下 27 个文件已通过 Lean 4.20.0 实编译，覆盖符号编码、长度可判定、枚举完备性、Tarski 归纳唯一性、`O_f` 子句、`Nam_f(n)` 有限性与 `RR(f)(n)` 存在唯一、`Rk` 的 10 步有限递推与 `L` 的展开，以及 `Λ₁ ⊂ Λ₂ ⊂ Λ₃` 的有限字母表链与编码单射；`F1_EnumExact.lean` 把 `Nam_f(n)` 的候选集收紧到精确的 `|φ| ≤ n`（按符号权重），并给出"有限超集为严格超集"的可判定反例；`F3_Monotonicity.lean` 机器检查了 A 级单调性的组合半边（`RR_mono` / `RR_strict_of_gain`），并用 `g1_not_automatic` 证明逐字保命名不是免费的；`F3_Interpretation.lean` 把 §4 的"可解释片段"形式化为 `Interpretation`（翻译 + 有界开销），得 `RR_mono_via` / `RR_strict_via` 与 `G1Closed`；`F3_Adequate.lean` 把 G1′ 与 G2 合并为单一假设 `AdequateStep`，归纳出 9 步链并给出**条件性 #6**（`R₁(N) < R₁₀(N+9K)`），同时用 `budget_shift_necessary` 证明预算偏移不能无条件消去；`F4_Tower.lean` 把 Λ₄ 宇宙塔落成**参数化骨架**（`TowerSpec` 字段为显式参数，不构造 ZFC + 宇宙公理模型），并机器检查 Λ₅ 三处截断的有限性；`F4_Garden.lean` 把塔顶 `U(10)` 接进 `F2Sat.Model` 使 F2 语义链抵达 Λ₄，并给出 `GardenGap` 下的**条件性 #13**（`Λ₅ < LNGN`）；`F3_Lambda23Sem.lean` 补齐 Λ₂/Λ₃ 的语义侧（`Sem3` 参数化接口、精确 `|φ|≤n`、`RR3` 唯一性、零开销嵌入下的无偏移单调性、条件性严格性）；`F3_LambdaChain.lean` 给出**完全构造、无参数的严格链**（`strict_chain`，`4 < 8 < 12`）与 `embeds_not_enough`（严格字母表扩张且保命名，无对角增益则 RR 不变），但这是链的形状/机制，**不是 §4 真实数值链的证明**。`F4_Elementary.lean` 给 11 层**每层**装上参数化 `F2Sat.Model`，以 `Elementary`（一步初等嵌入保真）为显式参数证明 **`elementary_chain`**（10 步真实归纳，U(0) 满足 ↔ 沿复合嵌入到 U(k) 满足）与 `TheoryAlong` 有限理论传播，并给出 `towerRRChain` 的 11 个 RR 值有限可枚举链、条件性 `towerRR_chain_nondecreasing`、`UniverseAxiomBundle`（四条签字栏收成单一接口）与 `towerSpecOfBundle`（只装配规格，**未证接口可居留**）；`gardenOfBundle` 是退化花园，仅证塔顶字段能装进 `GardenSpec`。`F4_Resident.lean` 给 `UniverseAxiomBundle` 一个**可居留**的具体有限实例 `finBundle`（`U(i)=Fin(i+2)`），`finBundle_spec` 证明装配结果正是 `finTower`，骨架不空洞；`finLayerBundle` 给出具体 `mem`/`eq`/`natEmb`，并定义量词无关片段 `NoEx`，**`fin_sat_qf_preserves`**（真实归纳，一步嵌入保真满足是定理而非参数）与 **`finTower_qf_chain`**（10 步传播，无需 `Elementary` 假设）；`towerRkGrid` 给出 11×11 有限网格。诚实边界：这是有限组合塔，四条签字栏取 `True`，`finEmbed` 单射非满射故 `F.ex` 不保真，完整 `Elementary` 仍是参数；`real_tower_not_built` 显式声明真塔未构造。`F4_ZFSet.lean` 把塔升级为**树编码的有限累积层级**：`ZSet` / `rank` / `chain` / `memZ` / `cumLevel n`，`zfcTower` 的四条签字栏从 `True` 换成真定义（`clauseSatisfiesPrev` / `clauseUniverse` / `clauseMemAgrees` / `clausePrevModel`），`tower_clauses_hold` 证四条都成立，`tower_strict` 证每步**严格扩张**（rank-(i+3) 集合不在前层像里），`zfcBundle` 使接口由真子句居留，`zfc_towerTopRR_upper` 把 F2 语义链接到塔顶。诚实边界：`memZ` 非外延属于、`rank` 是 `Nat`、层是有限截断，`not_a_GU_model` 显式声明这不是 GU 模型；GU 没证没假设，#10 仍 P、#13 仍 U。mathlib4 源码与 8 个依赖包已搬来并用 `lake --packages=` 本地覆盖打通，但全量 742 模块约 2 模块/分钟，会话内不现实，本仓库仍不 `import Mathlib`。`F4_ZFSetExt.lean` 依据贡献者贴来的 mathlib 源码（已逐字节核对）在裸 Lean 复刻了 `PSet.Equiv` / `PSet.Mem` / `Quotient.lift₂` / `ZFSet.ext` 的结构：`zEquiv` 互模拟、`memZE` 外延属于、`ZSetQ` 商、`MemQ` 良定义证明、**`extQ`** 商上外延公理，把"∈ 一致"从子节点出现升级为外延属于，填掉 `F4_ZFSet` 自列的一个缺口。`F4_TGAxioms.lean` 依据贡献者搬来的三个完整仓库（`verimath/set` `TG0.v`、`egal` `Foundation.mg` + `mgcheck.ml`、`felix` `foundation.md` + `prelude.tex`）把整套 TG/GU 公理清单抄成参数化 `TGSpec`，用 `TGPartial`+ `zsetQPartial` 居留我们塔已证的三条，并证 `bounded_level_not_V_kappa`（有限截断漏掉下一 rank 的集合）。`GUIn` 明确是字段而非定理；未居留 `TGSpec`、未引 `axiom`，`F4_ZFAlgebra.lean` 把 TG 清单的非 GU 部分（`zUPair`/`zRepl`/`uPairQ`、`TGZF`/`zsetQZF`）由参数变成具体定义 + 真定理；`F4_SemanticInstances.lean` 给出 `concreteSem3`（`embeds` 真证）、非退化 `concreteGarden`（`fLE` 真证为 0）、`concreteGap` 与实例化 `concrete_lambda5_lt`，以及 `concreteInterp`/`concrete_RR_mono`。G1′/G2 仍是开放数学缺口，`concreteGap.lngnF` 是平凡常数而非 LNGN 完整 `f`；仍非 GU 模型，`not_a_GU_model` 口径不变，`F4_ConcreteStep.lean` 第一次用真实 `satStr` + 真实 `RRf` 步（非 toy）：退化模型上 `G1Closed` 闭合但 `AdequateStep` 被证伪（`g1_closed_but_adequate_open`）；`natModel` 上 `natModel_gain_at_zero_K6` 给出 G2 首预算闭合，`natModel_step_strict_at_zero` 给出首个非条件性真实层次步严格不等式。gain 对所有 n、K=6 的 `Interpretation`、真实 `AdequateStep` 仍未闭合，`F4_AdequateInstance.lean` 用真实 AST 自同构定理 `sat_swap` 证出 `const0_uniqueNames_zero`，进而由证明居留 **`const0_adequate : AdequateStep natModel const0 6`**（G1′+G2 合体首次真构造），并给出每预算非条件性 `const0_step_strict`。`F4_ChainFirst.lean` 对 `f = id = Rk natModel 0` 复刻自同构定理，构造 `r0_adequate` 并**实例化 `chain_strict` 于 k=0**，得 `chain_first_strict`：真实 `Rk` 链上 Rayo → R₂ 首步的严格不等式。j≥1 的 `AdequateStep` 与 9 步链、预算偏移消去仍未闭合，`F4_FullChain.lean` 进一步给出 `ep2`/`ep3` 注入编码、`prefix3` 互异新符号有限族，并把"9 个 `AdequateStep` ⇒ 全链 #6 形状定理"精确成 `ONE_Adequate`/`full_chain_gap`（当前只有 j=0 闭合）。Coq 侧 `F3_Lambda123.v` 已把 Λ₂/Λ₃ 字母表、编码单射、泛型词枚举完备性、精确 `|φ|≤n` 候选集与零开销 `liftTo3` 平行落地（语法侧，严格性未证）；**`F4_ConcreteStep.v` 把 Lean 的真实语义实例按 Coq 常数赋值口径重做**：`degenerate_oracle_clause`/`degenerate_sat_f_independent` 证退化模型下子句与 oracle 图无关（含 `upd` 后的赋值），`degenerate_namList_nil` 使 `RRf`/`Rk`/`L` 全塌为 1，`degenerate_G1Closed` 由证明居留 G1′ 而 `degenerate_no_adequate`/`G1_alone_not_enough` 证 AdequateStep 失败；Coq 专有的 `natModel_oracle_fixedpoint` 表明常数赋值下 `O_f` 命名 f 的**不动点**（不是 Lean 的 `f(0)`），`noEx_namingExpansion` 把 NoEx 片段的解释问题归结为不动点集包含，`Fex` 会经 `upd` 打破常数性故未推广到全公式。真实层次步的 `AdequateStep` 仍未构造。**`F4_AdequateInstance.v` 进一步给出统一常数 oracle 的自同构定理** `sat_swap_const`/`const_uniqueNames_eq_c`、Coq 专有 `eqZeroForm`（`Fex` 打破常数赋值）、真实步上对每个预算闭合的 `const0_gain` 与非条件性 `const0_step_strict`（K=10），并由 `const0_G1_impossible` 证出该实例下任何 K 的 `Interpretation`/`AdequateStep` 不可居留（旧语义唯一命名 0，新语义只能唯一命名 1）——这是 Coq 常数赋值口径专有的真定理，精确说明不能照搬 Lean 构造。**`F4_StructuralBarrier.v` 把 Coq 侧的障碍证成结构性**：`sat_swap` 是第二套独立自同构（任意 commuting oracle、含 `Fex` 后的赋值），`oracle_fixedpoint_of_inj_natEmb` 把 `O_f ⇔ f m = m` 推广到任意 `natEmb` 单射的 `Model`，`coq_eqZeroPhi_impossible` 证无 oracle 公式真值与 m 无关因而不能唯一命名任何数，`noEx_no_uniqueNames_of_two_fixedpoints` 证两个不动点会杀死 NoEx 唯一命名，`coq_gain_witness_must_use_oracle` 给出真实增益见证的必要条件，`F4_coq_swap_boundary` 汇总。**`F4_TowerSkeleton.v` 是轻量塔骨架对账（不是第二座塔）**：`TowerSpec`/`embed_chain_injective`/`tower_clauses_are_unconstrained`/`lambda5Truncation`/`sumRange_finite`/`rrGrid_finite`/`tower_skeleton_is_mirror` 把 Lean 塔的纯组合条款镜像到 Coq 内核，四条集合论子句仍是字段，不引 GU。15 条等级一条未动。工程侧已补齐 `lean-toolchain` / `lakefile.toml` / `.github/workflows/ci.yml`，`lake build` 实测通过。**mathlib 不能闭合真塔（已核对 mathlib4 v4.20.0 源码）**：GU ≡ 存在强不可达基数，ZFC 内部证不了；但 Lean 宇宙层级本身可证 `Cardinal.univ_inaccessible`（`ℵ₀` 多个不可达基数），`Mathlib/SetTheory/ZFC/Basic.lean` 的 `ZFSet : Type (u+1)` 正是建在其上的 ZFC 编码模型——这是类型论宇宙层级的元性质，不是 ZFC 内部的 `V_κ`，`Type u` 仍不是 `V_κ`。且本仓库禁止引入大基数假设。**`Sat` 的参数化模型不是 ZFC 全集 V 的构造**；`Λ₁–Λ₃` 的"语言严格扩张 ⇒ 对角化单调性"仍有 **`AdequateStep` 的真实构造（= G1′ + G2 合体）与预算偏移消去** 两个缺口，故 #6/#7/#8 仍为 A；§4 真实 `Λ₁<Λ₂<Λ₃` 链仍未证明，#9 不提级；`F4` 骨架不闭合 `STATUS.md` #10（仍 P 纸面），#13 仍 U（仅条件性形式）；[STATUS.md](../STATUS.md) 15 条断言等级一条未动，P 级断言整体仍属纸面推导，请勿在博客或 README 中把本目录说成"已形式化验证"。

## 为什么分两个阶段

`Λ₁–Λ₃` 只用有限符号表、有限 Henkin 公理实例、有限公式集，原则上可在 ZFC 内的构造性片段中形式化；`Λ₄/Λ₅` 需要有限传递模型塔，依托 ZFC + Grothendieck 宇宙公理（[DEFINITION.md](../DEFINITION.md) 第 8 节），无法用"无公理、由检查器保证停机"的路线直接覆盖。先做前者，是为了把"良定义"这个卖点真正落到可编译代码上。

## 路线图

| 阶段 | 目标 | 退出标准 |
|---|---|---|
| **F0** 占位 | 目录结构、命名约定、禁止事项写清 | 本 README 与 coq/、lean/ 的 README 就位 |
| **F1** 编码层 | 显式 Gödel 编码、符号表、公式长度计数、变量赋值 | 可对 `length(φ) ≤ n` 做可判定计算 |
| **F2** 语义层 | `Sat` 的 Tarski 归纳、`Sat_f` 的 oracle 子句、唯一性条件 | 可命名集有限性引理、`RR(f)(n)` 存在唯一引理 |
| **F3** 层级层 | `Rₖ` 有限递推、`Λ₁–Λ₃` 的语言扩张 | 递推无循环检查；对应 `STATUS.md` #1–#9 具备提级依据 |

`Λ₄/Λ₅` 的形式化列为**开放方向**，不设阶段编号，避免被误读为已在计划内可交付。

## 目录约定

```
formalization/
├── README.md              本文件
├── coq/README.md           Coq 路线（F2 退出、单一 Load 链、检查命令、边界）
├── coq/All.v               单一拓扑 Load 入口（jsCoq SDK 无 .vo 编译）
├── coq/F1_Syntax.v        符号编码与 length_ok 可判定
├── coq/F1_Assign.v        变量索引有界性
├── coq/F1_Enum.v          words / formulas_upto 枚举完备性
├── coq/F1_EnumExact.v     精确 |φ|≤n 有界公式集、超集严格性反例
├── coq/F2_Nam.v           抽象 sat、namList、RR_exists_unique（#1 组合半边）
├── coq/F2_Sat.v           Form AST、参数化 Model、Tarski 子句、sat_unique
├── coq/F2_Oracle.v        字符串↔AST 桥、encode_inj、satStr、O_f 子句
├── coq/F2_RR.v            RRof、rr_exceeds_bounded、F2_exit（Coq F2 退出）
├── coq/F3_Hierarchy.v     Rk 十步有限递推、RRf_step_upper、L_expanded
├── coq/F3_Lambda123.v     Λ₂/Λ₃ 字母表、编码单射、泛型词枚举、liftTo3 零开销注入
├── coq/F3_Monotonicity.v  A 级单调性组合半边、g1_not_automatic
├── coq/F3_Interpretation.v Interpretation / G1Closed / RR_mono_via
├── coq/F3_Adequate.v      AdequateStep、chain_strict、条件性 #6
├── coq/F4_ConcreteStep.v  退化模型 G1′ 闭合 / AdequateStep 证伪 / 不动点刻画
├── coq/F4_AdequateInstance.v 常数 oracle 自同构 / G2 闭合 / G1′ 证伪 / 非条件性严格步
├── coq/F4_TowerSkeleton.v  轻量塔纯组合骨架对账（非第二座塔、非 GU 模型）
├── coq/F4_StructuralBarrier.v 第二自同构 / 不动点刻画结构化 / 无 oracle 公式不可能 / 增益见证必要条件
├── lean/README.md         Lean 路线（状态、检查命令、语义边界）
├── lean/F1_Syntax.lean    符号编码与 lengthOk 可判定
├── lean/F1_Assign.lean    变量索引有界性
├── lean/F1_Enum.lean      words / formulasUpto 枚举完备性
├── lean/F2_Nam.lean       Nam_f(n) 有限、RR(f)(n) 存在唯一（抽象语义）
├── lean/F2_Sat.lean       Form AST、参数化 Model、Tarski 唯一性、O_f 子句、编码互逆
├── lean/F2_RR.lean        具体语义下闭合 #1 语义半边
├── lean/F3_Hierarchy.lean Rk 10 步有限递推、L 的展开式
├── lean/F3_Lambda123.lean  Λ₁⊂Λ₂⊂Λ₃ 有限字母表链、编码单射、枚举完备性
├── lean/F1_EnumExact.lean   精确 |φ|≤n 有界公式集、超集严格性反例
├── lean/F3_Monotonicity.lean A 级单调性组合半边、G1 机制性反例、两个缺口
├── lean/F3_Interpretation.lean 可解释片段、预算偏移单调性、G1Closed
├── lean/F3_Adequate.lean       AdequateStep、9 步条件性链、条件性 #6、偏移必要性
├── lean/F4_Tower.lean          Λ₄ 宇宙塔参数化骨架、Λ₅ 截断有限性（未构造模型）
├── lean/F4_Garden.lean         塔顶接 F2 语义链、Λ₅ 接口、条件性 #13
├── lean/F3_Lambda23Sem.lean    Λ₂/Λ₃ 语义接口、RR3、零开销嵌入、条件性严格性
├── lean/F3_LambdaChain.lean    完全构造严格链、扩张不够定理（非真实 Λ 链）
├── lean/F4_Elementary.lean     11 层参数化模型、初等传播链、宇宙公理接口装配
├── lean/F4_Resident.lean       可居留有限塔实例、量词无关片段保真、11×11 有限网格
├── lean/F4_ZFSet.lean          累积层级真语义塔、四条签字栏定理、严格扩张、塔顶 RR 链接
├── lean/F4_ZFSetExt.lean       结构互模拟、外延属于商、商上 ZFC 外延公理
├── lean/F4_TGAxioms.lean       TG/GU 完整公理清单（参数化）、三仓库对账、有限截断非 V_kappa
├── lean/F4_ZFAlgebra.lean      具体 ZF 代数、商上 uPairQ、TGZF 由真定理居留
├── lean/F4_SemanticInstances.lean  具体 Sem3 / 非退化花园 / GardenGap 实例 / #13 形实例化定理
├── lean/F4_ConcreteStep.lean       真实 satStr/RRf 步上的 G1′ 闭合、G2 首预算闭合、非条件性严格层次不等式
├── lean/F4_AdequateInstance.lean   自同构定理、唯一命名数只能是 0、AdequateStep 真实例 (const0, K=6)
├── lean/F4_ChainFirst.lean        id 层 AdequateStep、chain_strict 于 k=0 的实例化 (Rayo → R₂ 首步)
└── lean/F4_FullChain.lean         显式 ep2/ep3 编码、prefix3 有限族、全链缺口 ONE_Adequate 精确化
```

后续新增文件按 `F<n>_<主题>.v` / `F<n>_<主题>.lean` 命名，`n` 对应上表阶段号；每个文件头部注明对应 `DEFINITION.md` 的节号与 `STATUS.md` 的断言编号。

## 硬性约定

1. 每个引理必须标注它服务于 `STATUS.md` 的哪一条断言；**提级只在机器检查通过后**提出 PR。
2. 不得引入"更大的数"作为构造材料（防 salad 原则同样适用于代码）。
3. 不得把宇宙公理、大基数假设偷偷写进 `Λ₁–Λ₃` 的片段里。
4. 编译/检查命令写进各子目录 README，由 CI 运行；CI 失败时不得在博客宣称形式化进展。

## 可借鉴的社区生态

- GitHub 仓库 choukh/Googology（Coq巨大数論）：Coq 8.10~8.15、构造性序数、FGH、无公理无 LEM。
- 使用 Agda 无公理化定义大数的仓库：其"协作须知"强调由检查器保证停机、定义与记号无关。

**Coq F4 两路并进（补记）**：`F4_AdequateInstance.v` 真实层次步 + `F4_TowerSkeleton.v` 轻量塔骨架对账同时落地。前者 `sat_swap_const` 是常数 oracle `c` 下对真实 `Form` AST 的结构归纳自同构（含 `upd` 后任意赋值），`const_uniqueNames_eq_c` 证"唯一命名数只能是 c"；`const0_gain` 在真实 `satStr`/`RRf` 步上对每个预算闭合 G2，`RR_strict_of_gain_via` 剥掉未使用的 `Interpretation` 参数后给出非条件性 `const0_step_strict`。**关键结论**：`const0_G1_impossible` 证出该实例下任何 K 的 `Interpretation` 都不存在（旧语义唯一命名 0，新语义 `g ≡ 1` 只能唯一命名 1），`const0_no_adequate` / `F4_coq_adequate_boundary` 把"G2 闭合但 G1′ 被证伪"写成机器检查事实——这是 Coq 常数赋值口径专有、Lean 侧没有的真定理。后者把 Lean 塔的**纯组合条款**镜像过来交叉检查：11 层有限、10 步复合单射、四条款为字段且取值未约束、Λ₅ 三处截断有限、11×11 RR 网格有限，`tower_skeleton_is_mirror` 写死"只是镜像，不是第二座塔、不是 GU 模型"。`All.v` 现为 17 个 `.v` 的单一拓扑 Load 链，jsCoq 内核全链实编译通过（负例照常报错）。#6/#7/#8 仍 A、#10 仍 P、#13 仍 U，15 条等级一条未动。

**Coq F4 具体语义实例（补记）**：`F4_ConcreteStep.v` 在真实 `satStr`/`RRf` 上证出 `degenerate_G1Closed`（G1′ 由证明居留）与 `degenerate_no_adequate`（同模型 AdequateStep 不可居留），把"G1′ 单独不够"变成可检查事实；并给出 Coq 专有的 `natModel_oracle_fixedpoint`（`O_f ⇔ f m = m`）与 `NoEx` 片段上的 `noEx_namingExpansion`。`All.v` 现为 16 个 `.v` 的单一拓扑 Load 链，jsCoq 内核全链实编译通过（负例照常报错）。真实层次步的 `AdequateStep` / G2 仍未构造，#6/#7/#8 仍 A，15 条等级一条未动。

**Coq F3 收口（补记）**：`F3_Monotonicity.v` / `F3_Interpretation.v` / `F3_Adequate.v` 把 Lean 侧 A 级论证整条平行落地：`g1_not_automatic` 反例、`Interpretation`/`G1Closed`/`DiagonalGainVia`、`AdequateStep`/`chain_strict`/`rayo_lt_L_of_adequate`/`budget_shift_necessary`。`All.v` 现为 16 个 `.v` 的单一拓扑 Load 链，jsCoq 内核全链实编译通过（负例照常报错）。Coq 侧 F3 的**语法 + 组合侧到顶**，但真实语义的 G1′/G2 未构造、#6/#7/#8 仍 A，15 条等级一条未动。

**第三条路线（数值，非证明）**：仓库根 `native_check/` 的 C++17 检查器把 F1 编码、F2 `satStr`/`RR`、F3 `Rk` 与 A 级 toy 在小预算下重算成真实数字，12 项检查全绿，并数值确认了 Coq 常数 `assignOf` 与 Lean `x₀←m` 的口径差异。它不构造 `AdequateStep`、不闭合 G1′/G2，15 条等级一条未动。
