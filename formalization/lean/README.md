# lean/ — F4 参数化骨架（Lean 4.20.0 实编译）

**状态**：Lean 路线 **F1 已退出 → F2 已退出（参数化模型版语义）→ F3 语法侧退出（大小单调性仍 A）→ F4 参数化骨架（宇宙塔未构造）+ 逐层初等传播链 + 可居留有限实例 + 累积层级真语义塔（外延属于商）+ TG/GU 公理清单对账 + 具体 ZF 代数 + 语义接口具体实例 + 真实层次步 G1′/G2 具体闭合 + AdequateStep 真实例 + 层次链首步实例化 + 全链缺口精确化 + Λ₅ 迷你花园接口**。27 个 `.lean` 文件全部用 Lean 4.20.0 实编译通过，F1 精确口径已收口，A 级论证已收敛为单一明确接口并给出条件性 #6，Λ₄ 宇宙塔落成参数化骨架，Λ₅ 落成参数化接口并给出条件性 #13，Λ₂/Λ₃ 补上参数化语义接口与零开销嵌入，并给出完全构造的严格链与"扩张不够"定理；Λ₄ 塔补上逐层初等传播链与单一宇宙公理接口，无 `sorry` / `admit` / 公理 / 大基数。与 [../coq/README.md](../coq/README.md) 平行，任一路线先跑通即可，不要求双份实现。

**目标片段**：`Λ₁–Λ₃`（F1 → F2 → F3，见 [../README.md](../README.md)）；F4 为 `Λ₄/Λ₅` 的**参数化骨架**，不设正式阶段编号。

**待办（按阶段）**

- [x] F1：`F1_Syntax.lean` — `xᵢ` 单符号、显式 Gödel 编码（`code_inj`）、`lengthOk` 可判定、`symsUpto` 有限枚举
- [x] F1：`F1_Assign.lean` — `varsOf`、长度预算下变量索引有界（`var_bound_of_size`）
- [x] F1：`F1_Enum.lean` — `mem_words` 完备性、`size_mem_formulasUpto`、`formulasUpto n` 为有限 List
- [x] F1：`F1_EnumExact.lean` — `symsUpto_bound` / `symsUpto_spec_iff`、精确有界集 `formulasExact n`、`mem_formulasExact ↔ size phi ≤ n`、`formulasUpto_strict_superset`（证有限超集确为严格超集）
- [x] F2：`F2_Nam.lean` — 抽象语义接口、`UniqueNames`、`namList` = **精确** `|φ| ≤ n` 下的 `Nam_f(n)` 有限列表表示、`namList_exact`、`RR := listMax + 1`、`RR_exists_unique`
- [x] F2：`F2_Sat.lean` — `Form` AST、参数化 `Model`、`sat` 的 Tarski 归纳、`SatClause` 与 `sat_unique`（`∀R` 的语法化）、`O_f` 子句、`encode` / `decodeFuel` 互逆、`decode_encode_append`、`encode_inj`、`satStr`
- [x] F2：`F2_RR.lean` — 把具体 `satStr` 代入 `F2Nam.RR`，得 `rr_exists_unique` 与桥接定理 `formSize_bounded_named`、`rr_exceeds_exact`、`rr_exceeds_bounded`
- [x] F3：`F3_Hierarchy.lean` — `Rk` 的 10 步有限递推、`L = Rk 10 (10^100)`、`L_expanded` 十层展开、`Rk_succ` / `L_is_nat`
- [x] F3：`F3_Lambda123.lean` — `Λ₁ ⊂ Λ₂ ⊂ Λ₃` 的**有限字母表链**（`Sym` / `Sym2` / `Sym3`）、显式 Gödel 编码 `code2` / `code3` 单射、符号权重、`syms2Upto` / `syms3Upto` 有限枚举 spec、泛型 `words'` 完备性、`size3_mem_formulas3Upto`、`liftTo3_inj`、`decodeForm_is_function`
- [x] F3：`F3_Monotonicity.lean` — A 级单调性的**组合半边**：`NamingExpansion`、`namList_mono` / `RR_mono`（语言扩张 ⇒ RR 不减）、`DiagonalGain` 接口、`RR_strict_of_gain` / `hierarchy_step_strict`、`Rk_step_eq`；toy sanity check（`toy_gain` / `toy_strict`）证严格性定理不空洞；`g1_not_automatic` 给出"oracle 替换不自动保命名"的可检查机制性反例
- [x] F3：`F3_Interpretation.lean` — G1 **收敛为精确存在性**：`Interpretation`（翻译 `tr` + 保唯一命名 + 有界开销 `K`）、`namList_mono_via` / `RR_mono_via`（预算偏移下 RR 不减）、`DiagonalGainVia` / `RR_strict_via`、`interp_of_namingExpansion`（上轮接口是 `tr=id, K=0` 特例）、`Rk_succ_eq_RRf`、`G1Closed`、`hierarchy_step_mono_via` / `hierarchy_step_strict_via`；`toyInterp` 为**非恒等**翻译且语义不同，`toy_RR_strict_via` 证完整严格性链条不空洞
- [x] F3：`F3_Adequate.lean` — G1′ 与 G2 **合并为单一假设** `AdequateStep M f K`（`.interp` = G1′ 闭合、`.gain n` = G2 闭合）；`interp_of_adequate` 给出 `G1Closed`；`step_strict_of_adequate`；`namList_budget_mono` / `RR_budget_mono`（预算单调，真实可证）；`chain_strict` 归纳出 9 步链；`rayo_lt_L_of_adequate` 得**条件性 #6** `R₁(N) < R₁₀(N + 9K)`，`rayo_lt_L_literal_of_adequate0` 给出 `K=0` 时字面 #6；`budget_shift_necessary` 用可检查 toy 证明预算偏移不能无条件消去
- [x] F3：`F3_Lambda23Sem.lean` — 补齐 Λ₂/Λ₃ 的**语义侧不对称**：`symSize3_sym3OfSym` / `liftTo3_size`（Λ₁→Λ₃ 注入**零开销 K=0**）、`formulas3Exact` / `mem_formulas3Exact` / `formulas3Upto_strict_superset`（精确 `|φ|≤n` 口径同步）、`UniqueNames3` / `namedBy3` / `namList3` / `namList3_exact` / `RR3` / `RR3_exists_unique`；`Sem3`（`sat` 为不透明字段、`embeds` 为"Λ₁ 可解释片段"字段）、`namList3_mono_of_embeds` / `RR3_mono_of_embeds`（**无预算偏移**的 RR 不减）、`namList3_budget_mono` / `RR3_budget_mono`、`layerBudget` / `RR3_at_layerBudget` / `layer_diagonalisation`；`DiagonalGain3` + `RR3_strict_of_gain3` 给出 Λ₁<Λ₃ 的条件性严格性
- [x] F3：`F3_LambdaChain.lean` — **完全构造、无参数的严格链**：`satA` / `satB` / `satC` 三层具体语义、`satAB_preserves` / `satBC_preserves`、`namList3_AB` / `namList3_BC` / `RR3_AB_non_strict` / `RR3_BC_non_strict`、精确 `listMax_A/B/C` 与 `RR3_A/B/C_eq`、`strict_chain`（`4 < 8 < 12`）与 `strict_chain_at_layerBudget`；`satB_noGain` + `embeds_not_enough` 证明**严格字母表扩张 + 保全部旧命名 + 有新公式，仍可能 RR 不变**，钉死"语言扩张本身不够"
- [ ] F3（**G1′ 剩余缺口**）：为真实 `satStr M f → satStr M (RRf M f)` 构造出 `Interpretation`，即证明"新 oracle 的图编码旧 oracle 的图"并给出对象语言内的可定义性论证。`G1Closed` 已把这句模糊话写成精确的存在性命题；`F2_Sat.Model` 刻意把背景理论留白，故本仓库不闭合它
- [ ] F3（**G2 缺口**）：对真实 `Sat_f` 证出 `DiagonalGain`（Rayo 对角化存在性引理），需具体 `V` 模型 + 对象语言内满足关系编码
- [ ] `AdequateStep` 的实际构造：这正是 G1′ + G2 的合体，`F2_Sat.Model` 把背景理论留白，本仓库不闭合它。`chain_strict` / `rayo_lt_L_of_adequate` 是**条件性定理**（结构是参数，非公理），把"结构性理由（A）"精确成了一个未来形式化必须满足的存在性命题
- [ ] #6/#7/#8 提级：`AdequateStep` 序列构造出来、且预算偏移消掉（K=0 或无偏移 gain）后才可能把 A 提到 P；**本目录不宣称已完成**
- [x] F4（骨架）：`F4_Tower.lean` — `TowerSpec`（U(0)⊂…⊂U(10) 的嵌入/性质字段全部为**显式参数**）、`towerIndices` / `tower_indices_finite` / `tower_height`、`embedChain` / `embed_chain_injective` / `embed_top_injective`、`tower_no_limit_rule`；`Truncation` / `lambda5Truncation`（Λ₅ 三处有限截断）、`sumRange` / `mem_sumRange` / `sumRange_finite`、`henkin_instances_finite`、`cnf_initial_bounded`、`tower_consult_bounded`
- [x] F4（传播）：`F4_Elementary.lean` — `LayerBundle` / `layerModel`（11 层**每层**都有参数化模型）、`embedAssign` / `embedAssign_succ`、`Elementary`（一步初等嵌入保真子句为显式参数）、**`elementary_chain`**（10 步真实归纳：U(0) 满足 ↔ 沿复合嵌入到 U(k) 满足）/ `elementary_top`、`TheoryAlong` / `theoryAlong_of_base` / `theoryAlong_top`（有限理论前段传播）、`tower_levels_distinct`（塔不塌）、`gardenOfBundle`（**退化**花园，仅证塔顶字段可喂进 `GardenSpec`）/ `topModel_eq_layerModel` / `towerTopRR_eq`、`towerRRChain` / `towerRRChain_length` / `mem_towerRRChain`（11 个 RR 值的有限可枚举链）、`TowerExpansion` + `towerRR_nondecreasing` / `towerRR_chain_nondecreasing`（**条件性**不减，严格性未证）、`UniverseAxiomBundle` + `towerSpecOfBundle` / `towerSpecOfBundle_fields` / `assembled_tower_finite`（四条签字栏收成单一接口并装配，**未证该接口可居留**）、`towerRk` / `towerRk_is_fun` / `towerRk_expanded`（F3 递推可在任一层跑）
- [x] F4（可居留实例）：`F4_Resident.lean` — `finEmbed` / `finEmbed_injective` / `finNatEmb` / `fin_natEmb_compat` / `fin_atom_preserves`、**`finTower`**（具体有限塔 `U(i)=Fin(i+2)`，`rankIndex i = i`，四条签字栏取 `True`）、**`finBundle`** / `inhabited_universe_bundle` / `finBundle_spec`（`UniverseAxiomBundle` **可居留**，`towerSpecOfBundle` 装配结果正是 `finTower`）、`finLayerBundle`（具体 `mem`/`eq`/`natEmb`）、`NoEx`（量词无关片段）、**`fin_sat_qf_preserves`**（对 `NoEx` 公式，一步嵌入保真满足是**定理**而非参数）、**`finTower_qf_chain`** / `finTower_qf_top`（10 步传播，**无需 `Elementary` 假设**）、`finTower_theory_top`、`fin_towerRRChain_length`、`towerRkGrid`（11×11 有限网格）/ `towerRkGrid_length` / `towerRkGrid_row_length` / `towerRkGrid_flat_finite`、`real_tower_not_built`（显式声明真塔未构造）
- [x] F4（累积层级真语义）：`F4_ZFSet.lean` — `ZSet`（`Fin` 索引良基树编码）/ `rank` / `chain` + `rank_chain` / `memZ` + `memZ_chain`、`cumLevel n := {z : ZSet // rank z ≤ n}`、`cumEmbed` / `cumEmbed_injective` / `cumEmbed_rank` / `cumEmbed_memZ`；四条签字栏换成**真定义** `clauseSatisfiesPrev` / `clauseUniverse` / `clauseMemAgrees` / `clausePrevModel`，**`zfcTower`**（`U i = cumLevel (i+2)`）与 **`tower_clauses_hold`**（四条全为定理）、**`tower_strict`**（每步严格扩张：rank-(i+3) 集合不在前层像里）/ `tower_strict_all`、`zfc_embed_chain_injective` / `zfc_tower_finite`；`zfcBundle` / `zfcBundle_spec` / `inhabited_real_clause_bundle`（接口由真子句居留）；`zfcNatEmb` / `zfcLayerBundle` / `zfcGarden` / `zfc_topModel_eq` / **`zfc_towerTopRR_upper`**（F2 Tarski/satStr/RR 链抵达这座塔的塔顶）；`not_a_GU_model`
- [x] F4（外延属于，源于贡献者贴来的 mathlib 源码）：`F4_ZFSetExt.lean` — 逐字节核对 `Mathlib/SetTheory/ZFC/Basic.lean`（807 行）与 `Mathlib/SetTheory/Cardinal/Regular.lean` 与本地 v4.20.0 checkout 一致；照 `PSet.Equiv` / `PSet.Mem` / `Quotient.lift₂` / `ZFSet.ext` 的结构在裸 Lean 复刻：`zEquiv`（结构互模拟）/ `zEquiv_refl` / `zEquiv_symm` / `zEquiv_trans` / `zSetoid`、`memZE`（"y 互模拟于 x 的某孩子"，替换 `F4_ZFSet.memZ` 的裸子节点出现）、`memZE_mk` / `memZE_congr_left` / `memZE_congr_right` / **`memZE_ext`**（外延性）、`ZSetQ := Quotient zSetoid` / `mkQ` / `mkQ_eq` / **`MemQ`**（`Quotient.lift₂` + 真良定义证明）/ `memQ_mk` / **`extQ`**（商上的 ZFC 外延公理）/ `MemQ_welldefined` / `quotient_rep`。**不 `import Mathlib`**，用的是裸 Lean 自带的 `Quotient`
- [x] F4（TG/GU 清单对账，源于贡献者搬来的三个仓库 zip）：`F4_TGAxioms.lean` — 已解包并精读 `verimath/set` 的 `src/TG0.v`（Coq `Module Type TG`：`Parameter GU : set->set` + `GUIn`/`GUTrans`/`GUUPair`/`GUPower`/`GUUnion`/`GURepl`/`GUMin`）、`egal` 的 `formaldocs/Foundation.mg`（`UnivOf` + `UnivOf_In`/`UnivOf_TransSet`/`UnivOf_ZF_closed`/`UnivOf_Min`，`src/mgcheck.ml` 硬编码四个 axiom id）、`felix` 的 `docs/foundation.md` + `library/prelude.tex`（`\cumul{A}` 最小宇宙 + 六条 `universe_*` + `universe_nested`）。**`TGSpec S`** 把整套清单抄成 `structure` 字段（**参数，不是 `axiom`**）；`tg_GUIn_is_given` / `tg_GU_is_primitive` / `tgspec_gu_clauses_are_parameters` 把"GU 存在是公理"写成可检查事实；`TGPartial` + `zset_In_ind_respects` / `zsetQ_In_ind` / `zsetQ_set_ext` / `zsetQ_EmptyE` / **`zsetQPartial`** / `tg_partial_inhabited` 用真定理居留我们塔已证的三条（外延、良基、空集）；**`bounded_level_not_V_kappa`** 是真缺口定理（每个 `cumLevel` 漏掉下一 rank 的集合，故有限截断非 `V_κ`）；`tower_clauses_cover` 把四条塔子句与 TG 清单对齐
- [x] F4（具体 ZF 代数）：`F4_ZFAlgebra.lean` — `zChildren` / `zMk` / `zUPair` / `zUnion` / `zRepl` / `zPower` 全为**定义**；`zUPairI1` / `zUPairI2` / `zUPairE`、`zReplI` / `zReplE` 是 `memZE` 上真证的特征定理，`zEquiv_mk_of_pointwise` 是真证的尊重性定理；`uPairQ`（`Quotient.lift₂` + 真良定义证明）/ `uPairQ_mk` / `uPairQ_I1` / `uPairQ_I2` / `uPairQ_E`；`TGZF` + **`zsetQZF`** / `tgzf_inhabited` 把 TG 清单的非 GU 部分由真定理居留（`set_ext = extQ`、`In_ind = zsetQ_In_ind`）；`tg_no_GU_in_zsetQ` 声明 GU 未供给
- [x] F4（语义接口具体实例）：`F4_SemanticInstances.lean` — **`sem3Sat`** + `sem3Sat_of_ex` / `sem3Sat_lift` + **`concreteSem3`**（`Sem3` 由 `liftTo3_inj` + `Classical.choose_spec` 真证 `embeds`）、`concrete_namList3_mono` / `concrete_RR3_mono`；**`concreteGarden`**（非退化花园：`gardenClause = i≤10 ∧ c≤10`、`definable = m=0`）、`concrete_mOf` / `listSum_eq_zero_of_all_zero` / `concrete_gardenSet_all_zero` / **`concrete_fLE_eq_zero`**；**`concreteGap`**（真 `GardenGap` 实例）+ **`concrete_lambda5_lt`**（实例化而非仅条件性的 #13 形定理）/ `concrete_lambda5_eq_zero`；`concreteInterp` / `concrete_RR_mono`；`open_gaps_are_mathematical`
- [x] F4（真实层次步的具体闭合）：`F4_ConcreteStep.lean` — **不是 toy 语义，用真实 `satStr` + 真实 `RRf` 步**。退化模型 `degenerateModel`（`natEmb` 常数）下 `degenerate_assignOf` / `degenerate_sat_m_independent` / `degenerate_satStr_m_independent` / `degenerate_no_uniqueNames` / **`degenerate_namList_empty`** / `degenerate_rr_eq_one` / `degenerate_RRf_eq_const` / **`degenerate_RRf_fixed`**；**`degenerate_G1Closed`** 把 `G1Closed` 在真实 `satStr`/`RRf` 上由 identity interpretation 真证闭合（K=0）；`degenerate_no_gain` / **`degenerate_no_adequate`** / **`g1_closed_but_adequate_open`** 钉死"G1′ 单独闭合不足以推严格性，A→P 仍需 G2"。非退化侧：`satStr_nil` / **`natModel_namList_zero_empty`** / `natModel_rr_zero`、 **`natModel_oracle_1_0`**（`O_g(x₁,x₀)` 语义精确为 `g 0 = m`）、`gOraclePhi` / `gOraclePhi_size` / `natModel_step_g_unique`、**`natModel_gain_at_zero_K6`**（真实 oracle 步上的 G2，首预算 n=0，K=6，见证 `encode (Form.oracle 1 0)` 命名 1）、**`natModel_step_strict_at_zero`**（首个**非条件性**真实层次步严格不等式 `RR(sat_f,0) < RR(sat_{RRf f},6)`，不消费 `Interpretation`/`AdequateStep`）、`remaining_open_boundary`
- [x] F4（AdequateStep 真实例）：`F4_AdequateInstance.lean` — **`swapNonzero`** / `swapNonzero_involutive` / `swapNonzero_zero` / `swapNonzero_apply_m`；**`sat_swap`**（真实 `Form` AST 上结构归纳的自同构定理，oracle 子句在 const0 下化为 `s j = 0`）/ `assignOf_swap` / `satAt_swap` / **`satStr_swap`** / **`const0_uniqueNames_zero`**（`satStr natModel const0` 唯一命名数只能是 0，关于真实检查器的语义定理）；`listMax_eq_zero_of_all_eq_zero` / `const0_namList_all_zero` / `const0_listMax_zero`；`eqZeroPhi` / `eqZeroPhi_size` / **`eqZeroPhi_unique`**（oracle-free 公式在任意 oracle 下唯一命名 0）；**`const0_interp`**（G1′ 在非退化真实步上闭合，K=6）/ **`const0_gain`**（G2 对**每个预算 n** 闭合）/ **`const0_adequate`**（`AdequateStep natModel const0 6` 由证明居留，G1′+G2 合体首次真构造）/ `const0_G1Closed` / **`const0_step_strict`**（每预算非条件性严格不等式，实例化 `step_strict_of_adequate`）/ `r0_not_const0`
- [x] F4（层次链首步实例化）：`F4_ChainFirst.lean` — **`sat_swap_id`**（`f = id = Rk natModel 0` 的自同构定理，oracle 子句化为 `s i = s j`）/ `satAt_swap_id` / `satStr_swap_id` / **`id_uniqueNames_zero`**；`id_namList_all_zero` / `id_listMax_zero` / `id_interp` / `id_gain` / **`r0_adequate`**（`AdequateStep natModel (Rk natModel 0) 6`）/ `r0_G1Closed` / `id_step_strict`；**`chain_first_strict`**（实例化 `chain_strict` 于 k=0，得 `RR(sat_{Rk0}, n) < RR(sat_{Rk1}, n+6)`，真实层次函数上的 **Rayo → R₂ 首步非条件性**不等式）
- [x] F4（全链缺口精确化）：`F4_FullChain.lean` — **`ep2`/`ep3`** 显式注入编码（`ep2_inj`/`ep3_inj`/`ep3_of_ep2`/`code2_ep2`/`code3_ep3`）；**`prefix3`** + `length_prefix3`/`mem_prefix3`/`prefix3_all_theta`/`prefix3_nodup`（n 个互异的新 Λ₃ 符号，真有限族）；`listMax_eq_zero_of_no_mem`/`RR_eq_one_of_namList_empty`；**`ONE_Adequate`** + **`full_chain_gap`**（把"9 个 `AdequateStep` → 实例化 `rayo_lt_L_of_adequate`"写成可检查定理）、`first_layer_is_closed`
- [ ] F4 真构造：`U(i)` 的集合论语义（`|U(i)|=V_β`、∈ 一致、满足前层理论、`Uᴜ(i)=U(i−1)`），需 ZFC + Grothendieck 宇宙公理与集合论库；本仓库把该依赖写成 `TowerSpec` 字段，**不消除它**，`STATUS.md` #10 仍是 P（纸面）
- [x] F4（接口）：`F4_Garden.lean` — `GardenSpec`（`Definable` / `gardenClause` / 塔顶语义全部为**显式参数**）、`topModel` 把 `U(10)` 喂进 `F2Sat.Model`，`towerTopRR_upper` 使 **F2 的 Tarski/satStr/RR 链真正接到 Λ₄ 塔顶**；`mOf` / `mOf_eq_some`（与 `F2Nam.namedBy` 平行）、`gardenSet` / `mem_gardenSet`、`listSum` / `fLE_is_finite_sum`、`iter` / `hyper10` / `Lambda5` / `Lambda5_is_nat`；`iter_le_of_step` / `iter_succ_lt_of_step`（10 重迭代的真实组合引理）；`GardenGap` + `lambda5_lt_LNGN_of_gap` 得**条件性 #13**，`gardenGap_not_free` 标明该差距未消
- [ ] `Λ₅ < LNGN`：仍 U / Open。`GardenGap` 是参数（逐点差距 + LNGN f 单调），条件性定理不改变分级

每个文件头部注明：对应 `DEFINITION.md` 节号、`STATUS.md` 断言编号、阶段号。

**检查命令**（实跑通过，Lean 4.20.0，`x86_64-unknown-linux-gnu`, commit `77cfc4d1a4f6`）：

```
lean -o F1_Syntax.olean F1_Syntax.lean
lean -o F1_Assign.olean F1_Assign.lean
lean -o F1_Enum.olean F1_Enum.lean
lean -o F2_Nam.olean F2_Nam.lean
lean -o F2_Sat.olean F2_Sat.lean
lean -o F2_RR.olean F2_RR.lean
lean -o F3_Hierarchy.olean F3_Hierarchy.lean
lean -o F3_Lambda123.olean F3_Lambda123.lean
lean -o F1_EnumExact.olean F1_EnumExact.lean
lean -o F3_Monotonicity.olean F3_Monotonicity.lean
lean -o F3_Interpretation.olean F3_Interpretation.lean
lean -o F3_Adequate.olean F3_Adequate.lean
lean -o F4_Tower.olean F4_Tower.lean
lean -o F4_Garden.olean F4_Garden.lean
lean -o F4_Elementary.olean F4_Elementary.lean
lean -o F4_Resident.olean F4_Resident.lean
lean -o F4_ZFSet.olean F4_ZFSet.lean
lean -o F4_ZFSetExt.olean F4_ZFSetExt.lean
lean -o F4_TGAxioms.olean F4_TGAxioms.lean
lean -o F3_Lambda23Sem.olean F3_Lambda23Sem.lean
lean -o F3_LambdaChain.olean F3_LambdaChain.lean
lean -o F4_ZFAlgebra.olean F4_ZFAlgebra.lean
lean -o F4_SemanticInstances.olean F4_SemanticInstances.lean
lean -o F4_ConcreteStep.olean F4_ConcreteStep.lean
lean -o F4_AdequateInstance.olean F4_AdequateInstance.lean
lean -o F4_ChainFirst.olean F4_ChainFirst.lean
lean -o F4_FullChain.olean F4_FullChain.lean
```

需设置 `LEAN_PATH` 指向发行包的 `lib/lean` 与本目录，`LD_LIBRARY_PATH` 指向 `lib` 与 `lib/lean`。无 error 输出即通过；负例 `theorem bogus : 1 = 2 := by rfl` 正常报错，说明检查有效。

**推荐用 lake**（已配置 `lakefile.toml` + `lean-toolchain`，无外部包、无需联网）：

```
cd formalization/lean
lake build
```

`.github/workflows/ci.yml` 跑同一 `lake build` + 负例 + 禁止项卫生 + `STATUS.md` 15 条等级计数；`.lake/` 与 `.olean` 已在 `.gitignore`。这些只是复现性改善，**不改变任何断言等级**。

**语义边界（必须随本目录一起读）**

- `DEFINITION.md` §1 的 `∀R` 在 `V` 上一阶量化，本目录**没有构造 ZFC 全集模型**。`Model` 把 `(D, mem, eq, natEmb)` 留作不透明参数；`SatClause` 把归纳条件写成六个构造子各一条 ↔ ，`sat_unique` 证任何满足条件的 `R` 与 `sat` 一致。这是 Tarski 归纳的**语法/结构版**，不是集合论内的满足关系构造。
- `satStr` 用 `decodeForm`（函数）从符号串恢复 AST，非法编码串语义为 `False`；因此 `namList` 精确对应「合法编码且唯一命名」的公式，`formulasUpto n` 只是有限超集。
- AST 的 `formSize := size ∘ encode` 与 F1 的符号串计数同源（`encode` 单射已证）。**F1 口径已收口**：`formulasUpto n` 按符号个数枚举，而 `DEFINITION.md` 的 `|φ|` 按符号权重计，故 `phi ∈ formulasUpto n → size phi ≤ n` **为假**（`formulasUpto_strict_superset` 给出 `n=2, [x₁,x₁]` 的可判定反例）。`formulasExact n` 过滤到精确 `size ≤ n` 集，`F2Nam.namList` 已改用它，`namList_exact` 把 `DEFINITION.md` §2 的 `Nam_f(n)` 定义写成机器检查的 ↔ 。
- `F3_Hierarchy.Rk` 是 `Nat` 上的结构递归，由 Lean 终止检查保证无循环、无极限序数规则；`L` 未求值（`F2RR.rr` 因 `Classical.choose` 为 `noncomputable`）。
- `F3_Lambda123.lean` 只形式化**语言扩张的语法侧**：有限字母表、编码单射、权重、有限枚举、解析函数性。**没有**给 `c_i` / `F_i` / `R_i` / `Θ(n)` 的指称语义（那要模型/理论），**没有**证 `RR(Rₖ) > Rₖ`。`decodeForm_is_function` 只说明合法串的 AST 唯一，是关于**解析唯一性**而非 RR 增长。
- **G1 的正确形式化不是"逐字保命名"**：`DEFINITION.md` §4 说的是"可解释片段"，`F3_Interpretation.lean` 据此把 `NamingExpansion` 推广为 `Interpretation`（允许翻译 `tr` 与有界开销 `K`），并用 `interp_of_namingExpansion` 证明前者恰是 `tr=id, K=0` 特例。`g1_not_automatic` 因此只排除了最窄的特例，**不**反驳一般解释版。代价是 RR 不等式带上预算偏移：`RR sat n ≤ RR sat' (n+K)`。
- **A 级论证的终点形态**：`rayo_lt_L_of_adequate` 是机器检查的**条件性 #6**——在 `∀ j<9, AdequateStep M (Rk M j) K` 下得 `R₁(N) < R₁₀(N+9K)`。`AdequateStep` 是 structure 字段（参数，不是公理），未构造。右端预算带 `9K` 偏移，`budget_shift_necessary` 给出 toy 反例证这个偏移不能无条件丢弃；`RR_budget_mono` 说明方向反了（`RR sat' n ≤ RR sat' (n+K)`，所以带偏移的严格不等式推不出同预算的）。字面 #6 只在 `K=0` 版本成立，而 `g1_not_automatic` 的机制提示 `K=0` 恰是难档。
- **单调性拆成"已证 / 缺口"两半**：`RR_mono`（保命名 ⇒ RR 不减）和 `RR_strict_of_gain`（有新名字超过旧 max ⇒ RR 严格增）已机器检查；`hierarchy_step_strict` 把二者对准 `R_k → R_{k+1}`。但 `NamingExpansion` 与 `DiagonalGain` 对**真实** `Sat_f` 都还是假设接口，未证。`g1_not_automatic` 用具体 `natModel` 证明：仅把 oracle 图换掉（fOnly3 → gAll0）就足以破坏 `NamingExpansion`，故 G1 是真缺口。toy 例子只证明严格性定理不空洞，**不是** #6 的证明。
- **`STATUS.md` 15 条断言等级一条未动**：#1 语义半边闭合 ≠ 提级（#1 本就是 P）；#6/#7/#8 的 A 需要 **`AdequateStep` 实际构造 + 预算偏移消去**，条件性定理不等于提级，Sat 形式化 + 字母表链 + 组合单调性都不会自动把它们升 P；#9 有了代码对应物但同样不提级。`STATUS.md` 中 "A → P 需在 Coq/Lean 中把 `Sat`、`Sat_f`、`RR`、有限层递推全部形式化" 的字面清单已齐，组合单调性、预算单调、9 步条件性链也已机器检查，但 **`AdequateStep` 的真实构造（= G1′ + G2 合体）未闭合**，且预算偏移未消，故不触发提级。

**另一处口径注记（RR 空集）**：`DEFINITION.md` §2 把 `RR` 同时写成 `1 + max Nam_f(n)`（`max ∅ := 0`）与 `min{N : ∀m∈Nam, m<N}`。当 `Nam` 为空时二者相差 1（前者 1、后者 0）。本目录忠实于等式定义 `1+max`；`RRUpper` 因此带 `0 < N`，最小性在该约定下成立。这不影响非空情形，也不改变博客或 `STATUS.md` 的表述。

**Λ₂/Λ₃ 语义侧边界（F3_Lambda23Sem）**：`Sem3.sat` 是不透明字段，`c_i` / `F_i` / `R_i` / `Θ(n)` 的指称与所满足的理论**未构造**（需背景理论模型）；`Sem3.embeds`（§4 "前一层为可解释片段"）也是 structure **字段而非公理**，所以 `RR3_mono_of_embeds` 是条件性定理。与 `F3Interpretation.RR_mono_via` 不同，这里 `liftTo3` 保权重（`liftTo3_size`），故单调性**不需要预算偏移 K**。`DiagonalGain3` 未构造；非空洞性已由 `F3_LambdaChain.lean` 的 `strict_chain` 在**独立的完全构造 toy 语义**上给出（不依赖 `Sem3` / `F2Sat.Model`）。§4 真实的 `Λ₁<Λ₂<Λ₃` 数值链**仍未被证明**，`STATUS.md` #9 不提级。

**"链"的边界（F3_LambdaChain，务必先读这段再看 `strict_chain`）**：`strict_chain` 是机器检查的、完全构造、无参数、无 `Sem3.embeds`、无 `F2Sat.Model` 的严格不等式 `RR3 satA n < RR3 satB n < RR3 satC n`（`4 < 8 < 12`，对任意 `1 ≤ n`，含 `layerBudget`）。但它是**链的形状 / 组合机制**，不是 `DEFINITION.md` §4 那条真实数值链：`satA/B/C` 是手工固定的 toy 语义，真实的 `c_i` / `F_i` / `R_i` / `Θ(n)` 指称、背景理论与 `Definable` 未构造。`embeds_not_enough` 精确说明了差距所在：严格字母表扩张、保全部旧命名、甚至多了新公式，只要**没有对角增益**，`RR` 就不变 —— 这正是 G2 / `DiagonalGain3`（Rayo 对角化存在性引理）必须补上的东西，也是 #6/#7/#8/#9 仍不提级的原因。请勿把 `strict_chain` 说成"Λ₁<Λ₂<Λ₃ 已证明"。

**F4 第二层边界（F4_Garden）**：`Definable(m,i,P)`、`gardenClause`（`U(CNF(i))` 落在有限塔内）、塔顶 `mem`/`eq`/`natEmb` 全是 `GardenSpec` 字段；`hyper10 10` 只作符号常数定义、**从不求值**；`Lambda5` 是 `noncomputable`，因 `mOf` 用 `Classical.choose`。`lambda5_lt_LNGN_of_gap` 是机器检查的**条件性 #13**（`GardenGap` 为 structure 参数，非公理），把 U 级"结构性理由"精确成"有限截断 `fLE` 逐点小于 LNGN 完整 `f` + `f` 单调"。`gardenGap_not_free` 只说明该差距不是恒等式；真闭合 #13 需 LNGN 完整 `f` 的形式化，本仓库不做。

**F4 第三层边界（F4_Elementary）**：`elementary_chain` 是**真实的 10 步结构归纳**，不是把假设换个写法重述；但它的前提 `Elementary`（每步嵌入保真满足关系）仍是显式参数，`LayerBundle` 的 `memAt`/`eqAt`/`natEmbAt` 也是字段。`TheoryAlong` 是"沿嵌入链像传播的赋值"上的理论传播，**不是**"塔顶任意赋值都满足前层理论"——后者要满射性，本仓库没有。`gardenOfBundle` 的 `definable`/`gardenClause` 全为 `False`，只是退化花园，用来证塔顶字段能装进 `GardenSpec`，**不是** Λ₅ 迷你花园。`TowerExpansion` 对应 F3 的 `NamingExpansion` / `AdequateStep`，`towerRR_chain_nondecreasing` 只是条件性**不减**；严格性需 G2/Rayo 对角化引理，故 #6/#7/#8 仍 A。`UniverseAxiomBundle` 把四条签字栏收成单一接口，`towerSpecOfBundle` 只证明"接口能装配成 `TowerSpec`"，**未证接口可居留、未构造 V、未调用宇宙公理**；#10 仍 P、#13 仍 U。

**F4 第四层边界（F4_Resident）**：`finTower` 是**有限组合塔**（`Fin (i+2)`），不是 ZFC + Grothendieck 宇宙公理模型。`inhabited_universe_bundle` 只证明 `UniverseAxiomBundle` 接口**非空洞**，四条签字栏取 `True` 不代表 `V_β` 存在、∈ 一致或满足前层理论。为什么 `NoEx`：`finEmbed` 单射但**非满射**，`F.ex`（`∃ x : D`）不沿嵌入反映，所以完整微语言的 `Elementary` 仍是参数，只证了量词无关片段。`fin_sat_qf_preserves` 与 `finTower_qf_chain` 是真实归纳证明，`Elementary` 在这个片段上不再是假设。`TowerExpansion` 仍为参数，条件性不减未变严格性，#6/#7/#8 仍 A；#10 仍 P（纸面），#13 仍 U。**GU 与 mathlib 的精确关系（已核对 mathlib4 v4.20.0 源码，`lean-toolchain` = `leanprover/lean4:v4.20.0`，与本仓库编译器精确同版）**：`Mathlib/SetTheory/Cardinal/Regular.lean` 定义 `IsInaccessible c := ℵ₀ < c ∧ IsRegular c ∧ IsStrongLimit c`，并有 `univ_inaccessible : IsInaccessible univ.{u,v}`（源码注释原文："Lean's foundations prove the existence of ℵ₀ many inaccessible cardinals"）；`Mathlib/SetTheory/ZFC/Basic.lean` 的 `# A model of ZFC` 用 `PSet` 在 Lean 类型论内部商出 `ZFSet : Type (u+1)`，`ZFSet.choice` 由 Lean 选择公理证得。也就是说**Lean 的宇宙层级本身就白送了一族不可达基数**，`ZFSet` 这个 ZFC 模型正建在其上——所以"任何库都只能把 GU 当参数/公理"对 ZFC 内部成立，但在 Lean 里须修正为：这族"GU 式"宇宙来自**类型论宇宙层级的元性质**，不是 ZFC 内部构造出的 `V_κ`；`Type u` 仍不是集合论 `V_κ`，`ZFSet` 是编码出来的模型而非"V 已被造出"。全库 `grothendieck` 字样几乎都在范畴论（Grothendieck 构造/Abelian 公理/拓扑），**没有 GU 集合论宇宙公理的专门文件**。本目录禁止引入大基数假设，18 个 `.lean` 仍是裸 Lean、未 `import Mathlib`；装 mathlib 只能让序数/基数/有限集合论的组合引理更省事，**不能把 #10 从 P 提级、不能闭合 #13、不能把 `F4_Resident.finTower` 变成真塔**。

**F4 第十一层边界（F4_FullChain）**：`F4_FullChain.lean` 把"搞完最后一个"的缺口**精确化而非伪造闭合**：`ONE_Adequate` 是 9 层 `AdequateStep` 序列的类型，`full_chain_gap` 证明"若给出该序列，则 `rayo_lt_L_of_adequate` 给出 `Rk 1 (10^100) < Rk 10 (10^100 + 54)`"，`first_layer_is_closed` 标明目前只有 j=0 一层由证明居留。一般 f 的自同构定理、Tame/有限值域接口、`Rk natModel j` 的识别、k=8 的 `chain_strict` 实例化、K=0 字面 #6 **均未做**（文件头逐条写明）。所以 #6/#7/#8 仍 A、#10 仍 P、#13 仍 U，15 条等级一条未动。

**F4 第十层边界（F4_AdequateInstance + F4_ChainFirst）**：这轮把 `AdequateStep`（G1′+G2 合体）**第一次真构造出来**，且不是在 toy 语义上：`sat_swap` / `sat_swap_id` 是真实 `Form` AST 上的自同构定理，由此 `const0_uniqueNames_zero` / `id_uniqueNames_zero` 给出"唯一命名数只能是 0"的真实语义定理；`const0_adequate` 与 `r0_adequate` 由证明居留 `AdequateStep`，`const0_step_strict` 与 `id_step_strict` 对**每个预算 n** 非条件性成立，`chain_first_strict` 把 `chain_strict` 实例化于 k=0，得到真实 `Rk` 链上 **Rayo → R₂ 首步**的严格不等式。**仍未闭合**：`AdequateStep` 对 `Rk natModel j`（j≥1）未构造，故 9 步 `chain_strict` 与 `rayo_lt_L_of_adequate` 仍条件性、#6/#7/#8 仍 A；预算偏移 K=6 未消去（`budget_shift_necessary` 未反驳）；`r0_not_const0` 说明 const0 实例不能直接喂给链。`TGSpec`（GU）仍未居留，#10 仍 P、#13 仍 U，15 条等级一条未动。

**F4 第九层边界（F4_ConcreteStep，真实层次步）**：这轮第一次不在 toy 语义上谈 G1′/G2，而是用**真实 `F2Sat.satStr`** 与**真实 `F3Hierarchy.RRf` 步**。退化模型上 `G1Closed ... 0` 由 identity interpretation 真证闭合，但 `DiagonalGainVia` 与 `AdequateStep` 同时被证伪 —— `g1_closed_but_adequate_open` 把"A→P 升级条件必须 G1′+G2 同时闭合"写成可检查事实，与 `g1_not_automatic` / `embeds_not_enough` 一致。`natModel` 侧则给出真实步的 G2 首预算闭合（`natModel_gain_at_zero_K6`，K=6）和**首个非条件性严格层次不等式** `natModel_step_strict_at_zero`。**仍未闭合**：gain 对所有 n、`Interpretation` 在 K=6 的真实步构造、`AdequateStep` 对真实 `Sat_f` 的构造、`chain_strict` / `rayo_lt_L_of_adequate` 的实例化、预算偏移消去。故 #6/#7/#8 仍 A，#10 仍 P，#13 仍 U，15 条等级一条未动。

**F4 第八层边界（F4_ZFAlgebra + F4_SemanticInstances）**：`zUPair`/`zRepl` 等是**具体定义**，`uPairQ` 的良定义证明真跑了 `Quotient.sound`，`zsetQZF` 用 `extQ`/`zsetQ_In_ind`/`uPairQ_I1,I2` 居留 `TGZF`，`concreteSem3` 用 `liftTo3_inj` 真证 `embeds`，`concrete_fLE_eq_zero` 由 `mOf_eq_some` + 列表引理真证，`concreteGap` + `concrete_lambda5_lt` 把条件性 #13 实例化。**但**：`concreteSem3.sat` 正是 Λ₁ 语义的提升，无新命名力（与 `embeds_not_enough` 一致）；`concreteGap.lngnF` 是常数 1 的平凡逐点差距，**不是** LNGN 完整 `f`；`zUnion`/`zPower` 只在编码层定义，其外延特征定理未证；`TGSpec`（GU 部分）仍未居留。G1′（真实 oracle 步的 `Interpretation`）与 G2（真实 `Sat_f` 的 `DiagonalGain`）是**数学开放缺口**，由 `g1_not_automatic` / `embeds_not_enough` / `budget_shift_necessary` 钉死，不是代码偷懒；`AdequateStep` 对真实 `Sat_f` 仍未构造。`STATUS.md` #10 仍 P、#13 仍 U、#6/#7/#8 仍 A，15 条等级一条未动。

**F4 第七层边界（F4_TGAxioms，三仓库对账）**：贡献者把 `egal-main.zip` / `felix-main.zip` / `set-master.zip` 三个完整仓库都搬来了（`unzip -t` 全过），三份源码给出**同一套 GU 公理的三种实现**：`GU`/`UnivOf`/`\cumul` 都是 `Parameter`/`Axiom`/compiled manifest authority，`GUIn` 是**字段给的**而不是证出来的。`TGSpec` 把这份清单原样抄成参数化 `structure`，`TGPartial` 则由 `extQ`、商上良基归纳、空集三条真定理居留 —— 这就是"差多少"的可检查版本：差的是 `GU` 算子及其七条封闭/最小性子句，以及 `UPair`/`Union`/`Power`/`Repl` 的具体封闭。`bounded_level_not_V_kappa` 证了有限截断不是 `V_κ`。**仍未**居留 `TGSpec` 于任何类型、**仍未**引入任何 `axiom`：TG ≡ ZFC + 塔斯基公理 A ≡ 真类多强不可达基数，ZFC 证不了（哥德尔 II），本目录禁引大基数假设。#10 仍 P、#13 仍 U、#6/#7/#8 仍 A，15 条等级一条未动。

**F4 第六层边界（F4_ZFSetExt）**：贡献者贴来的两份 txt 已核对为 mathlib4 v4.20.0 原版（`Regular.lean` sha256 完全相同，`Basic.lean` 807 行一致），它们确认了此前的口径：`ZFSet := Quotient PSet.setoid`、`ZFSet.Mem := Quotient.lift₂ (· ∈ ·)`、`ZFSet.ext`；`IsInaccessible c := ℵ₀ < c ∧ IsRegular c ∧ IsStrongLimit c` 与 `univ_inaccessible`。本文件据此把塔的"∈ 一致"从 `memZ`（子节点出现）升级为 **`memZE` 外延属于 + `extQ` 商上外延性**，填掉 `F4_ZFSet.lean` 头部自列的一个真实缺口；`zEquiv` 是结构互模拟，与 `PSet.Equiv` 同形。但仍是**有限树编码**：`rank` 是 `Nat`、层是 `cumLevel` 有限截断、无 `V_β`、无 GU 模型。`extQ` 证的是这个商满足外延公理，不是 §4 的集合论塔被解决；`zfcGarden` 仍是退化花园。#10 仍 P、#13 仍 U、#6/#7/#8 仍 A，15 条等级一条未动。

**F4 第五层边界（F4_ZFSet）**：`zfcTower` 是在 Lean 类型论内部**树编码**的有限累积层级（类似 mathlib `PSet`/`ZFSet` 的做法但有限化），**不是** ZFC + GU 的模型。`memZ` 是"子节点出现"、非外延属于（没做互模拟商）；`rank` 是 `Nat` 非序数；层是有限截断 `cumLevel`，不是 `V_β` / Grothendieck 宇宙。GU（存在强不可达基数）**没证也没假设**：ZFC 证不了（哥德尔 II），本目录禁止引入大基数公理；Lean `univ.{u}` 不可达是类型论宇宙层级的元性质，不是 ZFC 内部的 `V_κ`。`tower_clauses_hold` 证明的是这四条**在此塔上成立**，不是 §4 那四条集合论断言被解决；`tower_strict` 是真实的严格扩张定理，不是把假设换个写法，`zfc_towerTopRR_upper` 把 F2 语义链接到了这座塔的塔顶。`zfcGarden` 仍是退化花园（`definable = False`），仅做接口适配，**不是** Λ₅ 迷你花园。#10 仍 P、#13 仍 U、#6/#7/#8 仍 A。

**依赖包现状**：用户已搬来 mathlib4 v4.20.0 源码 + 8 个 `lake-manifest` 外部包（`整合.zip`，1MB，8 个 `.tar.gz`，全部 `unzip -t` 通过），本机用 `lake --packages=<本地路径覆盖>` 绕开了 git clone / 联网；但 `lake build` 全量 742 模块实测约 **2 模块/分钟**（沙盒内），会话内跑不完，故**本仓库仍不 `import Mathlib`**，27 个文件全是裸 Lean 编译。搬运有效、通道打通，但代价决定了不走全量编译路线。

**F4 边界（必须随本文件一起读）**：`F4_Tower.lean` 不构造 ZFC + Grothendieck 宇宙公理的模型。`TowerSpec` 的 `satisfiesPrev` / `universeClause` / `memAgrees` / `prevModelClause` 与 `rankIndex` 都是 structure **字段（显式参数）**，不是本文件引入的公理、也不是被证明的定理；`rankIndex` 只是 `Nat` 索引，没有序数或 `V_β` 对象。机器检查的只有有限塔的组合骨架：11 层索引有限、10 步嵌入复合单射、无极限序数规则，以及 Λ₅ 求和范围 / Henkin 实例集 / CNF 初段的有限性。`STATUS.md` #10 不因本文件闭合或提级，#13 仍 U（仅给出条件性形式）。

**禁止**：同 Coq 目录——不引入大基数假设；F4 仅以参数化骨架形式出现，不得把字段写成"已证明"或把骨架说成宇宙塔已构造。
