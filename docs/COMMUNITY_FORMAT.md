# 社区格式调研笔记 — 大数条目、表达表与来源规则

**版本**：0.1-draft ｜ 用途：对齐投稿材料与 Googology Wiki 的写法惯例。**本文件是调研笔记，不是 Wiki 官方规范**，具体以站点现行 Policy / Guideline 为准。

---

## 1. 六种常见材料形态

### (1) 单个数的条目：以 *Rayo's number* 为样板

结构大致是：

```
开头一段   通俗定义 + 命名由来 + 日期 + 脚注引用
Definition 节   形式定义（最重要）
Explanation 节  术语解释、按作者体系说明形式逻辑记号
Axiom 节        专门讨论"二阶集合论未指定"这类元理论隐患
Sources 节      参考资料列表
```

`Definition` 节的标准写法：令 `[φ]`、`[ψ]` 为 Gödel 编码公式，`s`、`t` 为变量赋值，先给出

`∀R { (R 满足 ∈ / = / ¬ / ∧ / ∃ 的归纳条件) ⇒ R([φ], s) }`

再定义 "m is Rayo-nameable in n symbols"：存在 `φ(x₁)`，符号数少于 `n`，`x₁` 是唯一自由变量，且存在赋值 `s(x₁) := m` 使 `Sat` 成立、任意满足 `φ` 的赋值都必须令 `x₁ = m`。最后 `Rayo(n)` 取"大于所有 n 符号可命名数的最小数"。

**对我们的意义**：`DEFINITION.md` 第 1、2 节已经是这个形状（`Sat` 的 `∀R` 固定、`(f,n)`-可命名、`RR(f)(n)` 取最小严格上界），且我们把 `∀R` 的语义显式固定这一点正好落在它 `Axiom` 节讨论的争议上。投稿时**不要把 Definition 节写成散文**，要保持"编码公式 → 满足谓词 → 可命名 → 取上界"这条链。

### (2) 数字列表 / 表达表：三列表格是硬惯例

*List of numbers* / *List of googolisms* 的表头固定为：

```
| Name | Value | Approximation (Fast-growing hierarchy) |
```

- 全表**升序**排列，按 `Class 0`、`Class 1`、…、`Tetration level`、`Up-arrow notation level`、`f_ω` 系列、`Uncomputable numbers` 等**量级分节**；每节末尾 `More...` 链到更详细的子页。
- `Approximation` 列写 `f₂(7)`、`f_ω²(10)`、`N/A`；精确的写 `(exact)`。
- **粗体** = 有同行评审来源（peer-reviewed sources）；**斜体** = ill-defined，其位置只反映"假如良定义"时的预期值。
- 页首明确声明列表**包含** ill-defined 的数（BIG FOOT、Little Bigeddon、Sasquatch、Oblivion、Utter Oblivion）与良定义性未知的数（Taranovsky 序数记号、Bashicu matrix system version 2.3 等）。

**对我们的意义**：`STATUS.md` 的"主表 + 等级定义 + 升级条件 + 禁止事项"是**社区没有的自加纪律**，不是要替换它的表达表。若要向列表类页面贡献一行，格式必须是 `Name | Value | Approximation` 三列，且**不能自己加"等级"列**。我们的 `L` 落在 `Uncomputable numbers` 一类，`Approximation` 列应写 `N/A`（它不由 FGH 索引），别硬凑 `f_α`。

### (3) 函数表：≈ / > / ≥ / (limit) 的记号约定

*List of functions* / *函數列表* 按"预期能证明其全称的理论"分组（`Primitive recursive`、`RCA₀`、`PA`、…），每个函数与 FGH 比较：

| 记号 | 含义 |
|---|---|
| `≈` | 某种非固定意义下增长率"相当" |
| `>` | 显著超过 |
| `≥` | 未知是否超过 |
| `(limit)` | 多参数函数，增长率由对参数对角化得到 |

页首有重要免责：**表的排列顺序不等于增长率顺序**——能证明 B 全称的最弱理论也能证明 A 全称，不意味着 B 最终支配 A；不可计算函数也不必然支配所有可计算函数。

**对我们的意义**：`STATUS.md` 里 `L ≪ F₇` 的 `≪` 属于"非形式化量级表述"（我们已标注）。若日后写进函数/层级比较，优先换成社区的 `≈` / `>` / `≥` 并保留该免责声明，别自造符号。

### (4) 大理论型条目：以 LNGN / 大数花园数为样板

```
名称 + 全称 + 缩写
一行等式：f¹⁰(10↑¹⁰10)，并说明 f(⋅) 定义于某个一阶理论
记号约定：Uᴜ(α) 表示 U(α) 中 U 的解释
公理串：U₁、U₂、U₃ 的形式陈述（涉及 |U(α)| = V_β 与 ∈ 的一致性）
T := ZFL ∪ {U₁,U₂,U₃}
"嵌入"节：把 ZFC 原子式 xᵢ∈xⱼ 解释为 (xᵢ∈xⱼ)∧(xⱼ∈U(0))，从而 T 是 ZFC 的扩展
```

**对我们的意义**：`DEFINITION.md` 第 4、5 节的"逐层打开 LNGN 组件"正是这个结构的片段化复用；`Λ₄` 的有限塔、`Λ₅` 的 `CNF`/`Definable`/`f` 都要能指回 LNGN 条目的对应记号，否则审稿无法核对。

### (5) 参考资料格式

- 正文之下、分类之上加 `== 参考资料 ==` 标题，下一行用 `*` 起列表。
- 采用 **AMS 格式变体**：姓氏全大写、名缩写为首字母（`John Albert Smith` → `Smith, J. A.`）；1–3 位作者全列、末两位用 `&`；4 位以上写 `et al.`；编者加 `(Ed.)` / `(Eds.)`。
- 年份紧跟作者信息并用括号：`Smith, J. A. (2020). 标题...`；缺年份写 `(n.d.)`。
- 标题**仅首单词首字母大写 + 专有名词大写**，不加引号/斜体；非英语标题后加 `[ ]` 附英语译名。
- **`<ref>` 位置**：链接必须用 `<ref></ref>` **紧跟**在该网站确为 first / peer-reviewed source 的那条信息之后；长参考（书 ≥10 页、视频 ≥1 分钟）要注明可找到该描述的具体位置。
- **检索日期**：引用个人网站/博客时写成 `Y (retrieved at Z)`；同一网站不同日期的内容必须各配自己的检索日期，不能用旧日期的链接去支撑后加的描述。建议同时做网页存档（web archive）。
- **死链**：用 `{{dead link}}` 标记不可访问，不要直接删引用或加删除模板；有可访问的替代来源或网页存档时补上。

### (6) 政策与指南页

`Googology Wiki:Policy`、`Googology Wiki:Guideline`、`条目编写指南`、`How to make a googolism` 属于规范层，不是条目。投稿前至少读前三者的 `#Blog_posts`、`#Personal website`、`#Voting`、参考资料格式几节。

---

## 2. 对投稿影响最大的几条规则（2026 复核）

1. **博客文章通常不是有效来源**。Guideline 原话：*"Usually, no. We allow a blog post to be a valid source of a number only when it passes the voting system."* 但 Policy 同时说明：**仅把博客用作条目中某条信息的引用，不需要投票**；只有当博客文章"显著到值得在主命名空间开条目"时，才必须先过投票。投票一般进行 10 天，投票者需注册 ≥100 天、活跃 ≥10 天、编辑 ≥100 次。
2. **个人网站可以作 first source**，前提是页面确实描述了该数；但它通常未经同行评审，可能含大量数学错误。Policy 建议写 *"the creator intends/expects that the number is greater than Rayo's number"*，而**不要**直接写 *"the number is greater than Rayo's number"*。我们的 `STATUS.md` 分级表 + "draft / 非新纪录宣称"的措辞正好符合这个精神，需在博客与 issue 中保持。
3. **不得静默改定义**。若日后更新定义来修错，**不要删除条目里的原描述**；应追加新描述 + 新来源 + 新检索日期，保留修订历史。条目里关于 ill-defined、错误的负面说明，作者也不能凭"我是创造者"自由删除；有异议走 talk page。这与我们"改 `DEFINITION.md` 必须同步 `STATUS.md` 与博客版本号"的纪律同向，可再加一条"保留旧 tag、不打 `latest` 覆盖式更新"。
4. **AI 生成内容的正式规则**（`Googology Wiki:Policy` 的 `Original work (READ THIS!)` 节）：

   > *AI-generated content may be used only if it is carefully reviewed, edited, and verified by the contributor. Submitting unedited or low-quality AI output is not acceptable. All contributions must be based on the contributor's understanding and meet the community's standards for clarity and accuracy.*

   即**允许 AI 参与，但必须由贡献者审阅、编辑、核实，且基于自己的理解**。另有 `{{AI}}` 模板：页面若表现出"只能由 AI 生成且未经审阅"的迹象，会被列为候选删除；不同意可在 `Category talk:Candidates for deletion` 说明，或改进页面后移除该标签。

   ⚠️ 本笔记早先引用的 *"Do not generate an article with AI"* 出自 **TNWiki 的 `How to make a googolism`**，不是 Googology Wiki 主站规则，且主站 Policy 实际更宽松。以本节 Policy 原文为准。

   **落点**：这套骨架是 AI 辅助整理的，发布前必须由你本人逐句核对数值、符号计数与大小比较；未经审阅的整篇输出、以及"用篇幅冒充严谨"的治理文件堆叠，正是 `{{AI}}` 模板针对的形态。

5. **"百科是镜子，不是发布平台"**（同节）：*"It's a mirror, not a publishing platform"*，新人最常见错误是把自己的新发明直接倒进百科；**推荐方式是发博客**，靠评论收反馈。原创作品在主空间条目里允许存在，但须引 good source；低质量到一定程度会在 talk 节发 poll，**三天后多数投票决定去留**（"copying text verbatim rarely counts as quality work"）。
6. **不得反复提交未验证内容**（`Repeated submission of problematic content`）：不得反复向主空间提交未充分验证的定义或断言，给其他编辑造成不合理的验证负担；包括反复修订已有条目定义、或基于实质相似定义反复建新页。**数学错误本身不构成违规**，可以记录 ill-defined 的数，只要准确描述其局限。
7. **来源好坏清单**（`大数学 维基:方针` 中文译本）：好来源 = 博客文章（见 `#Blog_posts`）、学术论文、教科书与可靠印刷品、知名网站文章、自出版书籍/论文/网站；并明确 *"Googology Wiki doesn't have a conflict of interest policy, and it's acceptable to write articles about your own work"*。坏来源 = Wikipedia、论坛及其他 wiki、私人通信、站内其他页面。
8. **COD 与编辑战**：无来源页面标候选删除，反复创建无来源页面可封禁三个月，且不要与挂模板者争论；COD 后做不解决实质问题的编辑会被记 "unconstructive edit"。编辑战照 Wikipedia 3RR 镜像规则（同页 24 小时内超过 3 次回退封 24 小时），分歧去 talk 页讨论，不要仅因个人偏好删改正确描述。
9. **创造者名可自定**（`#Clarification of creator`、`#Personal website`）：不常见的名字若由**非匿名者**命名，须有该名字的 first source；若由**匿名者**命名，还须过投票。不常见数的条目**必须包含创造者信息**，缺创造者信息且只引非同行评审来源会被标候选删除。个人网站要作定义的来源，页面须明确声明*"该数由作者创建"*。名字用 Wiki 用户名或常用网名都可以，不必与 GitHub 账号一致；本仓库用 `LaevatainAwA` 作 creator，`Leiwanting` 只作 GitHub 仓库归属。

**Fandom 与 Miraheze 别混**：主站（Fandom）走上面这套；Miraheze 版 Policy 另规定来源须可靠、其他 wiki 页面不可作参考（但 *"Wiki blog posts"* 例外，因只能由提交者编辑），推荐把自己的作品发成 **user subpage** `User:SomeUser/My creation`（功能类似 Fandom 博客），主空间无来源的自创页面会被加 `{{Move to subpage}}`，且 notability 按"在非 wiki 网站显著出现 / 在 Googology Server 被多次提及"判断。

另注：Wiki 文本许可为 **CC BY-SA 3.0**（Fandom 的 Editing Card 明确所有投稿即以此发布；Miraheze 站也是 3.0，且 4.0 文本不能并入 3.0 正文）。本仓库文档用 4.0 不影响存档，但**一旦把正文贴进 Wiki，该文本即以 CC BY-SA 3.0 贡献**；自制文件须用自由许可（如 `{{selfcc}}`）。

---

## 3. 我们材料的对照清单

| 社区惯例 | 本仓库现状 | 待补 |
|---|---|---|
| Definition 节：编码 → 满足谓词 → 可命名 → 取上界 | `DEFINITION.md` 第 1、2 节已具备，`docs/FORMAL_EXPANSION.md` 补了等式化写法 | 无 |
| 三列表达表 `Name / Value / Approximation` | `STATUS.md` 是**加标纪律**，不冒充表达表 | 若向列表贡献一行，另按三列格式写 |
| `≈ / > / ≥ / (limit)` 与顺序免责 | `≪` 已标为非形式化 | 对外行文优先换成社区记号 |
| 粗体/斜体、N/A、`More...` | 不涉及（我们不做列表页） | 无 |
| `== 参考资料 ==` + AMS 变体 + retrieved at Z | `DEFINITION.md` 末尾有"参考资料"，但为简略列表 | 正式条目化时补全作者、年份、检索日期与存档 |
| blog 首源需投票 / 个人网站作 first source | `docs/PUBLISHING.md` 已修正 | 博客发布后按需在 `Googology Wiki:Voting` 提议 |
| 不静默替换原描述 / 不反复提交未验证定义 | 已有"同步 STATUS 与博客版本号"纪律 | 追加"保留旧 tag 与修订历史"；避免在主空间反复改定义 |
| AI 内容须由贡献者审阅、编辑、核实 | 需人工核对 | 发布前逐句复核数值、符号计数、比较式；避免 `{{AI}}` 模板针对的"未经审阅"形态 |
| `<ref>` 紧跟所引信息、死链用模板 | 正式条目化时补 | 按上文 (5) 节格式 |
| 博客发布需 autoconfirmed | 阶段 B/C 已提 | 注册后等 autoconfirmed 再发 |
| 条目须含 creator 信息；页面须声明"该数由作者创建" | README 与博客草稿均写 `LaevatainAwA` | 若日后开主空间条目，照抄该 creator 名 |

## 参考页面

- Googology Wiki: *Rayo's number*、*Rayo函数*（`Sat` 的 `∀R`、`Rayo-nameable in n symbols`、`Axiom` 节）
- Googology Wiki: *List of numbers*、*List of googolisms*（三列表、粗体/斜体、class 分节）
- Googology Wiki: *List of functions*、*函數列表*（`≈ / > / ≥ / (limit)`、按理论分组、顺序免责）
- Googology Wiki: *Large Number Garden Number* / *大数花园数*（`ZFL`、`U₁/U₂/U₃`、`T`、嵌入节），中文镜像 https://wiki.googology.top/index.php/大数花园数
- Googology Wiki: *Googology Wiki:Policy*（`Original work (READ THIS!)`、`#Blog_posts`、`#Personal website`、`#Voting`、`#Clarification of creator`、来源清单、3RR）、*Googology Wiki:Guideline*、`条目编写指南`、`大数学 维基:方针`、`Googology Wiki Rules (But A Little Simpler)`、`AI`（`{{AI}}` 模板页）、`Editing Card`、`Licenses`、`Googology Wiki:Policies and guidelines`（CC BY-SA 3.0）
- 非主站、仅作参考：TNWiki *How to make a googolism*；Miraheze 版 *Googology Wiki:Policy*
