# 投稿与发布流程（googology 社区）

面向"我不太懂大树/大数投稿流程"的读者。全程按 **先存档 → 再首发 → 后审查 → 最后才可能被收录** 的顺序，别反过来。

**格式与来源规则详见 [COMMUNITY_FORMAT.md](COMMUNITY_FORMAT.md)**（条目结构、三列表达表、比较记号、参考资料 AMS 变体、检索日期）。

---

## 0. 先搞懂六个词

| 词 | 含义 |
|---|---|
| **googologism** | 与大数相关的数学对象（数、函数、记号都算） |
| **source（有效来源）** | Wiki 条目底部必须给的出处；没有 source 的页面会被标 **COD**（Candidate of Deletion，候选删除）。**博客作 source 通常需过投票**，见阶段 C |
| **用户博客（user blog）** | Googology Wiki 站内每个用户的博客区，社区发新定义的惯例首发场 |
| **ill-defined** | 原始描述没有真正定义出一个数（如 BIG FOOT 所用理论不一致、Little Bigeddon 的 `T` 恒假） |
| **salad number** | 贬称：把现成大数/函数杂乱堆砌，判定高度主观 |
| **largest valid googologism** | 社区当前承认的"最大有效大数"头衔，会随讨论转移，不等于数学定理 |

**关键认知（2026 复核后修正）**：

- Wiki 硬规矩是**条目必须有 VALID SOURCE**。
- **个人网站 / GitHub 仓库**可以作为自己定义的 **first source**，前提是页面确实描述了该数；但它不是同行评审来源，可能含错。引用时应写 *"the creator intends/expects that…"* 一类措辞，而不是把作者自述当定理。
- **博客文章通常不是有效来源**：Guideline 明确 "Usually, no. We allow a blog post to be a valid source of a number only when it passes the voting system."；但 Policy 也说明，**仅把博客用作条目内某条信息的引用不需要投票**，只有当它"显著到值得开主命名空间条目"时才必须先过投票。
- LNGN 是"允许博客作为命名首源"的例外条目，且该条目明确提醒博客、个人网站、wiki 通常不是同行评审来源。
- 所以：**仓库是存档与可检查性（可作 first source），博客是首发与讨论场**，两者互补，别把博客首发当成"自动拿到 source"。

## 1. 阶段 A：自检（投之前）

对照 [STATUS.md](../STATUS.md) 与 [DEFINITION.md](../DEFINITION.md) 第 6 节逐项打勾：

- [ ] 每条断言都有等级，**没有**把 C/U 级写成定理
- [ ] Gödel 编码与符号计数写成完全显式、无歧义的规则（社区判定"良定义"的核心标准：表达式集合、映射、后继/极限判定都可由规则唯一确定）
- [ ] 元理论约定、大基数依赖单独标注
- [ ] 能一句话说清"为什么不是 salad"：每层是 LNGN 组件的受限片段，不是拿现成大数迭代
- [ ] README 与博客草稿都声明"草稿 / 非新纪录宣称"
- [ ] 按 [COMMUNITY_FORMAT.md](COMMUNITY_FORMAT.md) 核对 `Definition` 节写法、参考资料格式与 `retrieved at Z` 检索日期
- [ ] **人工逐句复核**每个数值、符号计数与大小比较：Policy 允许 AI 生成内容，但要求 *"carefully reviewed, edited, and verified by the contributor"*，且 *"All contributions must be based on the contributor's understanding"*；未经审阅或低质量输出不可提交，页面可能因此被挂 `{{AI}}` 模板列为候选删除

**预期会被问的三个问题**（提前写好答案放进 issue）：
1. 凭什么说良定义？→ 有限公式集 + 唯一性条件 + 有限步递推；元理论约定已固定。
2. 凭什么不小于 LNGN？→ `Λ₅` 是同套形式化的有限截断；明确说"结构性理由 + 社区共识，不是定理"。
3. 是不是 salad / naive extension？→ 引用防 salad 原则与 *LNGN salad* 的反向对照。

## 2. 阶段 B：GitHub 存档

**先说结论：开一个独立的新仓库，只用一个默认分支 `main`，不需要 master 备份，也不需要任何额外分支。** 注意"新仓库"≠"新分支"——你之前那个仓库是**密码学**项目，和大数定义主题完全不同，塞进去会有一堆坏处：

- 首发要给社区一个能核对定义的链接，指向"密码学仓库里的某个子目录"观感差、容易被误读；
- 投稿要求把仓库 Description 写成 "A well-defined googologism between Rayo's number and LNGN (draft)"，这会覆盖掉密码学仓库的描述；
- `git tag v0.1-draft` 会打在密码学项目的提交历史上，版本号语义混在一起；
- `[definition]` / `[status]` 类 issue 混进密码学 issue 列表，`LICENSE`、`.gitignore` 也可能与原项目冲突。

独立仓库把以上问题一次解决，成本只是多一个空仓库。

### 主方案：独立新仓库（推荐）

1. 在 **Leiwanting** 账号下新建**空仓库**，本仓库实际名为 `LaevatainButBigNumber`；**不要**勾选初始化 README / license / .gitignore，避免首次推送冲突。
2. 把本骨架的文件作为**仓库根目录**内容推送，默认分支 `main`，**不建 master、不建任何备份分支**。
3. 打 tag `v0.1-draft`（tag 打在 commit 上，与分支数量无关）。
4. 开一个 `[publishing]` issue 收集质疑，把阶段 A 的三问三答贴进去。
5. 仓库设置：Description 写 "A well-defined googologism between Rayo's number and LNGN (draft)"，**不要**写 "largest number"。
6. 可选但加分：GitHub Actions 跑 `formalization/` 下的 Coq/Lean 编译检查；**当前只有占位，先别加编译 CI**。

```bash
git init
git add .
git commit -m "docs: v0.1-draft definition, status grading, publishing workflow"
git branch -M main
git remote add origin https://github.com/Leiwanting/LaevatainButBigNumber.git
git push -u origin main
git tag v0.1-draft
git push origin v0.1-draft
```

上面的 `git init` / `git branch -M main` / `git remote add origin` **只在这个新空仓库里用**；绝不要在已有的密码学仓库里执行。

### 备选：仍然复用已有仓库（不推荐）

若坚持不改仓库结构，用子目录方式最小化影响，**不要** `git init`、**不要**新建分支、**不要** force push：

```bash
git clone https://github.com/Leiwanting/<密码学仓库名>.git
cd <密码学仓库名>
git checkout main
mkdir -p laevatain-number && cp -r /解压路径/laevatain/. laevatain-number/
git add laevatain-number/
git commit -m "docs: add laevatain-number v0.1-draft skeleton"
git push origin main
```

此时 README 内相对链接在子目录内仍可用，但仓库首页不显示这份 README，博客链接要带上子目录路径；且不要改仓库 Description、不要打 tag（避免污染密码学项目的版本线），改由博客直接给文件链接。

### 附：为什么 master 备份分支删不掉（与投稿无关，可独立处理）

常见原因按概率排列：

1. **master 是当前默认分支** → GitHub 禁止删除默认分支。到 `Settings → Branches → Default branch` 先切到 `main`，保存后再删。
2. **master 被 branch protection rule 保护** → 同页 `Branch protection rules` 里删掉或关闭对应规则。
3. **有 open PR 以 master 为 base** → 改 PR 的 base 到 main 或关掉 PR，再删。
4. **只在本地删过** → `git branch -d master` 只删本地；`git fetch` 会把 `origin/master` 又拉回来，所以看着"删不掉"。要删远端：

```bash
git push origin --delete master     # 或网页端 /branches 页点垃圾桶
git branch -d master               # 本地；若提示未合并，先执行下行确认
git log main..master               # 输出为空才说明 main 已含 master 全部提交
git fetch --prune                  # 清理残留的 origin/master 引用
```

若 `git log main..master` 非空，说明备份分支上有 main 没有的提交，先合并/cherry-pick 再删，别直接 `-D` 强删。删除分支不影响 `main` 的历史，也不影响本投稿。

**作用**：版本可追溯、质疑有落点、机器可检查性有证据，且该地址可作为定义的 first source（非同行评审）。

## 3. 阶段 C：用户博客首发（讨论场，不自动等于 source）

0. 注册 Fandom 账号并**等 autoconfirmed**（首页 `Contributing` 段明确要求），再走 `Special:CreateBlogPage`；发布前读 Fandom 条款与 Policy。
1. 把 [blog/draft.md](../blog/draft.md) 整理成 Googology Wiki 用户博客文章发布；按阶段 A 人工复核后再发，避免 `{{AI}}` 模板。
2. 标题建议：`Laevatain's Number and the Laevatain hierarchy`（不要用"surpassing LNGN"类措辞）。
3. 正文给出：一句话定义、夹逼链、状态分级、与 Rayo's Number / Fish number 7 / LNGN 的关系、限定与参考来源；展开式可选放在 `Expanded form` 段。
4. **互引**：博客里给**独立新仓库的地址**（若采用备选的子目录方案，链接带上子目录路径，如 `.../tree/main/laevatain-number`）；仓库 README 顶部的 "Blog (first publication)" 行补上实际博客链接。
5. 遵守 Wiki 规则：不灌水、不破坏页面、不搞编辑战、不在站内攻击他人（2025-09 政策更新后明确禁止把场外争端带上 wiki）；博客分类用 `Category:Blog posts about numbers` 一类，不要放进主命名空间分类。

### 3.1 来源规则（最容易踩的坑）

| 想做的事 | 规则 |
|---|---|
| 把博客当作一个数的 **valid source** | **通常不行**，必须先过 `Googology Wiki:Voting`；投票一般 10 天，投票者需注册 ≥100 天、活跃 ≥10 天、编辑 ≥100 次 |
| 仅把博客用作条目内**某条信息的引用** | 不需要投票 |
| 用**个人网站 / 本仓库**作定义的 first source | 可以，但页面必须实际描述该数；非同行评审，需标检索日期，建议做网页存档 |
| 引用时写大小比较 | 用 *"the creator intends/expects that…"*，不要写成已验证事实 |
| 日后修错、更新定义 | **不要删除条目里的原描述**；追加新描述 + 新来源 + 新检索日期，保留修订历史；异议走 talk page |

引用写法示例：`DEFINITION.md (retrieved at 2026-12-13)`；同一页面在不同日期新增的内容，必须各配自己的检索日期，不能用旧日期链接去支撑后加的描述。

## 4. 阶段 D：社区讨论与审查

**历史案例对照**（用来校准预期）：

| 案例 | 结果 | 教训 |
|---|---|---|
| LNGN | 博客首源，2019-12 起被承认为当前最大有效 googologism | 形式化足够细 + 长期未被证 ill-defined |
| Fish number 7 | 确有扩展但"是否显著大于 Rayo's Number"有争议，从未正式获头衔 | 扩展被认为不够硬时，社区不会给头衔 |
| BIG FOOT | 先被当纪录，后发现 first-order oodle theory 不一致 → ill-defined | 理论一致性是生死线 |
| Little Bigeddon / Sasquatch | 定义含明显错误（`T` 恒假、Gödel 编码无意义），无人能修 | 未定义概念会直接判死 |
| DaVinci（2024-01） | 声称大于 LNGN，2024-07 被 P進大好きbot 争议 | 声称接近/超过 LNGN 会招来最严审查 |
| SUPERNUMBER | 靠逐符号展开计数（1,322,122 符号）与编号定理做比较 | 想要"硬"比较，就要给可核对的符号级证据 |

**被质疑时的动作**：
- 先回应"定义是否完整明确"，再回应大小比较；顺序反了会被当成回避。
- 不改口径偷偷升级断言等级；如确需改，更新 `STATUS.md` 并在博客注明修订，保留旧 tag。
- 若被指出定义错误，直接开 `[definition]` issue 记录、修 `DEFINITION.md`、打新 tag，别在评论区打口水仗。
- **别在主命名空间反复改定义**：Policy 的 `Repeated submission of problematic content` 禁止反复提交未充分验证的定义/断言给其他编辑造成验证负担（含反复修订已有条目、基于实质相似定义建新页）。数学错误本身不违规，可以记录 ill-defined 的数，只要准确描述局限。
- **COD 与编辑战**：无来源页面会被标候选删除，反复创建可封三个月；不要跟挂模板的人争论，COD 后做不解决问题的编辑会被记 "unconstructive edit"。分歧去 talk 页讨论，同页 24 小时内超过 3 次回退按 3RR 封 24 小时。
- 低质量原创主空间条目会在 talk 节发 poll，**三天后**多数投票决定去留；"逐字照抄"不算质量工作。

## 5. 阶段 E：形式化推进（长期）

按 [formalization/README.md](../formalization/README.md) 的 F0→F3 推进。每完成一段：更新 `STATUS.md`（可提级才提）、在博客补一条更新、仓库打新 tag。**不要跳级宣称**——`Λ₄/Λ₅` 依赖宇宙公理，`Λ₅ < LNGN` 仍是 U 级。

## 6. 阶段 F：收录评估

由社区决定是否进入 Wiki 条目/列表（如 *List of googolisms/Uncomputable* 一类）。**不由作者自己决定**；不收录也不影响定义成立。作者能做的是保持来源有效、定义可核对、等级表诚实。若真要开主命名空间条目，按阶段 C 的来源规则先处理投票与参考资料格式（见 [COMMUNITY_FORMAT.md](COMMUNITY_FORMAT.md)）。

---

## 一句话流程

**自检 → GitHub 打 tag 存档（可作 first source）→ 用户博客首发与互引（讨论场，作条目来源需投票）→ 接受审查并按 issue 修订 → 逐步形式化 → 等社区评估收录。**

## 参考规则与资料

- Googology Wiki: *Googology Wiki:Policy*（`#Blog_posts`、`#Personal website`、`#Voting`、`#Clarification of creator`）、*Googology Wiki:Guideline*、`条目编写指南`、`How to make a googolism`
- Googology Wiki: *Wiki Rules* / *Googology Wiki Rules (But A Little Simpler)*（VALID SOURCE、COD、禁止灌水/破坏/编辑战）
- Googology Wiki: *Large Number Garden Number*（"exceptional article which is allowed to refer to a blog post as the first source"及非同行评审提醒）
- Googology Wiki: *List of numbers* / *List of googolisms* / *List of functions*（三列表、比较记号）、*Largest valid googologism*、*Salad number*、*序数记号编写指南*
- Googology Wiki: *SUPERNUMBER*、*Gogolition number*（正反面教材）
- GitHub: choukh/Googology（Coq巨大数論）、Agda 无公理化大数形式化仓库（社区已有的形式化生态）
