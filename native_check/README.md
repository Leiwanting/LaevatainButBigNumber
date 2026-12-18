# native_check/ — 独立 C++ 数值交叉验证（第三条路线，非证明）

**这不是第三条形式化路线，也不是证明检查器。** 它是一个裸 C++17 程序，把 `DEFINITION.md` §1–4 的有限组合对象在小预算下**重新算一遍并打印真实数字**，用来给 Lean（27 个 `.lean`）与 Coq（13 个 `.v`）的组合结论做独立数值对账。GCC/G++ 11.4.0 实测编译通过；CI 里另用 clang++ 复编一次（LLVM 侧）。

```
make                 # g++ -std=c++17 -O2 -Wall -Wextra -pedantic
make test            # 编译并运行 ./checker
make CXX=clang++ clean all

# 可选 CMake 路径（CMake 4.4.5 + GNU Make 4.4.1，均来自用户整合包）
cmake -S . -B build -DCMAKE_MAKE_PROGRAM=<make-4.4.1/make> -DCMAKE_CXX_COMPILER=g++
cmake --build build
ctest --test-dir build --output-on-failure
```

`./checker` 输出 12 项检查、一张 `Rk` 数值表，末尾 `ALL CHECKS PASSED`，失败返回非 0。

## 实测数值（本机 g++ 11.4.0）

| 检查 | 数值 |
|---|---|
| `const0_uniqueNames_zero` | `namList ⊆ {0}`，`RR = 1`（n=0..8；const0 从 n=5、id 从 n=6 起为 `{0}`） |
| `id_uniqueNames_zero` | 同上，`RR = 1` |
| `eqZeroPhi` | `size = 6`，任意 oracle 下唯一命名 0 |
| `natModel_oracle_1_0` / `const0_gain` | `gOraclePhi` size=6，在 `RRf const0` 下命名 1，旧 max=0 |
| `const0_step_strict` | `1 < 2 @ n+6`，n=0..8 逐个成立 |
| `chain_first_strict` | `1 < 2 @ n+6`，n=0..8 逐个成立 |
| `Rk` 10 步表 | `Rk0(n)=n`；`Rk1(n)=1`；**`Rk2(n)=2` 当 n≥5**，`Rk3…Rk10` 同为 2（不动点）。共枚举 40374 个精确 AST |
| `budget_shift_necessary` | `RR(toyA,0)=4`、`RR(toyB,0)=1`、`RR(toyB,1)=8` → `4<8` 但 `¬4<1` |
| `g1_not_automatic` | Coq 常数赋值下，裸换 oracle 图破坏唯一命名 |
| `assignOf` 口径差异 | 同一 `Foracle 1 0`，Lean 语义满足、Coq 语义不满足 |

这些数字与 Lean 侧 `F4_ConcreteStep` / `F4_AdequateInstance` / `F4_ChainFirst`、Coq 侧 `F3_Monotonicity` / `F3_Interpretation` / `F3_Adequate` 的定理结论一致（`RR=1 → 2`、`9K` 偏移不可消、`g1_not_automatic` 机制），但**不替代**那些定理。

## 一个真发现：`assignOf` 两条路线约定不同

- **Lean** `F2_Sat.assignOf M m := fun i => if i = 0 then natEmb m else natEmb 0`（`x₀ ← m`，其余 0）
- **Coq** `F2_Sat.assignOf M m := fun _ => natEmb M m`（**常数赋值**，所有变量都是 m）

于是同一个 `Foracle i j` 的 oracle 子句在 Lean 下是 `f(sᵢ)=sⱼ`，在 Coq 下退化为 `f(m)=m`。`checker.cpp` 的 `satStr` 与 `satStrCoq` 分别实现两者，检查项 [12] 把这个差异做成可核对的数值事实；Coq 侧 `F4_ConcreteStep.v` 的 `natModel_oracle_fixedpoint` 进一步把它证成定理（`O_f ⇔ f m = m`，即常数赋值下 oracle 公式命名 f 的不动点），`noEx_namingExpansion` 说明 `Fex` 经 `upd` 会打破常数性，故该刻画只对 `NoEx` 片段成立。

**为什么没有强行统一**：`RR` 上界、`namList`/`listMax` 单调性、`Interpretation`、`AdequateStep`、`chain_strict` 全是**对任意 `sat` 谓词参数化**的组合定理，不依赖赋值约定的具体形态；`F2_RR.rr_exceeds_bounded`、`F3_Adequate.rayo_lt_L_of_adequate` 等在各自约定下成立。改约定会推翻 Coq 侧 `satStr_fOnly3` / `g1_not_automatic` 等已证定理，收益为零，故如实记录差异而非隐藏。

## 诚实边界

- `UniqueNames` 的全称量词只在 `CHECK_BOUND = 24` 内做有界检查；`MAX_BUDGET = 24` 是 AST 枚举上限。两者刻意相等，因为 oracle 子句会在赋值范围内查询 `RR`。
- `sat` 只实现 **NoEx 片段**（对应 `F4_Resident` 的无量词片段）；遇 `Fex` 抛 `UnsupportedEx` 并跳过计数（`skipped Fex`）。
- 用**按权重枚举合法编码 AST** 代替枚举全部词：非法编码串 `satStr = False`，永远不进 `namList`，两种枚举对 `RR` 等价（Lean 侧 `encode_inj` / `encode_in_formulasExact` / `namList_of_encode` 支撑）。
- 预算 `N+54`（9 步链右端）超出枚举可行范围，**未做数值检查**；`Rk` 表已扩到 n=0..8，能看到 k=2 的**第一个真实增长台阶**（1→2）与 k≥3 的不动点，后者正是 Lean `F4_ConcreteStep.degenerate_RRf_fixed` 机制的数值对应；但预算仍远小于 `N=10^100`。
- 本目录**不**构造 `AdequateStep`、不闭合 G1′/G2、不居留 `TGSpec`、不引 GU/大基数假设。`STATUS.md` 15 条等级**一条未动**：#6/#7/#8 仍 A，#10 仍 P，#13 仍 U。

## 对应文件

- 数值镜像：`F1_Syntax`（code/sym_size/size/syms_upto/words）、`F1_EnumExact`、`F2_Nam`（UniqueNames/namList/listMax/RR）、`F2_Oracle`（encode/decodeForm/satStr）、`F3_Hierarchy`（RRf/Rk）、`F3_Monotonicity`（g1_not_automatic 机制）、`F3_Interpretation`（toyA/toyB）、`F3_Adequate`（budget_shift_necessary）、`F4_ConcreteStep`（natModel_oracle_1_0）、`F4_AdequateInstance`（const0_uniqueNames_zero / const0_adequate）、`F4_ChainFirst`（id_uniqueNames_zero / chain_first_strict）。
- CI：`.github/workflows/ci.yml` 的 `native` job，g++/clang++ **强制**双编（缺 clang 则 apt 装）+ 运行 + 负例控制（破坏 `fOnly3` 后必须报失败）。

**本机双编实测**：从腾讯 Ubuntu 镜像 `apt-get download` 取 `clang-14` + `libllvm14` + `libclang-cpp14` + `libclang-common-14-dev` + `libclang1-14` 等 `.deb`，`dpkg-deb -x` 解到独立前缀后得 `Ubuntu clang 14.0.0-1ubuntu1.1`；`clang++ -std=c++17 -O2 -Wall -Wextra -pedantic` 与 g++ 11.4.0 各自编译 `checker.cpp`，两版运行输出 `diff` **逐字节一致**（12 项全绿）。所以"双编"不只是 CI 里的配置，是本机实跑过的。

**关于用户整合包 `整合.zip`（67,378,279 字节）**：内含 `cmake-4.4.5-linux-x86_64.tar.gz`（64,865,573 B）、`make-4.4.1.tar.gz`（2,348,200 B）与三个 JS 大数库 zip（`bn.js-5.2.1`、`break_eternity.js-2.1.3`、`break_infinity.js-2.2.0`）。**已实际解包并跑通**：CMake 4.4.5 验版本、`make-4.4.1` 源码 `./configure && make make` 编出 `GNU Make 4.4.1`、两者配合 `cmake -S . -B build` → `cmake --build` → `ctest` 全绿（测试名 `numerical_cross_check`，2.27s），产出与 g++ 直接编 `diff` 逐字节一致。为此新增 `CMakeLists.txt`（`cmake_minimum_required(3.10...4.4)`、C++17、`-O2 -Wall -Wextra -pedantic`、`add_test` + `PASS_REGULAR_EXPRESSION`）。三个 JS 大数库已开包查看（条目 30/28/29，均为 npm 源码树），但**本仓库不引 JS 依赖**：数值路线用 C++ 自绘 `u64`/AST，引它们只会把 `N=10^100` 级大数比较的口径搞混，故仅登记不接入。

**关于 LLVM 23.1.8**：官方源码归档 `llvmorg-23.1.8` 已由 codeload 自取并验完整（277,561,125 字节）；但用户那份 `LLVM23.1.8(含Clang).tar.xz` 是**预编译工具链**，属 GitHub Releases 资产，本环境 403 取不到，且从源码现编 Clang 需 CMake/Ninja 与数十分钟、超出本机必要范围。因此本地交叉验证用 clang 14（编译器不同即达到交叉目的），CI 的 `apt install clang` 保底；版本号差异**不影响任何数值结论**。`make` 用 GNU Make；沙盒自带 4.3，用户配的 Make 4.4.1 已实编可用（`make CXX=...` 平替）；`CMakeLists.txt` 是**额外**的第二构建路径，由 CI 的 `native` job 在可用时调用，缺省仍走 Makefile。
