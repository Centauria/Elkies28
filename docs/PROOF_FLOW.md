# Elkies28 项目：证明流程图与边界

**项目目标状态**：`rank_elkies28` 仍未证明；ledger 的 `gate` 仍为
`NOT YET: the goal #1 is open`。

[唯一的当前 Mermaid 源文件](PROOF_FLOW.mmd)；[项目证明路径详记](PROOF_PATH.md)。
`PROOF_FLOW-BEFORE-INTEGRATION.mmd` 和 `PROOF_COVERAGE.md` 是历史快照，
不是另一份当前主图或当前报告。

本图面向整个 Elkies28 项目，区分数学结果、条件归约及迁移工程。
箭头表示需要闭合的路线依赖，不表示已证明的蕴含。
当前 root audit 结果以固定历史收据 `ARITHMETIC_BATCH15-VERIFICATION.json`
为准；该文件名是已被引用的验收记录标识，不是当前工作分支名称。

```mermaid
flowchart TB
  subgraph LEGEND["图例：按数学与工程状态分类，不按 Git 来源分类；箭头表示路线依赖，不表示另一端已经证明"]
    LGREEN["绿：已形式化完成、范围明确的数学事实或数据构造；不区分来自 main 或后续集成"]:::done
    LYELLOW["黄：条件归约或共享接口；其实际数学前提仍未供给"]:::conditional
    LRED["红：原题路线尚未供给的算术输入或最终结论"]:::todo
    LGRAY["灰：迁移工程与验证状态；不能充当数学前提"]:::engineering
  end

  subgraph TARGET["最终目标：下界已有，无条件上界未闭合"]
    LOWER["已形式化的历史独立下界：28 ≤ finrank_Z E(Q)"]:::done
    UPPER["未证：无条件 finrank_Z E(Q) ≤ 28"]:::todo
    GOAL["未证：rank_elkies28，即 finrank_Z E(Q) = 28"]:::todo
    NORM["已证：rank E(Q) ≤ dimNormSel"]:::done
    NORMCOND["条件归约：若 dimNormSel ≤ 28，则 rank = 28；<br/>实际 dimNormSel ≤ 28 仍未供给"]:::conditional
    KSW["条件接口 KSWUpperData：<br/>所需的实际 descent、Selmer/类群与 class₂ ≤ 20 输入未全部供给"]:::conditional
    LOWER --> GOAL
    UPPER --> GOAL
    NORM --> NORMCOND
    NORMCOND --> UPPER
    KSW --> UPPER
  end

  subgraph CLASSPATH["普通类群到 Selmer / descent：主要数学工作"]
    W["三个真实大分歧类张成的 dim W = 2；<br/>不是秩或精确类群结论"]:::done
    PRIMES["已构造：真实保留素族 Fin 92638、ordinaryClass、ordinaryPi<br/>及原始/保留列语义"]:::done
    SCALAR["已证全部 15,515 条 scalar 行：<br/>133640 ≤ i < 149155，ordinaryPi(FullData.A.row i) = 0"]:::done
    NONSCALAR["未证全部 133,640 条 non-scalar 行：<br/>0 ≤ i < 133640；单个 valuation atom 不等于整行"]:::todo
    ROWS["未证：全部 149,155 行属于 ordinaryPi 的核；<br/>scalar 与 non-scalar 两段互补，不可互相替代"]:::todo
    GEN["未证：ordinaryPi 的真实整数满射<br/>及所需保留小素族生成"]:::todo
    F2["已证：实际右 F₂ 核、A·N = 2H、CSR/minor 数据；<br/>不是整数核或 Smith 结论"]:::done
    TWO["未证：twoSpan = ⊤、mod-2 核包含及每个 2e_j 的整数提升"]:::todo
    INT["未证：整数关系与核的精确等式 R = ker ordinaryPi"]:::todo
    ODD["未证：实际 ordinary class number、完整 odd-primary<br/>presentation 与全局 index certificate"]:::todo
    PRESENTATION["未证：普通类群的精确呈现及所需 class/index 数据"]:::todo
    GS["未证：真正 g_S = 13 及最终 Selmer/descent 接线"]:::todo
    SCALAR --> ROWS
    NONSCALAR --> ROWS
    PRIMES --> GEN
    PRIMES --> ROWS
    GEN --> TWO
    F2 --> TWO
    ROWS --> INT
    GEN --> INT
    TWO --> INT
    INT --> PRESENTATION
    ODD --> PRESENTATION
    PRESENTATION --> GS
    W -->|仅作为一项输入| GS
    GS --> UPPER
  end

  subgraph TOOLS["可用工具：均不代替上述红色实际输入"]
    PRINCIPAL["主理想分解接口 raw_row_mem_ker_finitePi_of_factorization；<br/>仍需实际 prime、row、spanSingleton factorization 等前提"]:::conditional
    MIN["一般 Minkowski 生成工具；<br/>不自动覆盖所需 Fin 92638 保留素族"]:::conditional
    FIN["有限指数、classCard ∣ presentedCard、饱和等接口；<br/>hrows、hpi、下界、解析上界等前提仍缺"]:::conditional
    ANALYTIC["Dedekind residue ↔ class number 桥；<br/>所需残数/类数范围仍未供给"]:::conditional
    PRINCIPAL --> NONSCALAR
    MIN --> GEN
    FIN --> PRESENTATION
    ANALYTIC --> ODD
  end

  subgraph ENGINEERING["已完成的 arithmetic 迁移阶段：不是 rank 结论"]
    MERGED["已验证并合入：Characters、PrimeError、determinant、<br/>FractionalIdeal、ClassGroup、Ideal.Basic 兼容修复"]:::engineering
    AUDIT["实际 root K28Arithmetic.Audit：RC0，37513 Lake jobs；<br/>8 个 arithmetic 断言及 34 个嵌套 K28Audit.All 报告通过"]:::engineering
    SCOPE["收据仅为标准三公理下的有界组件与工程审计；<br/>全部行关系和 ordinaryPi 满射仍是有前提/未供给的数学任务"]:::engineering
    MERGED --> AUDIT --> SCOPE
  end

  classDef done fill:#dcfce7,stroke:#15803d,color:#14532d;
  classDef conditional fill:#fef3c7,stroke:#b45309,color:#78350f;
  classDef todo fill:#fee2e2,stroke:#b91c1c,color:#7f1d1d;
  classDef engineering fill:#e5e7eb,stroke:#4b5563,color:#111827;
```

## 结论

项目的本轮**迁移与集成工程已告一段落**：相关源码和验收记录已经进入
主分支，实际 root `K28Arithmetic.Audit` 已完成 RC0。后续算术证明仍从这些
已合入的项目接口继续，不需要另设一套数学对象或证明入口。

不，Elkies28 的数学目标**没有告一段落**。当前仍需：

1. 全部 **133,640** 条 non-scalar 行关系，范围为 `0 ≤ i < 133640`；
2. `ordinaryPi` 的真正整数满射及所需素族生成；
3. 二局部饱和、`twoSpan = ⊤` 与整数 `2e_j` 提升，随后是整数核精确等式；
4. 真实 ordinary class number、完整 odd-primary/index 数据；
5. 真正 `g_S = 13`、Selmer/descent 接线和无条件上界 `≤ 28`。

已形式化的 `Elkies28.K28Final.dimW_eq_two` 和历史下界
`28 ≤ finrank ℤ elkies28.Point` 均保留；它们不单独推出精确秩。
`rank_ge_92618` 仍是矩阵秩下界，不是曲线的 `finrank = 28`。

## 行范围的精确边界

已证的 `Elkies28.K28ScalarFactorization.ordinaryPi_A_allScalarRows`
（源码在 `proof/K28ScalarAllIntervals.lean`）为：

```lean
theorem ordinaryPi_A_allScalarRows (i : Fin 149155) (hi : 133640 ≤ i.val) :
    ordinaryPi (FullData.A.row i) = 0
```

因此 scalar 段是 `[133640, 149155)`，恰有 **15,515** 行；
non-scalar 段是 `[0, 133640)`，恰有 **133,640** 行。
两者并集才可能是全部 **149,155** 行。现有全部 scalar 结论不能被当作全集。

## 工程的完成是什么、不是什么

`jmxfh42c4` 记录的 root 审计已在合并候选上返回 **RC0**
（以及外层 `OUTER_AUDIT_RC=0`），包含 **37,513** 个 Lake jobs、
**8** 个 arithmetic `assert_axioms_only` 和 **34** 个嵌套
`K28Audit.All` 报告。已有的 **221** 条独立 private replay 公理报告及该
root 检查范围为 `propext`、`Classical.choice`、`Quot.sound`。
这一 root 运行包含缓存依赖，不能把全部 jobs 说成全新逐文件编译。

详见 `research/elkies28-rank/checks/ArithmeticIntegration/ARITHMETIC_BATCH15-VERIFICATION.json` 和
`research/elkies28-rank/checks/ArithmeticIntegration/ARITHMETIC_BATCH15.md`。这次仅做图上声明的源码对照与文档写入，
没有再跑 4.5 小时的 Lean 审计。

特别是，审计通过的 `ordinary_class_card_dvd_presented_card` 仍具有全部
149,155 行和 `ordinaryPi` integral surjectivity 的前提。一个条件定理
证明了 `A → B → C`，不自动给出原目标中的 `A`、`B` 或无条件 `C`；灰色
root audit 提供的是统一编译与声明审计，而不是这些数学前提。

## 下一步从 main 复用的接口

non-scalar 主理想关系可从以下真实入口开始，而不是重新拆分迁移 foundation：

- `proof/K28OrdinaryPresentation.lean`
- `proof/K28RawPrincipalRelations.lean`
- `proof/K28UniversalPrincipalRelations.lean`
- `proof/K28ValuationAtoms.lean`
- `proof/K28Arithmetic.lean` 与 `proof/K28Arithmetic/Audit.lean`

其中，共享接口
`Elkies28.K28RawPrincipalRelations.raw_row_mem_ker_finitePi_of_factorization`
将实际素理想、整数值行及 `spanSingleton` 的精确主理想分解传到
`row ∈ LinearMap.ker (finitePi prime)`。它仍需符合实际 `FullData.A.row`
坐标、raw/scaled 方向及素族识别的输入，不能把 CSR/HNF 文件本身当作证明。

一个小范围生产试点应先证若干完整目标
`ordinaryPi (FullData.A.row i) = 0`，再测共享结构、RSS 和 artifact 增量；
外部 C++/Rust 输出只能作为待 Lean 核心重放的 witness。
