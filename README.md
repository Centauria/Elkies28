# Elkies28

本仓库现在只保留 **K28 三个大分歧素理想在真实类群模二商中的独立性**这一目标的证明闭包，以及逐命题审计模块。旧的探索、重放缓存和辅助脚本不进入本分支。

## 最终结论

在 `proof/K28FinalDimTwo.lean` 中：

```lean
theorem Elkies28.K28Final.dimW_eq_two :
  Module.finrank (ZMod 2)
    ↥Elkies28.LargeRamifiedFactorCover.largeRamifiedW = 2
```

这里 `W` 是三个真实大分歧素理想对应类在真实局部化类群模二商中的 `F₂`-张成。两个真实的 Kummer/类特征加性泛函由 `chi110_actualFunctional` 和 `chi101_actualFunctional` 给出，实际求值为：

```lean
chi110_actual_eval : ∀ i, chi110_actualFunctional (largeRamifiedClass i) = ![1, 0, 1] i
chi101_actual_eval : ∀ i, chi101_actualFunctional (largeRamifiedClass i) = ![1, 1, 0] i
```

`proof/K28Audit/Independence.lean` 从这两个泛函的求值矩阵重新证明 `2 ≤ finrank W`，再与已有的 `finrank_largeRamifiedW_le_two` 合并，得到严格等式。没有引入 `dim W = 2`、精确呈现、类群生成假设或额外公理作为前提。

## 构建与独立核验

需要 Lean 4.36 和 Lake；mathlib 版本由 `lake-manifest.json` 固定。

```bash
lake exe cache get
lake build K28Audit.All
```

也可以分别构建：

```bash
lake build K28Audit.Core
lake build K28Audit.CharacterInputs
lake build K28Audit.Frobenius
lake build K28Audit.Independence
lake build K28Audit.DimTwo
lake build K28FinalDimTwo
```

`K28Audit.All` 使用 `assert_axioms_only` 检查所有公开结论，允许的公理只有：

```text
propext, Classical.choice, Quot.sound
```

构建日志中的 `#print sig` 和 `#print axioms` 提供展开签名及公理报告；原始 `.olean`、`.lake` 和编译日志均为本地产物，不提交到 Git。

## 目录

- `proof/`：最终目标的项目内编译闭包，474 个 Lean 模块。
- `proof/K28Audit/`：7 个独立审计模块及总审计模块。
- `lakefile.toml`：唯一的 Lake 构建配置，库 `K28Proof` 的 `srcDir` 为 `proof`。
- `lake-manifest.json`、`lean-toolchain`：依赖和工具链锁定文件。
- `docs/`：构建、闭包、依赖及公理说明。

## 本分支的算术迁移（进行中）

在保留上述主目标与 `K28Audit.All` 默认目标的同时，本分支把已验收的 ordinary
K28、scalar CSR、BDF 和有限矩阵组件接入同一 Lake 工程，而没有重新发明大分歧素
理想维数的工作。公共入口是 `proof/K28Arithmetic.lean`，补充审计是
`proof/K28Arithmetic/Audit.lean`。

已经完成源码结构调整、来源去重、六处 `opaque → theorem` 透明化、一处数据见证
的透明化提取及 9,149 条 hash 收据。其中前两类命题和 `FullIdeleCohomology` 的
局部兼容修复已实际编译通过，第一类数据见证及其下游也已通过；详见
[第一批兼容性验收](docs/ARITHMETIC_BATCH01.md)；第二批
`TestCategory` 也已独立重放并在目标位置构建通过，见
[第二批兼容性验收](docs/ARITHMETIC_BATCH02.md)；第三批 CFT 的
`ExistenceTheorem` 和 `RayClassGroup` 也已分别独立重放并在目标位置构建通过，见
[第三批兼容性验收](docs/ARITHMETIC_BATCH03.md)；第四批
`WeakApproximation` 的连续性证明也已独立验证，见
[第四批兼容性验收](docs/ARITHMETIC_BATCH04.md)；第五批为
[MinorBasis / ProjectiveSpace](docs/ARITHMETIC_BATCH05.md)，以及第六批
[Fitting / Hall](docs/ARITHMETIC_BATCH06.md) 和第七批
[离散级数兼容修复](docs/ARITHMETIC_BATCH07.md)。

原 main 的 `K28Audit.All` 已实际完成 RC0（19,211 个构建任务），末尾公理审计只含标准
三公理；这不是 arithmetic 端点或 rank 28 的证明。第一次候选构建还暴露了 Lake 漏
登记 import provider 的问题，现已把当前 `proof/` 中全部 9,632 个模块纳入
`globs`，默认目标保持不变。

全部迁移后端点的构建、透明化模块及其下游验证**仍在进行中**，也不表示已经
合入 main。最终 `finrank ℤ elkies28.Point = 28` 仍未证明。尤其是右 $\mathbb F_2$
核等式不提供 integral Smith 分解，也不提供 ordinary generation 或完整类群精确
呈现；原有手写 Smith 解释已经被具体反模型推翻，没有纳入迁移。

源清单、API 差异、七处透明化、实际数学边界及剩余编译步骤见
[ARITHMETIC_MIGRATION.md](docs/ARITHMETIC_MIGRATION.md)。输出源文件可用
`sha256sum -c docs/ARITHMETIC_PROVIDERS.sha256` 校验。

本 VM 使用当前的 Lake 任务池线程变量，而不使用当前版本不支持的 Lake `-j1` 参数：

```bash
LEAN_NUM_THREADS=1 lake build K28Audit.All
LEAN_NUM_THREADS=1 lake build K28ValuationAtoms K28Row16ValuationAtom K28OddPrimaryFiniteIndex
```

后台构建及中间 `.lake` 文件不提交；正在运行的重放不会因这项结构调整被停止。
旧 `research/` 记录、未提交的既有日志及其他人的工作目录保留不动，未来的 merge
仍需通过实际编译与公理审计后再进行范围明确的集成。
