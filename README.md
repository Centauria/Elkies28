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
