# m6 / d6：十二坏素数纤维的受控汇总

## 实际完成

`BadPrimeFibreSum.lean` 给出以下 kernel 检查过的结果，对象均为 literal normalized factor 的 `FactorIntegers` / `FactorPrimesAbove`，或显式标明的普通 `𝓞 K28Cubic.K`：

1. `badPrimesEquivList`：实际 `e28Normal.badPrimes (𝓞 ℚ)` 与已审计 `BadPrimePlaces.badPrimeList.toFinset` 的子类型等价；底集穷竭不是另外假设。
2. `sum_fibreCard_eq_list_sum` 和 `sum_fibreCard_eq_twelve_terms`：实际 under-fibre 总和严格展开为十二项，按 `2,3,5,7,11,13,17,19,48463,20650099,P1,P2` 各出现一次。
3. `badPlace_three_eq_v3bad`、`fibreCard_badPlace_three`：显式列表中的 3 与已证 `PrimeThreeLiteral.v3bad` 一致，消费实际 under-fibre 基数 3。
4. `fibreCard_badPlace_eq_K28_span`：列表项的 literal under-fibre 等于普通 K28 整数环上相应整数主理想的 `primesOver` 基数；运输沿 `PrimeThreeLiteral` 已证的 base-integral compatibility 与 `factorPrimesOverEquiv_K28`。
5. `sum_fibreCard_eq_26_of_K28_remaining_eleven` 和 `ncard_primesAbove_eq_26_of_K28_remaining_eleven`：由十一项普通 K28 分裂基数证书得出实际 literal under-fibre 和为 26，以及实际 `FactorPrimesAbove ...` 的 `Nat.card = 26`。算术是 `2+3+3+9*2=26`，其中 3 的证书是定理而非前提。

没有使用 GP/PARI 数值计数、GRH/BSD、新 axiom、`sorry`、`admit`、`native_decide` 或 opaque proof bypass。

## 严格保留的剩余输入

上述最终两个定理仍显式要求普通 K28 整数环的以下证书：

- p=2：2；p=5：3；p=7、11、13、17、19、48463、20650099、P1、P2：各 2。
- 每项的准确形式都是 `Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K)) = n`；源代码中十一项逐一列出。

因此本组件**没有无条件证明 `T.ncard=26`**，也没有证明 `Module.finrank ℤ elkies28.Point = 28 / OMA.solution`。主 rank 目标还另需既有严格消费者中的实际 localized class rank 条件。这里没有把 generic S-unit group、presentation mirror 或 ordinary integral-class rank 冒充 literal localized 对象。

## 最终重建与审计

工作目录：`.ultramath/smx471lbj/m6/`。

```bash
export LEAN_PATH="$PWD/../../../.scratch/descent-export:$LEAN_PATH"
/usr/bin/time -f 'elapsed=%E maxrss=%MKB' \
  lean -o BadPrimeFibreSum.olean -i BadPrimeFibreSum.ilean BadPrimeFibreSum.lean
```

结果记录：

- `BadPrimeFibreSum.final.status.txt`：`exit=0`。
- `BadPrimeFibreSum.final.log`：无 Lean error、无 `sorryAx`；全部 `#print axioms` 仅含 `propext / Classical.choice / Quot.sound`。
- 用时 3.92 秒，报告 maxrss 6,901,268 KB。两个提示仅是 proposition 证明中的 `letI` 风格 linter warning。
- 最终 source SHA-256：`865ba91eec0948eb5859c24fe83cdf32ae4d0321167c355a6bd937da51a9cfed`。
- 最终 `.olean` SHA-256：`5856958a8a0032d69983dfa7bb3895cd3dd081956863288741ba643629cf170a`。
- 其余产物和导入依赖哈希见 `BadPrimeFibreSum.SHA256SUMS`、`BadPrimeFibreSum.dependencies.SHA256SUMS`。
- 开发中失败/中间日志已隔离在 `aborted/`，不是最终验证证据。
