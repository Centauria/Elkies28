# K28 三个大分歧类：独立性补强结果

## 结论（不包装未完成证明）

本次**没有得到**真实 K28 上 `Module.finrank (ZMod 2) W = 2` 的 Lean 定理，也没有声称得到 `dim W ≥ 2`。

首个未证对象是两个真实加性泛函中的第一个：

```lean
chi110 :
  ClassRankMatrix.modTwoQuot
    (Additive (ClassGroup (smallPlaces.integer FactorField))) →ₗ[ZMod 2] ZMod 2
```

以及它在 `largeRamifiedClass 0`、`largeRamifiedClass 2`、`largeRamifiedClass 1`
上的实际求值 `1,1,0`。`chi101` 及相应 `1,0,1` 求值也尚未构造。
因此不存在可以诚实交付的严格独立性证明；也没有把外部报告中的数值当成 Lean
已完成的求值。

## 已完成的真实对象形式化

`src/K28LargeRamifiedW.lean` 在原有 normalized-factor integers、真实 `smallPlaces`
局部化整数环及其类群模二商上定义：

- `largeRamifiedClass : Fin 3 → ...`，严格使用已有 `vr` 的三个素理想类；
- `largeRamifiedW := Submodule.span (ZMod 2) (Set.range largeRamifiedClass)`；
- `ker_small_to_full_modTwo_eq_largeRamifiedW`，把已有真实核等式重述为这个 `W`。

该文件不引入新公理、不以 `dim W = 2` 或维数上界为前提，也不含类特征求值假设。

## 首个缺口的仓库证据

1. `ClassCharacterDimTwo/ClassCharacterDimTwo.lean` 只有抽象定理
   `independent_pair_of_character_evaluations` 和
   `finrank_span_three_eq_two_of_character_evaluations`；其 `V`、`chi`、`psi` 和全部
   求值都是参数，没有实例化到 K28。
2. `ClassCharacterDimTwo/Claim.md:151-155` 和 `README.md:56-62` 明确说明外部
   principal-ideal/Kummer/Artin 计算尚未导入 Lean。
3. 原始外部支持表已恢复到本地重放目录；`src/K28KummerWitness.lean` 的真实 K28
   Kummer witness 基础设施已直接编译。自动生成的大支持表文件仍有确定性 heartbeat
   超时，未作为成功 Lean 交付；这些数值尚不是 ideal-square、类特征或独立性证明。
4. `BigPrimeKummer.lean` 的 `deriv_mem_w`、`deriv_not_mem_w_sq`、
   `deriv_not_mem_u` 只是局部赋值；`largeRamified_hrel` 只给出 `2r+u=0`。二者都未
   被错误地用作独立性的替代证明。

## 上界现已形式化

`src/K28LargeRamifiedUpperBound.lean` 现已在真实 K28 上证明：

- `largeRamifiedClass_sum_eq_zero`：三个实际大分歧类之和为零；
- `largeRamifiedClass_two_eq_add`：第三个类等于前两个类之和；
- `finrank_largeRamifiedW_le_two : finrank (ZMod 2) ↥largeRamifiedW ≤ 2`。

证明使用真实导数主理想的素理想分解及小素数支持，而非把抽象向量关系或上界作为前提。
`verification/round2-direct/K28LargeRamifiedUpperBound.log` 给出了完整展开签名；三条定理的
公理均恰为 `[propext, Classical.choice, Quot.sound]`。仍然缺少的是 `dim W ≥ 2`。

## 求值顺序

外部 `ClassCharacterDimTwo` 报告的顺序是 `(20650099, P2, P1)`，而真实 `vr` 的顺序
是 `(20650099, P1, P2)`。因此若未来导入外部构造，报告中的 `110/101` 在
`(largeRamifiedClass 0, largeRamifiedClass 1, largeRamifiedClass 2)` 顺序下应写成：

- `chi110`: `101`；
- `chi101`: `110`。

这是顺序换算，不是已完成的 Lean 求值，也不是对报告数值的纠错。

## 编译与公理

独立编译使用 Lean `4.36.0`（commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）和固定 Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。一次全量、非增量独立重放已编译
52/52 个模块，`run.jsonl` 末尾为 `exit_status = 0`。最终命令、完整 `#print sig`
输出及 `#print axioms` 报告保存在 `verification/independence/`；其中三个新增
声明的公理均恰为 `[propext, Classical.choice, Quot.sound]`。可复放入口为
`replay-independence.ps1`。这些记录只认证真实 `W` 与核等式，不认证维数结论。
