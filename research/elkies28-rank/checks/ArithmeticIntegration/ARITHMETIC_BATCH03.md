# Batch 03：ExistenceTheorem 与 RayClassGroup

## 范围

这一批只包含两个 class-field compatibility modules：

- `Lib.ClassField.Global.ExistenceTheorem`
- `Lib.ClassField.Global.RayClassGroup`

来源为 `smxe74uq9/m1`（Direction 1）。它们是真实编译的局部 CFT 组件，不是整个
类域论链路、ordinary 生成或 rank 28 的证明。

## 修复内容

### ExistenceTheorem

- 用 `nsmul_add` 与既有 `h_root_pow` 证明所需加法根式关系；
- 用已有商的有限 index，在 `Additive` 载体上给出有限性；
- 通过 `card_hom_QZ` 和同一 index bound，将有限对偶的基数计算与原始商对齐，
  不给对偶或商额外假设有限性；
- 明确 quotient projection 的类型，并分别证明 `π.ker = θ.ker`，使角色分离作用于
  正确的闭子群及非成员条件；
- 公共声明与定理中的假设不增加，以默认 elaboration 限制完成证明，不留下临时
  heartbeat 增加设置。

输出 SHA-256：
`0cb510c1c17228546076045ee841356eacb5a7e6dd3e11c4c4f680f2ee2a7934`

原始 canonical 输入 hash 为：
`9d771f6d4e1e57abbf6ad7fcff501d443d7956477f66b8916e2aacebf67d4cff`

### RayClassGroup

仅加入一个 file-local canonical instance：

```lean
local instance ideleQuotientCommGroup {K : Type*} [Field K] [NumberField K]
    (H : Subgroup (𝔸f K)ˣ) : CommGroup ((𝔸f K)ˣ ⧸ H) :=
  QuotientGroup.Quotient.commGroup H
```

这针对的是有限 adele units 的商，底层乘法正是可交换的；它解决 quotient-lift
和 pointwise hom-module 的实例歧义，没有替换成其它商群或反向的 norm/place map。
公开 binders 和结论保持不变。

输出 SHA-256：
`e72d6043455d4127de2def43092eda5e5972253dfd0296983f6a1b27100a92e5`

原始 canonical 输入 hash 为：
`3c3f5bc5e892e0737fd40752dfaca324fafe9d2e9c3378985d0ea6e1651a1d46`

provider map 保留 canonical 路径和原始输入 SHA；输出收据分别更新到上面这些
candidates。它们不是用文件存在或 accepted 文本替代 proof replay。

## coordinator 独立复核

把整份 member 内容复制为 `.scratch/elkies28-smxe74uq9-m1-review/member`，仅更新
coordinator baseline 与确切的 Lean 4.36 调用，`./replay.sh --clean` 返回 RC0。
删除/重建的只是 coordinator 副本中的 replay 输出，不修改 member 原始目录。

| 检查 | 实际结果 |
|---|---|
| `ExistenceTheorem` fresh raw Lean | 11.39 秒，exit 0，maxrss 7,104,980 KiB |
| `RayClassGroup` fresh raw Lean | 10.33 秒，exit 0，maxrss 7,116,020 KiB |
| cached import/signature audit | RC0；展开实际声明 |
| source/private olean SHA 收据 | 全部通过 |

独立解析了 13 个实际 axiom reports：
- `New.exists_kummer_hom`
- `New.mem_sup_of_kummerChar_artinMap_eq_one`
- `New.exists_kummer_chars`
- `New.QZChar.apply_eq_zero_of_artinMap_eq_one`
- `New.exists_comp_artinMap_of_ker_le`
- `New.exists_comp_artinMap`
- `New.OddPart.exists_detecting_points_hom`
- `New.ideleRayClassGroupEquivIdeal`
- `New.ideleRayClassGroupEquivIdeal_symm_mk_single`
- `New.finite_idealRayClassGroup`
- `New.cftRayClassDualEquiv`
- `New.cftRayClassDualEquiv_apply`
- `New.cftRayClassDualEquiv_symm_apply`

`Classical.choice.{u}` 是同一个 universe 参数化基础公理，不是额外输入；
解析时只规范化 universe 表示，不忽略任何其它 token。十三个报告全部仅包含
`propext`、`Classical.choice`、`Quot.sound`。

## 纳入分支后的实际 Lake 构建

```bash
lake build Lib.ClassField.Global.ExistenceTheorem Lib.ClassField.Global.RayClassGroup
```

返回 `ADOPTED_CLASSFIELD_RC=0`、`Build completed successfully (18405 jobs)`：

- `ExistenceTheorem`：6.3 秒；
- `RayClassGroup`：5.4 秒。

job 数包含依赖与缓存复用，不是新定理数量。

## 未覆盖部分

成员记录的两个直接后续检查仍被各自缺少的依赖挡住：

- `Lib.PadicHodge.Characters`：需要 `Lib/GaloisRep/Main/LocalConditions.olean`
  与 `Lib/General/NumberTheory/PadicLimitsValuation.olean`；
- `K28QuadraticBackward`：需要 `Lib/ClassField/Global/GlobalClassFormation.olean`。

这两个缺口没有被隐去或算成成功。其它后续成员正在负责它们所属的依赖。

主要原始记录：
- `.ultramath/smxe74uq9/m1/REPORT.md`
- `.scratch/elkies28-smxe74uq9-m1-review/replay.console`
- `.scratch/elkies28-smxe74uq9-m1-review/member/logs/replay/`
- `.scratch/elkies28-main-migration/logs/adopted-classfield.log`

保留原日志是为了可追溯的失败诊断与 fresh/cached 区分，并不单独构成证明。
交接时已有的 `K28ScalarAllIntervals.log` 修改仍不纳入此 commit。
