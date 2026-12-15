# P4 独立接口审计（xi-audit）

日期：2026-12-15。范围仅限：

- `proof/RouteE/CharacterField.lean`（21 个公开声明，task-27）；
- `proof/RouteE/IntegralGeneration.lean`（当前 4 个公开声明，task-30 的部分交付）；
- 对照 `research/elkies28-rank/generation/route-e/P4_PLAN.md` §1–§2 及其实际调用的底层接口。

本审计不修改上述 Lean 文件。结论：**所审范围内未发现数学缺口、类型错位或隐藏 hreal/二次特征假设；(i)–(iv) 均通过。最终 P4 总装仍有明确的外部依赖，见末节。**

## 1. 实际 Lean 验证

分别执行：

```text
LEAN_NUM_THREADS=2 lake env lean proof/RouteE/CharacterField.lean
LEAN_NUM_THREADS=2 lake env lean proof/RouteE/IntegralGeneration.lean
```

两者均 exit 0。21 + 4 个公开声明全部打印签名，并通过各自文件末尾的 `assert_axioms_only`；每个声明只使用：

```text
[propext, Classical.choice, Quot.sound]
```

两文件均无 `sorry`、`admit`、`native_decide` 或新增 `axiom`。编译仅有 `haveI/letI` 风格 lint，无数学或构建错误。

## 2. CharacterField：任意次数类特征域

### 2.1 次数、判别式与全实性

- `classCharacterDegree κ := Nat.card κ.range`（`CharacterField.lean:27-29`）正是 P4 的 `d`。
- `classCharacterDegree_ge_two` 只需 `κ ≠ 1`，由非单位值构造 `Nontrivial κ.range`，再得 `2 ≤ Nat.card κ.range`（`:32-46`）。未假设 `κ²=1`。
- `finrank_classQuadraticH_eq`（`:50-74`）将阿廷映射复合的核依次识别为 `classTheta κ` 的核、`κ.ker` 的 comap 和 `κ.ker`，最后用 `Subgroup.index_ker` 得相对次数 `d`。`classQuadraticU κ` 本身是任意类特征伽罗瓦特征的核，`classQuadraticH κ` 是其固定域（`K28QuadraticDegree.lean:56-65`），所以此处没有暗藏的二次限制。
- `finrank_rat_classQuadraticH` 由塔公式和 `finrank_K = 3` 得 `[H:ℚ]=3d`（`CharacterField.lean:82-87`）。
- `natAbs_discr_classQuadraticH_pow` 使用相对 different 与次数公式（`:93-101`）。所调用的 `differentIdeal_classQuadraticH` 本身对任意 `κ` 成立（`QuadraticDiscriminant.lean:56-71`）；旧文件名和注释中的“quadratic”不是额外假设。
- `fieldLogDiscriminant_classQuadraticH` 正确先取判别式绝对值，再使用 `Real.log_pow`，得到 `log|D_H|=d log|D_K|`（`CharacterField.lean:117-126`）。负判别式不会造成符号问题。
- `isTotallyReal_classQuadraticH` 只要求基域全实；底层无限位论证同样对任意 `κ` 成立（`K28QuadraticFactorization.lean:12-21`）。

### 2.2 非主特征乘积

- `classCharNontrivial κ` 是有限阿廷商的全部非单位 `Multiplicative New.QZ` 特征（`CharacterField.lean:151-156`）。
- `classCharacterL κ` 恰为这些特征的拉回 Artin–Hecke L 函数之积（`:158-162`），`differentiable_classCharacterL` 给出真正整函数（`:177-184`）。
- `classCharacter_P_factorization`（`:188-195`）调用对任意正规开子群 `U` 的 `P_eq_P_mul_prod_artinHeckeL`（`QuadraticLandauBridge.lean:46-80`）。后者先在 `Re s>1` 使用 Dedekind–Artin 分解，再作整函数恒等延拓，所以实际结论全局成立；保留的 `_hs : 1 < s.re` 只是较弱的调用形式，兼容 P4。
- `card_classCharNontrivial = d-1`（`CharacterField.lean:199-215`）由伽罗瓦商基数等于相对次数及 `New.card_hom_mulQZ` 得到，正好是 CharacterSeries 所需有限族大小。

### 2.3 射线字典（重点 iii）

实际接口完整提供：

- `classCharRayMod_ne_bot`；
- `classCharRayMod_eq_top`；
- `classCharRay_nonprincipal (hψ : ψ ≠ 1)`；
- `norm_classCharRay_le_one : ∀ I, ‖classCharRay κ ψ I‖ ≤ 1`；
- `artinHeckeL_pullback_eq_entireRayHeckeL`，且为定义等式 `rfl`。

`classCharRayMod_eq_top` 的证明使用所有有限位的惯性群均包含于拉回特征的核；若所选模不是 `⊤`，取包含它的极大素理想即与射线字典的非分歧条件矛盾（`CharacterField.lean:243-285`）。逻辑不依赖 `ψ ≠ 1`，主特征情形也成立。

`classCharRay_apply_of_kappa_eq_one` 的实际签名比 P4 计划更强：**不需要 `hψ : ψ ≠ 1`**，只需

```lean
hκv : κ v.classGroupMk = 1
```

便给出 `classCharRay κ ψ v.asIdeal = 1`（`:324-358`）。证明链为：

1. 局部阿廷映射给出 Frobenius `φ`，均匀化子的阿廷映射对应 `φ⁻¹`；
2. `κ(v)=1` 推出原伽罗瓦特征在 `φ` 上为 1，故 `φ ∈ classQuadraticU κ`；
3. 任意商特征 `ψ` 都在该商核的像上取 1；
4. 非分歧素点的 Artin–Hecke/ray 值公式给出结论。

这里没有需要修正的 Frobenius 逆元错误：代码先用逆元关系得到 `galoisHom κ φ⁻¹ = 1`，再等价转为 `galoisHom κ φ = 1`（`:337-349`）。

`classCharRay_vonMangoldt_eq_of_small`（`:362-372`）要求：

```lean
hsmall : ∀ v : New.FinPlace K, v.asIdeal.absNorm < T → κ v.classGroupMk = 1
hn : n < T
```

随后对任意 `ψ` 给出复等式

```lean
New.vonMangoldtRay K (classCharRay κ ψ) n = (New.vonMangoldtK K n : ℂ)
```

它直接匹配 `K28BDFPrimePower.lean:27-51` 的假设。底层证明从 `n` 的素幂分解得到底层有理素数 `q ≤ n < T`，再应用 `hsmall`；不是只在一次素数上断言系数相等。该复等式取实部后正好使 P4 的组合系数在低项消失，且全过程无需 hreal。

## 3. IntegralGeneration：整数表示的对偶与覆盖

### 3.1 非满射到非主类特征（重点 ii）

`surjective_ordinaryPi_iff_closure`（`IntegralGeneration.lean:37-64`）使用：

- `ordinaryPi = Fintype.linearCombination ℤ ordinaryClass`；
- 线性映射值域为顶当且仅当满射；
- 整数 `Submodule.span` 等于 `AddSubgroup.closure`；
- `Subgroup.toAddSubgroup_closure` 与普通类群的乘法/加法包装相容。

因此这里使用的是**完整普通理想类群**，不是模二商，也没有把 mod-two 满射误当成整数满射。

`exists_classChar_of_not_surjective_ordinaryPi`（`:68-105`）的构造正确：

1. 非满射给出 `B := closure(range ordinaryPrime.classGroupMk) ≠ ⊤`；
2. `C/B` 是非平凡有限交换群；
3. `New.card_hom_mulQZ` 给出非单位特征 `ψ : C/B →* Multiplicative New.QZ`；
4. 令 `κ := ψ.comp (QuotientGroup.mk' B)`；由商映射满射及 `ψ ≠ 1` 得 `κ ≠ 1`；
5. 每个保留素类属于 `B`，故其商像为 1，从而 `κ` 在其上为 1。

`surjective_ordinaryPi_of_forall_classChar`（`:109-116`）是上述构造的逆否使用，逻辑方向正确。

### 3.2 E3 到所有小有限位的 `hsmall`（重点 i）

`hsmall_of_allSmallPrimeCover` 的输出精确为：

```lean
∀ v : New.FinPlace K28Cubic.K,
  v.asIdeal.absNorm < 501264 → κ v.classGroupMk = 1
```

不是仅对 degree-one/prime-norm 素理想（`IntegralGeneration.lean:120-139`）。证明分两层：

1. 对 `primeNormSmallPrimeClasses` 中的 `v`，E3 的 `allSmallPrimeCover v hv hprime` 提供保留列 `j` 及普通类等式（`Coverage/AllSmallPrimes.lean:175-180`）；由 `hκ j` 得 `κ(v.classGroupMk)=1`。
2. 用 `smallPrimeClasses_subset_closure_primeNorm` 将任意小素理想类归入 prime-norm 类的闭包（`IntegralGeneration.lean:135-139`），再由 `κ.ker` 是子群得消失。

第二层确实处理三次域的全部剩余次数（`K28CubicCoverage.lean:113-150`）：

- `Nv=q`：本身属于 prime-norm 集；
- `Nv=q²`：构造 `Nw=q` 且 `[v][w]=1`，所以 `[v]=[w]⁻¹`；由 `q<q²<T` 得 `Nw<T`，逆元仍属于核；
- `Nv=q³`：相应素理想类为主类，直接属于核；
- `Nv=1` 与素理想性矛盾。

严格 `<501264` 在辅助素理想 `w` 上没有放宽为 `≤`。另外 `New.FinPlace K` 是 `HeightOneSpectrum (𝓞 K)` 的 abbrev（`Lib/Adelic/Adeles/Basic.lean:91`），所以 E3 与 `hsmall` 之间没有遗漏的转换假设。

### 3.3 任意类特征域的 completed-xi ERH（重点 iv）

`completedXiERH_classQuadraticH_character_of_oai`（`IntegralGeneration.lean:142-148`）证明：

```lean
CompletedXiERH (K28Backward.classQuadraticH κ)
```

其依赖链完全匹配 P4：

1. `K28Backward.k28_isTotallyReal_classQuadraticH κ` 提供全实实例；
2. `entireERHWitness_of_oai` 从 OAI 的 `dedekindZeta_criticalLine` 提取整函数、Dirichlet 区等式及临界线零点性质（`OAIERH.lean:32-38`）；
3. `CompletedXiERH_of_entireWitness` 将该 witness 转为 `P` 的右半平面非零，再转为实际 `completedXi` 的 `Re s>1/2` 非零接口。

这里的 `CompletedXiERH` 是 Route E 已定义的右半平面非零接口，未额外夸大为另一个未定义的命题。三公理审计通过。

## 4. 接口衔接结论与剩余工作

### 通过项

- P4 所需的 `d=[H:K]`、`[H:ℚ]=3d`、判别式次数与全实性均有精确声明。
- `classCharacterL`、整性、`P_H=P_K∏L_ψ` 与 `card=d-1` 可直接供 CharacterSeries/CharacterAnalytic 使用。
- 射线族具有非主性、全理想范数界、Artin/Hecke 定义等式及低项复系数等式；无 hreal 缺口。
- 对偶构造产生的是任意非主类特征 `κ`，不要求二次特征。
- `hsmall_of_allSmallPrimeCover` 覆盖所有 `FinPlace` 的小素理想，包括 degree 2/3。
- OAI completed-xi ERH 对任意 `classQuadraticH κ` 成立。

### 非阻塞的接口备注

1. `classCharRay_apply_of_kappa_eq_one` 无 `hψ` 参数，是计划接口的加强版；调用方无需额外制造该参数。
2. `classCharacter_P_factorization` 虽保留 `1 < s.re` 参数，证明实际上给全局恒等式；这不构成缺口。
3. ERH 特化实际名字为 `completedXiERH_classQuadraticH_character_of_oai`，不是计划草案中的 `completedXiERH_classQuadraticH_of_oai`；后者已用于 `QuadraticObstruction` 版本。总装应使用实际名字。
4. 下游应直接复用 `classCharacterL`、`card_classCharNontrivial` 与射线字典等式，避免另写一份可能产生实例对齐负担的乘积定义。

### 尚未闭合的总装（不是本次 21+4 声明的错误）

- 当前 `IntegralGeneration.lean` 尚未导出最终 `surjective_ordinaryPi_routeE`。task-30 明确将这一步排在 CharacterAnalytic 完成后，因此当前四声明只是部分交付。
- task-29 的 `classCharGenerationAnalyticInput` / `no_classCharacterObstruction_501264` 仍需完成，并依赖 task-28 的 hreal-free 乘积级数与 `qR` 尾界。
- 最终总装应组合：`surjective_ordinaryPi_of_forall_classChar` → `hsmall_of_allSmallPrimeCover` → `no_classCharacterObstruction_501264`，ERH 输入分别用 K28、ℚ 及本审计的任意类特征域特化。

**本次审计结论：PASS；无需要求修改 CharacterField 或当前 IntegralGeneration 四声明。最终普通整数生成定理仍以上述 task-28/task-29/task-30 总装为条件。**
