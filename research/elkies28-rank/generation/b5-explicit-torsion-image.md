# 22 个显式二阶类是否在 `ordinaryPi` 的像中

## 0. 审查结论

本次只读核验 [K28ActualTwoTorsionShort.lean](../../../proof/K28ActualTwoTorsionShort.lean)、[K28SquareIdealPair.lean](../../../proof/K28SquareIdealPair.lean)、[K28ShortSquareRank.lean](../../../proof/K28ShortSquareRank.lean) 及其 ordinary/factorization 接口；没有运行构建或新的大矩阵分解，也没有修改任何 proof。

**逐类结论：对 `i = 0, …, 21`，当前已检源码均为“未建立 retained-image 成员资格”。** 即没有已实例化的证明给出下列任一命题：

```text
[aᵢ] ∈ range ordinaryPi,
q([aᵢ]) ∈ range ordinaryPiModTwo,
```

这里

```text
aᵢ = shortIdeal i,
cᵢ = Additive.ofMul (ClassGroup.mk K (aᵢ)),
q  = reduction of Additive (ClassGroup (𝓞 K)) modulo 2.
```

这不是对任何一个 `i` 宣称 `[aᵢ] ∉ range`。它们是真正的 ordinary 二阶类，并且整体张成至少 20 维；缺少的是**这些类与 retained 素类之间的算术关系**。现有接口能消费这种关系，但源码没有提供它。

有两个必须分别修正的逻辑问题：

1. `finrank(range ordinaryPiModTwo) ≤ 20` 与整个普通类群模平方的 `finrank ≥ 20` **不能推出 `range = ⊤`**。旧尝试中的对应 `omega` 推论无效。
2. 即使假定 22 个类的全部 mod-2 像落在这个 range，仍需其中至少 20 维的**独立族位于 range（或位于 range 与该族的交）**，才能用上下界夹出 range 的维数/满射。整体 lower bound 不自动放到选定范围内。

因此，本审查没有发现可修复当前 ordinary 满射断言的现成 torsion-image 证书。

## 1. 实际构造究竟证明了什么

### 1.1 `shortIdeal` 是普通理想类的二阶根，不是 retained 素理想

[K28ActualTwoTorsionShort.lean:5-22](../../../proof/K28ActualTwoTorsionShort.lean#L5-L22) 自己明确限定了结论：`twoRank >= 20`、类数被 `2^20` 整除，而不含相等或类群生成；数值 `shortZ/U/V/A/B` 与 `FullData.A` 行无关。其源注释还明确说 `sourcePoints` 只是发现来源，不是证明假设。

在 [K28ActualTwoTorsionShort.lean:2024-2081](../../../proof/K28ActualTwoTorsionShort.lean#L2024-L2081) 中有：

```lean
def shortUnit (i : Fin 22) : Kˣ

def shortIdeal (i : Fin 22) : (FractionalIdeal (𝓞 K)⁰ K)ˣ

theorem shortIdeal_sq (i : Fin 22) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (shortUnit i : K) =
      ((shortIdeal i : FractionalIdeal (𝓞 K)⁰ K) ^ 2)
```

所以

```text
ClassGroup.mk K (shortIdeal i) ^ 2 = 1,
```

而 [K28ClassTwoTorsionBridge.lean:206-252](../../../proof/K28ClassTwoTorsionBridge.lean#L206-L252) 的

```lean
binaryClassGenerator J x h i : ClassCount.twoTorsion (Additive (ClassGroup R))
```

其底层普通 ordinary class 正是 `ClassGroup.mk K (J i)`。代入 `J=shortIdeal`、`x=shortUnit`、`h=shortIdeal_sq`，就得到本文记作 `cᵢ` 的类，包括正确地把 fractional ideal 转到 ordinary `ClassGroup` 的语义。

不过，`shortUnit : Kˣ` 只是域中的**非零元**，并不因名字而自动属于整数环单位 `𝓞 Kˣ`。另注意：普通理想类是二阶，不意味着它的全部 Frobenius/二次特征值为零；那会把类群幂关系和未定的生成/类域条件混为一谈。

所用基础代数公式只是 [span_pair_sq:21-38](../../../proof/K28SquareIdealPair.lean#L21-L38)：

```lean
theorem span_pair_sq (z u v a b : R)
    (h1 : u ^ 2 = z * v) (h2 : a * z + b * v = 1) :
    Ideal.span {z, u} ^ 2 = Ideal.span {z}
```

现有的 Bézout 恒等式以及 [fractionalRoot:41-48](../../../proof/K28SquareIdealPair.lean#L41-L48) 提供了这个根。但这些等式**不包含素理想乘积分解**，更不包含 `ordinaryPrime j` 的坐标或 `[aᵢ]=[ordinaryPrime j]`。仅有范数/生成元的“平方”形式也不足以决定平方根类的支配素理想。

### 1.2 全局维数 ≥20 确实已有；22 个类本身并未全部证为线性独立

[K28ShortSquareRank.lean:100-133](../../../proof/K28ShortSquareRank.lean#L100-L133) 对

```lean
binaryClassHom J x h : (ι → ZMod 2) →ₗ[ZMod 2]
  ClassCount.twoTorsion (Additive (ClassGroup R))
```

证明的是

```text
Nat.card (LinearMap.ker (binaryClassHom J x h)) ≤ 4.
```

其方法先对每个二阶类关系选择至多两个自由单位坐标，再将两个同样坐标的关系相消，利用“非零二元乘积既非平方也非负平方”得到矛盾。实际单位覆盖和符号消去见同文件 [第1-22行](../../../proof/K28ShortSquareRank.lean#L1-L22) 与 [第40-52行](../../../proof/K28ShortSquareRank.lean#L40-L52)。

因此 22 个类的二元类映射的核至多二维。由 rank–nullity，**它们的像至少 20 维**，但没有一个由这一定理直接给出的 22 维独立族，也不能未经进一步秩计算就指定某一组固定的 20 个下标必然独立。

[K28ShortSquareRank.lean:137-151](../../../proof/K28ShortSquareRank.lean#L137-L151) 进而证明全局

```text
20 ≤ ClassCount.twoRank OrdinaryClassGroup28,
2^20 ∣ classNumber K.
```

[K28ActualTwoTorsionShort.lean:2115-2132](../../../proof/K28ActualTwoTorsionShort.lean#L2115-L2132) 是这一全局下界的实际 22 词输入实例。**该下游实例没有实例化 `ordinaryPrime`、`selector` 或 `hclass`，所以其“20”是 ordinary 类群整体的，不是 `range ordinaryPi` 的。**

这与 [K28ClassTwoTorsionBridge.lean:363-391](../../../proof/K28ClassTwoTorsionBridge.lean#L363-L391) 的 generic 二十类下界也不矛盾：后者给的是全局下界，不声称任何范围覆盖；而且其中的 `selector` 并不提供具体类与 retained 素类的相等事实。

## 2. 秩比较的确切缺口

### 2.1 最小显式反模型（证明 rank 数值本身不可能夹出满射）

只取有限 `F2`-空间，完全脱离 K28，即可检查该逻辑。令

```text
U = F2^23,
V = span{e₀,…,e₁₉} ≤ U,                         dim V = 20.
```

这里 `V` 占据整个 ambient 空间 `U` 的前 20 个坐标。则

```text
dim V = 20 ≤ 20,
23 = dim U = dim V + codim_V U = 20 + 3.
```

尤其是 `V ≠ U`，尽管把 `V` 换成 `U` 后的 `23+20 = 43` 也成立。认真规范的“全局维数=选定 range 维数+商维数”只验证商维数为 3，并不强迫它为 0。`finrank_range_le_two` 本身也不能被 `omega` 用作 `range=⊤`。

这个反模型与任何“retained 像恰为 20 维”的图式都兼容。因此问题的确是缺失范围比较，不是 `omega` 调参、更多全局 lower bound 或改名 kernel 名称能解决的。

### 2.2 即使 22 个类都在像中，也仍须选定至少 20 个独立方向

设

```text
T = span_F2 {q(c₀),…,q(c₂₁)},                 dim T ≥ 20,
V = range ordinaryPiModTwo,                    dim V ≤ 20（需全局 hrows 输入）.
```

严格公式是

```text
dim(T ∩ V) = dim T + dim V - dim(T + V).
```

要利用显式族获得 `dim V ≥20`，必须控制 `dim(T∩V)`。最简单充分条件是“T 中一个至少 20 维的子空间整个包含于 V”，例如选定二十个 `c`，证明其类映射在 ordinary/二阶类群中**单射**，并证明每个 `q(c)` 属于 V。另一种可能是有别的数据同时控制 `dim(T+V)`。

而从 `dim T ≥20`、`dim V ≤20` 及全局 `dim U ≥20` 三者，**既不能推出 T⊂V，也不能推出 `dim(T∩V)≥20`**。这些新式子不会自动堵住上一节的余维缺口。

## 3. 逐类审查表

`sourcePoints` 的原表见 [K28ActualTwoTorsionShort.lean:45-68](../../../proof/K28ActualTwoTorsionShort.lean#L45-L68)。下表不作来源点与素理想列的标签替换；“未建立”专指 ordinaryPi 的相应 range membership，而且不是非成员判断。

| i | `sourcePoints i`（仅发现元数据） | `[aᵢ] ∈ range ordinaryPi` | `q([aᵢ]) ∈ range ordinaryPiModTwo` |
|---:|---|:---:|:---:|
| 0 | [3,11] | 未建立 | 未建立 |
| 1 | [4,23] | 未建立 | 未建立 |
| 2 | [10,14] | 未建立 | 未建立 |
| 3 | [13,21] | 未建立 | 未建立 |
| 4 | [15,16] | 未建立 | 未建立 |
| 5 | [17,18] | 未建立 | 未建立 |
| 6 | [0,4,6] | 未建立 | 未建立 |
| 7 | [0,8,24] | 未建立 | 未建立 |
| 8 | [1,2,26] | 未建立 | 未建立 |
| 9 | [1,4,22] | 未建立 | 未建立 |
| 10 | [1,10,19] | 未建立 | 未建立 |
| 11 | [1,12,24] | 未建立 | 未建立 |
| 12 | [2,6,27] | 未建立 | 未建立 |
| 13 | [2,15,24] | 未建立 | 未建立 |
| 14 | [2,17,20] | 未建立 | 未建立 |
| 15 | [3,6,25] | 未建立 | 未建立 |
| 16 | [4,7,20] | 未建立 | 未建立 |
| 17 | [5,24,25] | 未建立 | 未建立 |
| 18 | [6,10,15] | 未建立 | 未建立 |
| 19 | [7,8,9] | 未建立 | 未建立 |
| 20 | [7,19,25] | 未建立 | 未建立 |
| 21 | [12,13,20] | 未建立 | 未建立 |

这些是统一判定，不是只漏查了某个指标。就当前连接关系而言，每个 `i` 都有完全相同的证据状态：

```text
✓ shortIdeal_sq i
✓ binaryClassGenerator ... i 是普通二阶类
✓ 该22族整体导出全局 twoRank≥20
✗ 一个 retained 整数向量 xᵢ 使 ordinaryPi xᵢ = cᵢ
✗ 一个 retained F₂-向量 yᵢ 使 ordinaryPiModTwo ordinaryPrime yᵢ = q(cᵢ)
```

### `sourcePoints` 或 character tags 为何不能填表

[K28CheckedCharacterPrimes.lean:19-23](../../../proof/K28CheckedCharacterPrimes.lean#L19-L23) 明确说明原 `rawColumn 92945 … 92980` 是**fresh local-character tags**，不是 raw CSR 的真实列，也不提供 ideal/generation certificate。原始 raw CSR 的零基列号只到 92944。故尤其不能把新 character tag 当作一个 raw/retained 素坐标。

同样，`LowerBoundLocal` 的 `Certificate.points` 实际类型是 `List (ℚ × ℚ)`，见 [LowerBoundLocal.lean:5377-5400](../../../proof/LowerBoundLocal.lean#L5377-L5400)。这些是有理点数据；短的代数恒等式虽然经它们被发现，但发现路径不自动成为 `(shortIdeal i)` 的素分解。没有额外 height-one factorization 或 retained 类相等证明，就不能把 `Fin 22` 换成 `Fin 92638` 上的坐标。

## 4. 已读 factorization/presentation APIs：可移植，但目前没有这组输入

### 4.1 Universal principal-relation API 是**核关系**，不是 root 坐标生成器

[K28UniversalPrincipalRelations.lean:23-96](../../../proof/K28UniversalPrincipalRelations.lean#L23-L96) 中

```lean
principalExponents (x : Kˣ) : HeightOneSpectrum R →₀ ℤ
```

是完整主分式理想的指数向量。它有真实的主理想素类关系：

```lean
prod_classGroupMk_principalExponents (x : Kˣ) :
  (principalExponents x).prod
    (fun v n => v.classGroupMk ^ n) = 1
```

而 [principalExponents_eq_of_factorization:80-89](../../../proof/K28UniversalPrincipalRelations.lean#L80-L89) 接受的是输入

```lean
FractionalIdeal.spanSingleton R⁰ (x : K) =
  e.prod (fun v n => (v.asIdeal : FractionalIdeal R⁰ K) ^ n)
```

亦即调用者必须先给**实际完整分解**。这个定理输出主理想 exponent vector 的相等；它并不从 `u²=zv` 或 `(z,u)²=(z)` 推出 `shortIdeal i` 在该有限 retained family 的像中。

[K28UniversalPrincipalRelations.lean:113-146](../../../proof/K28UniversalPrincipalRelations.lean#L113-L146) 仍只是说明：若完整主指数向量恰等于 `finiteExponents prime row`，则相应 `finitePi prime row = 0`。换到 retained 家族，只得到

```text
ordinaryPi row = 0
```

的核关系。这既不能产生任意非主类在 free-class map 的像内，也不能给出二阶 root 与外生主元指数向量的简单配对。即使把 `shortUnit i` 本身的 retained 主分解填入此 API，得到的也只是 `2cᵢ=0` 这个已知二阶事实；仍不是 `cᵢ` 的 retained-range 表达式。

### 4.2 actual retained 接口同样明确保留分解假设

[K28OrdinarySemanticCompat.lean:348-400](../../../proof/K28OrdinarySemanticCompat.lean#L348-L400) 给出通用 nonzero `x : Kˣ` 的两条入口：

```lean
principalExponents x = finiteExponents ordinaryPrime row
  → ordinaryPi row = 0

spanSingleton ... x =
  (finiteExponents ordinaryPrime row).prod (... v.asIdeal ^ n)
  → ordinaryPi row = 0.
```

这里是真正的 retained 语义，但结论仍是 row 为零关系；前提则直接要求全部估值/全部素因子属于该 retained 家族，并已被核实。

[K28RawAssembly.lean:65-86](../../../proof/K28RawAssembly.lean#L65-L86) 还允许 raw 行经过 `zeroExtend` 变为真实 `ordinaryPi` 关系。它处理 `rawElement a b` 与 zero-extension，**不是** `(shortZ i,shortU i,…)` 已具备的 raw 素支持或素类分解：`shortZ` 是 integral-triple 形式，现有桥没有提供把它连同 `shortIdeal` 索引纳入 `rawPrime` 的证明。

因此“raw row 支持”“prime factor 都在表里”“短根与普通 retained 素类相等”是三种不同事实，前两者本身也不自动提供第三者。不能把 generic 主理想分解入口误报为 22 个 root class 的现成证明。

### 4.3 ordinary mod-2 map 的精确语义和与 `hrows` 的分离

实际映射在 [K28OrdinarySemanticCompat.lean:53-78](../../../proof/K28OrdinarySemanticCompat.lean#L53-L78)：

```lean
ordinaryPiModTwo ordinaryPrime :
  (Fin 92638 → ZMod 2) →ₗ[ZMod 2] (Additive ClassGroup / 2 • Additive ClassGroup)
```

作用是把量子化的 `(ordinaryPrime j).classGroupMk` 作有限组合。对整数向量有 [ordinaryPiModTwo_rawRow:126-136](../../../proof/K28OrdinarySemanticCompat.lean#L126-L136)：

```text
ordinaryPiModTwo ordinaryPrime (rawRowModTwo x)
= q(ordinaryPi x).
```

因而 integral range 中的类可取系数奇偶，落到 mod-2 range；反向则不行。若只有 `q(cᵢ) ∈ range`，它给出

```text
cᵢ = ordinaryPi xᵢ + 2 yᵢ
```

的 ordinary 关系，但仍多了一个类 `2yᵢ`。即使 `cᵢ` 是二阶，这也不是自动升到 integral range 的理由。源码在同文件 [第138-146行](../../../proof/K28OrdinarySemanticCompat.lean#L138-L146) 特别说明 `F2` 核与 integral 核不能反过来混同。

另一方面，[K28OrdinaryRankBridge.lean:142-155](../../../proof/K28OrdinaryRankBridge.lean#L142-L155) 的全局 `hrows` 条件只给出

```text
finrank(range ordinaryPiModTwo) ≤ 20.
```

该条件的秩上界推论与显式 22 类的全局下界分别被 [RankCarrierProbe.lean:14-30](../checks/LocalizedTwoTorsionPort/RankCarrierProbe.lean#L14-L30) 后验核验；这不等于探针已经证明全部 `hrows`，也不等于上下界的两端已经通过类相等接上。`hrows` 本身不会给出 `range ordinaryPiModTwo` 的 torsion membership。

### 4.4 现成 selector 桥的唯一关键算术前提没有实例

[K28ClassTwoTorsionBridge.lean:282-323](../../../proof/K28ClassTwoTorsionBridge.lean#L282-L323) 确实已经提供有效的证书消费者。定义

```lean
ordinarySelectorLift selector e j =
  ∑ t, if selector t = j then e t else 0
```

并有

```lean
ordinaryPi_binaryExponent_eq_coe_binaryClassHom
    (selector : Fin 20 → Fin 92638)
    (J : Fin 20 → (FractionalIdeal ...)ˣ)
    ...
    (hclass : ∀ t, ClassGroup.mk K (J t) =
      (ordinaryPrime (selector t)).classGroupMk)
    ...
```

直接得到

```text
ordinaryPi (ordinarySelectorLift selector (binaryExponent c))
= binaryClassHom J x h c.
```

所以它对特定二十个选定类提供 integral range 证据，而且是比 mod-2 membership 更强的工具。

但 **整个 `hclass` 目前只是显式输入**。实际 22 词文件没有选 `selector : Fin 20 → Fin 92638`，没有从 `Fin 20` 挑实际短类的嵌入，也没有提供任意一个所需的

```text
ClassGroup.mk K (shortIdeal i)
= (ordinaryPrime j).classGroupMk.
```

该 selector 定理后面的 ordinary 核/非零纤维测试（同文件 [第325-361行](../../../proof/K28ClassTwoTorsionBridge.lean#L325-L361)）同样依赖相同 `hclass`。因此不能用调用后的目标语句倒填该输入。

## 5. 若要真正补上，需要的最小非平凡证书

### 5.1 单个类或直接二十类

对每个所需的 `i : Fin 22`，最直接的证书可以写成如下**目标**，不是本文声称已有定理：

```lean
theorem shortClass_mem_range_ordinaryPi (i : Fin 22) :
    Additive.ofMul (ClassGroup.mk K (shortIdeal i)) ∈
      LinearMap.range Elkies28.K28OrdinaryPresentation.ordinaryPi :=
  ⟨rowᵢ, proofᵢ⟩
```

其中 `rowᵢ : Fin 92638 → ℤ` 及 `proofᵢ` 必须由新算术事实给出。更弱的 mod-2 版本要求选 `yᵢ : Fin 92638 → ZMod 2` 使得

```lean
ordinaryPiModTwo ordinaryPrime yᵢ =
  ClassRankMatrix.modTwoQuot _ (Additive.ofMul (ClassGroup.mk K (shortIdeal i))).
```

若二十个 `i` 恰好有上述 selector 素类相等，只要填 `selector`、挑选的 `J : Fin 20 → ...` 及 `hclass`，`ordinaryPi_binaryExponent_eq_coe_binaryClassHom`就直接消费；一般情形反而允许一个类写成多个 retained 素类的整数组合，不要求 root 本身是素理想。

**不要把“`shortIdeal` 是理想的平方根”改成“它必是 retained 素理想”。** 前者不提供后者，多素因子根或主因子修正都是可能性。

### 5.2 从真正分解得到的必要信息

若选择 prime-factorization 路线，须证明 `aᵢ` 与某个 retained 素理想幂次乘积至多差一个主理想（指数允许为负），例如给出显式 `x : Kˣ` 与 Finsupp `e`，及

```text
(aᵢ : FractionalIdeal ...) =
  (spanSingleton ... x) * e.prod (ordinaryPrime ...^n)
```

并且有 `e = finiteExponents ordinaryPrime rowᵢ`。然后 `ClassGroup.mk` 把主理想变为 1，恰好给出 ordinaryPi range 证书；再 q 化得到 mod-2 版本。

一个单一的

```text
spanSingleton (shortUnit i) = (shortIdeal i)^2
```

不能充当以上等式，因为左侧是主理想，右侧没有根类的展开。必须另外求根的指数向量或根与 retained 类的相差主因子。

若只希望 mod-2 membership，则偶指数可以忽略，但前提仍必须包含：根的每个**奇指数**素类都能经 retained 类/平方类写出。没有外部素类关系时，“其余都在倍平方内”本身也是主张而不是结论。

### 5.3 修复 rank/surjectivity 还需在像内的独立证明

最后，对实际要推出的 20 维 range 下界，仍须选定至少 20 个类、证明它们在 ordinary 二阶空间内的相应像独立，并证明这些像落在 retained range。22 族整体的 `card ker ≤4` 只显示它的像有至少 20 维；若 membership 全成立，仍须计算维数至多为二的核及所选子集的秩，不能假装 22 维独立。

如果能提供某个二十子集的 `Function.Injective (binaryClassHom J x h)`，它恰好可与已写好的 `Fin 20` ordinaryPi 接口组合；否则须另作截断或核商论证。**在新的 hclass 与像内独立证书之前，当前满射结论应保持 VOID，而不能仅将失败的算术证明重试为更长的脚本。**

## 6. 最终判定与本次影响

* 22 个 `shortIdeal` 的平方、真实 ordinary 二阶语义和 `twoRank≥20` 都已有精确底层证明；本次未发现这部分被误移植。
* **没有任何一个 0…21 的类在当前文件中获得了 `ordinaryPi`/`ordinaryPiModTwo` range 的代表；经模块内现成接口，也不能仅凭 `shortIdeal_sq`、`sourcePoints`、character residue checks 或全局 hrows 直接补上。**
* 可移植证据通道是存在的：general factorization API 或 selector 桥。缺少的是二十二个根类到 retained 素类的算术分解/主理想修正，及（若用于满射修复）至少二十个落在像中的独立类。
* 本审查不构成“短类不在 retained 像内”的数论否定，也不产生新的生成上界或满足任何 surjectivity 前提。**截至当前源码，尝试由显式二阶下界修复 ordinary 满射的步骤仍未得到数学证明。**
