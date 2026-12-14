# Supported Kummer roots: units, half-ideal corrections, and localized classes

## 0. 范围、来源标记与结论摘要

审查对象：`D:\Spaces\Lean\Elkies28-line1`，分支 `local/k28-localized-mod2`，HEAD `8c63a53b`。

本文件是在指定任务下的**只读源码审查**。没有修改 production proof、lakefile 或邻仓 `D:\Spaces\Lean\Elkies28`；没有 commit、registry、GP、Smith、大型类群计算或 Lean 编译。本目录是唯一写入位置。源码中 `assert_axioms_only` / `#print axioms` 的出现只记录现有声明的意图；本次没有重新运行它们，因而不把源码审查写成一次新的构建认证。

下文用三种主语区分状态：

* **源码已证明**：能在 HEAD 的指定文件与行号核对的声明。
* **本审查推导**：由这些声明和通常的理想/群论运算直接得到的结论；不是已加入 Lean 的新定理。
* **未证输入**：现有库没有提供，且本次没有补出的算术或形式化内容。

**总判定：不能由 ordinary-to-small descent 消去 half-ideal correction。** 它只把普通类角色降到局部化类群；所支持的 Kummer 根在 Selmer--单位--类正合列中仍有一个真正的 `Cl_S[2]` 修正。修正类主性（或等价的单位乘平方分解）是额外条件，不是 descent 的结论。现有 `largeRamifiedW` 可以接收一个**已经证明在 small→full 下为零**的修正类的 mod-2 像，但现有库没有给出这个零结论，而且 `W` 不是 ordinary→small 的核。

**可形成的有限缺口**：若短理想族穷尽所需的普通二挠修正类，则任意这样的根可以分解成“整数环单位 × 22 个 `shortUnit` 的二元乘积 × 域平方”。再配合实际秩二单位群，这把进一步的 supported/retained 检查化为至多 22+3 个二元坐标的有限问题；现有短族数据给出 20 维下界，不给穷尽性，所以这不是今天已给出的生成定理，更不能据此宣布 evaluation kernel 为零、`δ=0` 或最终 rank=28。

## 1. 对象与运输必须分开

记

```text
K  = K28Cubic.K
C  = ClassGroup (𝓞 K)                                     -- ordinary
F  = normalized FactorField
Cs = ClassGroup (smallPlaces.integer F)                    -- small S-class group
Csk = ClassGroup (smallKPlaces.integer K)                   -- 直接在 K 上局部化
Cf = ClassGroup (fullPlaces.integer F)
es : C  → Cs                                                -- 含 factorClassGroupEquiv 的运输
ef : Cs → Cf                                                -- small→full
q  = ClassRankMatrix.modTwoQuot                            -- C additive / 2C additive
```

本审查所说的 `ordinaryToSmall` 是源码的 `ordinaryToSmall`，即先以 `factorClassGroupEquiv_K28.symm` 运输普通类，再作 `ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)`。它不是把 `smallKPlaces` 当成 `smallPlaces` 在同一环上直接局部化。二者的桥为：

* `proof/K28SmallPlaceOdd.lean:24-26`：`smallKPlaces = factorHeightOneSpectrumEquiv_K28 '' smallPlaces`。
* `proof/K28LargeRamifiedFactorCover.lean:188-200`：`fullPlaces` 是 literal bad-prime 的 normalized-factor 覆盖，`smallPlaces = fullPlaces \ newPlaces`；`newPlaces` 是三个大有理素数上的纤维，而不是普通类群中的三个抽象向量。
* `proof/K28SmallS0Bridge.lean:128-130`：`smallBadPlaces = smallPlaces`，且 `:255-257` 为 `allBadPlaces = fullPlaces`。所以这里的 S0 small 集合已有明确源码桥。

以下把 `ClassGroup` 在加法记法中写成类 `[J]`，则 `[J]²=1` 是 `2[J]=0`。但 `C[2]` 与 `C/2C` 是不同的对象。有限群中二秩比较不能把某个所谓自然映射 `C[2] → C/2C` 当单射使用；`ClassLocalization` 实际使用的是商上的诱导映射。

## 2. 普通 Kummer 角色与真实 localized descent

### 2.1 源码已证明

1. `proof/K28OrdinaryKummerRecovery.lean:44-75` 证明 `galoisQZOfClassCharacter_injective`；`:79-98` 构造 `ordinaryKummerClassCharacter`，`:100-118` 将其 Galois 角色识别为 `New.quadQZChar a`。`:122-132` 的 `descendExtended_quadClassCharacter` 是普通 Kummer 角色与已有 `descendExtended` 的**定义兼容性**。`:136-177` 给出由 Galois 角色等式恢复普通角色，以及 `ZMod 2` 角色的逐点唯一性。
2. `proof/K28KummerArtinBridge.lean:261-275` 从 Artin reciprocity 与 inertia triviality 构造真正的普通理想类角色。`:350-369` 对 `S` 外用偶赋值、`S` 内用局部平方得到 `quadLocalizedClassCharacter`；在 `S` 内消失来自局部的 Hilbert-symbol 判据。`:381-388` 保证相应分数理想角色在主理想上平凡。
3. `proof/K28ActualKummerCharacter.lean:40-83` 的 `ordinaryCharacter → factorCharacter → localizedCharacter` 明确先过 `factorClassGroupEquiv_K28`，再过 `extendedHom`，保存了环与素点的区别。
4. `proof/K28LocalizedKummerFunctional.lean:50-66` 把 obstruction 的 ordinary pullback 与 Kummer ordinary 角色等同；`:70-101` 逐点证明 `kummerFunctional (q (ordinaryToSmall z))` 等于普通 Kummer 角色值；`:105-133` 用 `ordinaryToSmall_surjective` 恢复整个 localized functional。`:137-217` 精确把 retained 坐标换成普通类角色值与局部平方；`:221-246` 给出 kernel membership iff 全部 `ordinaryPrime` 局部平方。
5. `proof/K28LocalizedKummerObstruction.lean:22-58` 对任意非零 `χ ∈ ker characterEvaluation` 构造 `a`，且含正性、奇素点偶赋值、小素点局部平方和所有 retained prime 局部平方。`proof/K28LocalizedKummerFunctional.lean:251-300` 将其 packaged 为 `kummerFunctional ... = χ`，同时保留非零与 kernel membership。
6. `proof/K28LocalizedKummerTriviality.lean:125-176` 的真实定理名是 `characterEvaluation_ker_eq_bot_iff_kummer_local_global`：kernel 平凡 iff 每个满足上述证书的 `a`，再在 retained primes 全局部平方时，就是全局平方。该文件不证明任何一边为零。

**解析**：这些结果足以说明“任意 kernel 角色都有真实 Kummer obstruction”，也说明 descent 忠实于 ordinary Kummer 角色。它们没有说修正理想主，亦没有说根的类部分在 retained local-split 条件下消失。

### 2.2 本审查推导：descent 为什么不能消类

设 `J` 是普通分数理想，满足

```text
(a) = J²,    c = [J] ∈ C[2],
κ : C → Multiplicative (ZMod 2),
κ = κs ∘ es                                 (multiplicative notation)。
```

则 `es(c) ∈ Cs[2]`，并且 `κ(c)=κs(es(c))`。除此之外，`2c=0` 不推出 `c=0`，不推出 `es(c)=0`，也不推出 `κ(c)=0`。二次角色满足 `2κ=0`，正好使 `κ(2c)=1`，而这是空条件，不会使 `κ(c)` 为 1。

一个只用于群论逻辑的检查（不是 K28 反例）：`C=Z/2`、`D=0`、满射 `es:C→D`、`c=1`、`κ=id`，就同时有 `2c=0`、`κ` 经 `es` 下降，但 `c≠0` 且 `κ(c)≠1`。因此若没有额外主性/算术条件，所怀疑的推理在纯群论层面就不成立。

## 3. half-ideal correction：S-正合列与主性的准确内容

### 3.1 源码已证明

`proof/LowerBoundLocal.lean:1757-1822` 定义 `nthRootHom` 与 `nthRootClass`；`:2830-2844` 给出 Selmer membership 和 `selmerGroupFromUnits`；`:2867-2882` 定义 `toSClassGroup` 并给出它在代表上的计算。特别是：

* `:2874-2882` 的 `toSClassGroup_selmerGroupFromUnits` 将代表 `a` 送到 `nthRootClass`，而 `nthRootClass_apply` 将其识别为 `ClassGroup.mk K (nthRootHom a)`；`nthRootHom` 才是实际取出的 n 次根理想。
* `:2813-2818` 将 `sUnitModPowToSelmer` 的 range 识别为 `sUnitToSelmer` 的 range；`:2892-2902` 的 `ker_toSClassGroup` 正是后者，即 S-units 模平方在 Selmer 中的像。
* `:2905-2933` 的 `range_toSClassGroup` 是 `ker (powMonoidHom n)`，即真正的局部化类群 n 挠部分。

**本审查推导：现有 `heven` 可直接注册成 `smallKPlaces` 的 Selmer 成员，不需要新定义或新公理。** 对 `a : Kˣ`，直接取

```lean
(QuotientGroup.mk a : Units.modPow K 2) ∈
  IsDedekindDomain.selmerGroup (R := 𝓞 K) (K := K)
    (S := smallKPlaces) (n := 2)
```

证明桥梁已经在源码内：`LowerBoundLocal.lean:2830-2838` 的 `mem_selmerGroup_iff_unitsNDivisible` 把 Selmer membership 化为 `a ∈ unitsNDivisible (smallKPlaces.integer K) K 2`，并用 `SInteger.valuationOfNeZero_heightOneSpectrumEquiv` 把 S-integer 的外部高度一素点逐一回到 `HeightOneSpectrum (𝓞 K)` 上的 `valuationOfNeZero`；`:514-518` 的 `HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff` 把外部 one-condition 精确化为 `2 ∣ Multiplicative.toAdd (v.valuationOfNeZero a)`。再用 `toAdd_valuationOfNeZero` 的负号和 `Int.dvd_neg`，即与 `heven v hv : Even (v.valuation K a.val).log` 对齐。此步不消费 `hodd`；现有 `smallKPlaces` Kummer API 所需 `hodd` 可一律由 `proof/K28SmallPlaceOdd.lean:28-70` 的 `two_notMem_of_notMem_smallKPlaces` 提供。

所以可对 membership 用 `selmerGroupFromUnits`，再施加 `toSClassGroup` 得到 `Csk[2]` 修正。**这恰好注册根式与修正，不是零生成定理**：核等式给出修正为零时的 S-unit 代表，`range_toSClassGroup` 给出修正总落在 `Csk[2]`，但二者都不使修正自动为零，也不证 retained local-split 的根就是平方。直接注册所得是 `Csk`，而不是把 `smallKPlaces` 与 normalized-factor `smallPlaces` 混同后无证明地换成 `Cs`；若要进入 `Cs`，仍须实际 factor transport。

以下省略依赖，写 `S-units = (S.integer F).unit F`。源码因此给出边界描述：

```text
1 → S-units / (S-units)² → Selmer(F,S,2)
    → Cs[2] → 1            （描述已证正合信息，非本次新增的 Lean 名称）
```

`proof/SelmerUnitClass.lean:94-132` 由该正合信息得 cardinality bound，`:319-331` 得

```text
dim Sel₂(F,S) ≤ Units.rank F + S.ncard + 1 + classTorsionRank2(S.integer F)。
```

这是 upper bound，不是 sharp generation。文件 `:17-18`、`:313-318` 明确留下 sharper local KSW count。特别是 `SelmerUnitClass.lean:160-198` 直接把 `classTorsionRank2 A` 定义为 `Cl(A)[2]` 的 `ZMod 2` 维数，并把 cardinality 与 `powMonoidHom 2` 的核作比较；`:225-252` 实际用 `Nat.card_classPowKer_eq_pow` 把这个类部分放进 Selmer 上界，绝不是只在 mod-2 quotient 中计数。

**禁止的维度捷径**：`Csk[2]` 项是真实的二挠类群，不是 quotient 中的估计。`ClassLocalization` 如果给出秩比较，那是借助有限群商与二挠的**数值**关系；它没有把某个 retained 满射的提升覆盖为 `Csk[2]`，也没有把 ordinary `C[2]` 的独立短族变成 `Csk[2]` 的生成族。因此：

* 数目上若有 `twoRank bound`，除非另行通过二挠维数的等式转换，不能直接套用；
* 类生成上即使（本审查不借用）有 `ordinaryPiModTwo_surjective` 或某 retained upper bound，也不能将保留素点的商坐标界当作 `Csk[2]` 的独立元素界，更不能给任意 `toSClassGroup` 修正开出一组生成元；
* `ker_small_to_full_modTwo_eq_largeRamifiedW` 是 quotient 映射的核，不是 `Csk[2] → Cf[2]` 的正合列，`dim W=2` 不给出所缺类部分的二维上界。

这正是为什么 Selmer 注册虽可行，却不会自动产生零生成：精确列仍留下单位部分与 `Cl_S[2]` 部分，二者不能由 retained coordinate 的形式 upper-rank 论证抹除。

这里 `heven` 只自动给出 `S` 外的 `unitsNDivisible` 条件；S 内局部平方在通常局部域算术中蕴含偶赋值，但所核对的 localized 文件没有封装“`smallKPlaces` 上 `hsq` ⇒ ordinary K28 全有限素点偶赋值 ⇒ 全局 `(a)=J²`”的桥。因而要区分：

* **直接由 Selmer API 可得**：把 `heven` 经 normalized-factor transport 写入 `S.integer F`，然后取 `toSClassGroup` 所得的 `Cs[2]` 修正；
* **需要另补的全局普通理想证书**：`∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, (a)=J²`。这是一个形式化桥，不能用语句包装成已有引理。

### 3.2 源码已证明：主性才等价于单位部分

`proof/K28ClassTwoTorsionBridge.lean:25-32` 区分

```lean
fieldUnitOfAlgebraUnit : Rˣ →* Kˣ
unitTimesFieldSquare x := ∃ u : Rˣ, ∃ y : Kˣ,
  x = fieldUnitOfAlgebraUnit u * y ^ 2
```

`:41-73` 证明：若 `(x)=J²`，那么

```text
J 主  ↔  [J]=1  ↔  unitTimesFieldSquare x。
```

`:76-88` 给出由 square-root ideal 得到真正二挠类。`:124-170` 将这一判据扩展到有限族。

**本审查推导**：该一般定理可直接令 `R = smallPlaces.integer F`，于是局部化 half-ideal 主性等价于“S-整数环单位 × 域平方”。这就是正合列中 `toSClassGroup` 的修正落入 S-unit 部分的实际含义。退回到 `R=𝓞 K` 才是“普通整数环单位 × 域平方”。

`smallPlaces` 上相通元素的 S-unit 条件弱于普通单位条件；descent、有限商上的线性代数或 `κ` 的因子化均不提供普通 `J` 或 localized `J_S` 的主性。换言之：

* 只用 ordinary→small descent，**不能消 correction**；
* 若另证 ordinary `[J]=1`，才消到 `𝓞 Kˣ/(Kˣ)²`；
* 若只证 localized `[J_S]=1`，只消到 S-units，不得写成 `𝓞 Kˣ`。

有一个常见但错误的“有帮助”替换也应避免：`κ([J])=1` 既不是 `[J]=1`，也不蕴含 Kummer 角色平凡。它只是一个类上的一次取值，不能作为全局平方判据。

## 4. `ordinaryToSmall`、类二秩与 `W` 的边界

### 4.1 源码已证明

`proof/ClassLocalization.lean:8-34` 从满射 `e:C→D` 构造 `C/2C→D/2D`，证明 `twoRank D≤twoRank C`；`:38-45` 应用于 `ClassGroup.extendedHom R (S.integer K)`，即 `classTorsionRank2_integer_le`。这里比较的是 mod-2 quotient 的两个秩，不是修正类自动生成，也不是任意 ordinary 二挠类的单射。

`proof/K28ActualTwoTorsionShort.lean:2070-2081` 给出 22 对实际对象与恒等式：

```lean
shortIdeal_sq i :
  spanSingleton (shortUnit i : K) = (shortIdeal i)^2。
```

注意 `shortUnit : Kˣ`（`:2024`），其 coe 是整数的 algebraMap（`:2051-2052`），**但不是 `Rˣ`**。不能因为名字中有 `Unit` 就把它放进 `unitTimesFieldSquare` 的 `u : Rˣ`。它是半主分数理想对应的域元素。

`proof/K28ActualTwoTorsionShort.lean:2117-2136` 以 `short_nonsquares` 证明 `20 ≤ ordinary twoRank` 与 `2^20 ∣ classNumber`。`proof/K28ShortSquareRank.lean:119-151` 的机制见 `proof/K28ShortSquareRank.lean:100-133`：类关系给单位乘平方，取 signed-square/free-unit 坐标后将核注入 `Fin 2 → ZMod 2`，故22元到类二挠的核至多 4 个元素、至多两个二元维数，rank+nullity 随即得 range 至少20维。文件 `:137-145` 明说不需要且不宣称 class-group generation。这不是二秩20的上界，也不是22类穷尽 `C[2]`。

单位方面，`proof/K28RealUnitSquareCover.lean:32-35` 证明 `Units.rank K = 2`，`:43-65` 给出 torsion 恰为 `±1` 及 Dirichlet fundamental-system cover；`:100-140` 对 supplied pair 的 square cover 保持额外饱和假设。`:16-18` 明说 literal `u3/u4` 对象和 square-span 证明缺失。`proof/K28ConcreteUnitSquareCover.lean:257-325` 给出 signed/binary 独立或 cross 条件下的覆盖构造；`:295-307` 再次标为 conditional。普通整数单位模域平方因此有三个二元坐标，而不是把 `Kˣ` 当成单位群。

### 4.2 `W` 是哪一个核

* `proof/K28LargeRamifiedKernel.lean:23-33` 的 `ker_small_to_full_modTwo` 是 `ef` 所诱导的 `Cs/2Cs → Cf/2Cf` 的核，恰好是 `vr 0,vr 1,vr 2` 的 extended classes 的 mod-2 span。
* `proof/K28LargeRamifiedW.lean:22-36` 定义 `largeRamifiedClass` 与 `largeRamifiedW`；`:38-45` 将上述核等式改名为 `..._eq_largeRamifiedW`。
* `proof/K28LargeRamifiedUpperBound.lean:527-558` 从真实理想关系计算 `ef(largeRamifiedClass i)=0`；`:561-584` 证明三向量满足一个关系、`finrank W≤2`。`proof/K28FinalDimTwo.lean:24-72` 用已有证书功能元而非新类生成，得 `Module.finrank (ZMod 2) largeRamifiedW = 2`。

**本审查推导的条件性连接**：令 `b` 为某 supported radicand 的 localized Selmer 成员，`c=toSClassGroup F smallPlaces 2 b ∈ Cs[2]`。若额外有

```text
(ClassGroup.extendedHom (smallPlaces.integer F)
  (fullPlaces.integer F)) (toSClassGroup F smallPlaces 2 b) = 1，            (H_W)
```

则 `q(c)` 落在 `ef` 所诱导映射的核，`ker_small_to_full_modTwo_eq_largeRamifiedW` 给 `q(c)∈largeRamifiedW`。证明路线仅为：

1. `range_toSClassGroup` 给出 `c∈Cs[2]`，故可合法写它的 `q(c)`；
2. `(H_W)` 映到 mod-2 商后恰为核成员；
3. 应用已证的核等式。

这不是 ordinary correction 自动在 `W` 中，也不是 `q(c)∈W` 反推 `ef(c)=1`：后者只得其 mod-2 像为零，仍有偶数类提升问题。现有任意 supported radicand 的 `(H_W)` 没有源码证明。故当前库不能把 half-ideal correction 转成三项 large-ramified 的有限枚举，也不能以“W 维数2”作 ordinary 类群上界。

## 5. 真正剩余的有限算术缺口

### 5.1 一个精确而独立的缺失条件

对普通 K28，考虑所需二挠修正类的**短族饱和条件**：

```text
(Hcover) 对每个 J，若 [J]²=1，则存在 e : Fin 22 → ℤ，使
          ClassGroup.mk K J =
            ClassGroup.mk K (familyIdeal shortIdeal e)。
```

只要处理 supported roots，可把 `(Hcover)` 限制为实际出现的 `(a)=J²` 的 `J`；无需扩成 whole-class-group generation。不幸的是，现有20维下界与这个条件方向不同：独立族证明“已有至少20维”，饱和要求“没有别的二挠修正类”。不能从有限 residue nonsquare、classNumber 整除性或 `ClassLocalization.twoRank_le_of_surjective` 推出它。

**本审查推导：这一条件正好能把类修正降为显式根乘积。** 若 `(a)=J²`，取 `(Hcover)` 的 `e`，令

```text
J' = J * (familyIdeal shortIdeal e)⁻¹
a' = a * (familyElement shortUnit e)⁻¹。
```

`toPrincipalIdeal_familyElement`（`K28ClassTwoTorsionBridge.lean:124-143`）配合 `(a)=J²` 给出 `(a')=J'²`。再由覆盖条件和 `family_class_eq_one_iff`（`:155-162`）得

```text
∃ e u y，a = fieldUnitOfAlgebraUnit u
               * familyElement shortUnit e
               * y²。                                        (*)
```

其中 `u : (𝓞 K)ˣ`、`y : Kˣ`。偶指数可以并入 `y`，故 `e` 实际只需二元指数；再用 Dirichlet cover，单位部分只需符号及两个自由坐标。于是类与单位一起，至多 25 个二元待定坐标。这没有使用 hgen、`ordinaryPiModTwo_surjective`，也没有把某个类群双射凭空构造出来。

这是一个**真实但条件性的有限生成归约**：把 ordinary unramified square-class radicands 先写为 `shortUnit` 的二元积和整数环单位，再按 small-place local-square 条件取出 supported 的线性子空间，最后逐个做 retained local-split/global-square 检查。index/mod-2 只与 Kummer 根模平方相关，不需要枚举整数乘法或整个 ordinary class group。

### 5.2 为什么今天不能交付这项有限检查

现有库没有 `(Hcover)`，也没有为 arbitrary obstruction 提供全局 `(a)=J²` 的现成桥。即使先加入 `(Hcover)`，仍须对实际 supported 子空间计算 retained 局部平方资料并把所得 kernel 与 global-square 判据相连；抽象 `fundSystem` 的秩二覆盖本身不等于已给出可计算的两个单位常数与 residue tables。文件中的短族证书只证明自身的非平方/秩下界，不证明它们覆盖修正。

所以本次不声称：25 维就是 evaluation-kernel 维数、22+3 中必有15个 retained-independent 元素、短理想生成 ordinary `C[2]`、有限 search 已完成，或由 `dim W=2` 已得到 `δ≤2`。

**证明方向（非新 theorem）**：先为所需 radicands 补全 `(a)=J²` 和局部化对应，然后证 `(Hcover)`；将 `(*)` 的二元系数按所有 `smallKPlaces` 局部平方约束作 GF2 线性限制；在此小系数空间上，用已认证的 ordinaryPrime residue/local-square 数据计算 retained rank。只有此时才可复核其 kernel 是否真为零并回接 `characterEvaluation_ker_eq_bot_iff_kummer_local_global`。在这些输入之前，任何 `δ=0`、`finrank V0≤15`、`rank_elkies28=28` 都不由本审查成立。

## 6. 最终回答给主攻关的三个问题

1. **ordinary-to-small localized descent 能否真正消去 outside-small 偶赋值所带来的 half-ideal correction？** 不能。它给出类角色的下降，`Cs[2]` 修正仍受 `SelmerUnitClass` 的正合信息支配；主性才是单位乘平方的等价条件。
2. **ordinary class 的 (2)-torsion 与 mod-2 quotient 是否可混用？** 不可。平方理想等式给的是 `[J]²=1`；已有类局部化定理比较的是 `twoRank` 商，而不是把 `[J]` 单射到 quotient 或使其主。
3. **能否把 correction 放进当前二维 `W`？** 只有先证明 `(H_W)`（small→full 下实际类为零）才能用核等式得 mod-2 像属于 `W`。当前任意 Kummer obstruction 没有这个输入；反过来 `W` 中的商成员也不提升为实际类零。

任务严格终点仍是原始 `rank_elkies28=28`。本审查完成的是一个边界清楚的单位/类修正分析，不是该算术终点的证明。
