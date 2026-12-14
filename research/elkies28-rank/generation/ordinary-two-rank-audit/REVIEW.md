# Ordinary 二秩与 retained mod-square generation：只读审查

## 结论

**没有发现能从现有精确组件无条件推出 `ordinary C[2]` 二秩上界或 retained mod-square generation 的新算术证明。**

实际 22 元短族给出的是下界 `20 ≤ twoRank C`。实际整行关系给出的是 retained 像的最多 20 维，而不是整个 `C/2C` 的最多 20 维。二者之间仍缺 retained 类生成整个模平方商（或直接的整体类群算术上界）。不能用 lower-20 与 range-≤20 夹逼，也不能把 `C[2] → C/2C` 的自然映射当作嵌入。

有一个值得接入的**另一终点**：已有 `K28LocalizedFiveEndpoint.rank_elkies28_of_rows_and_zero_evaluationKernel` 可直接消费 `ker characterEvaluation = ⊥`。因此新局部化 Kummer 判据可给出“完整实际行关系 + supported local-square/global-square”推出原曲线 `rank_elkies28 = 28` 的短拼接；本文给出精确签名。该路径给出 small-localized 类群界和原曲线秩等式，**不给出 ordinary 二秩上界，也不证明 retained ordinary generation**。它仍未证明两个真实算术前提，不能算作无条件进展。

## 1. 已证内容与尚未证内容

### 1.1 短族是下界，不是上界或生成

- `proof/K28ActualTwoTorsionShort.lean:2071-2132` 定义实际的 `shortIdeal : Fin 22 → ...`、`shortUnit`，证明 `shortIdeal_sq`、`short_nonsquares`，最后得到
  `20 ≤ ClassCount.twoRank OrdinaryClassGroup28`。
- `proof/K28ShortSquareRank.lean:102-133` 的机制是 `card (ker binaryClassHom) ≤ 4`，从而 `card ι ≤ twoRank C + 2`；`proof/K28ActualTwoTorsionShort.lean:2129-2130` 还要求实际类群有限以推出 `2^20 | Nat.card C`。
- `proof/K28ShortCharacterRank.lean:87-108` 的非零二元积字符分离，以及 `proof/K28UnitCharacterCover.lean:69-109` 的核覆盖/至多四覆盖，都只控制短族映射的核。没有反向覆盖整个类群，也没有短类与 retained prime 类的等式。

每个 `binaryClassHom` 的生成元确为二阶类，因此其像位于 `C[2]`。`ClassCountIndexReduction` 中已有 `card_twoTorsion_eq_pow` 与 `finrank_quotient_range_eq_twoRank`，给出了有限交换群所需的 `C[2]`/`C/2C` 秩相等关系；这解释了下界为何正确，但不产生反向不等式。自然映射 `C[2] → C → C/2C` 一般不是单射（例如 `C = ZMod 4`），不能拿它来代替上述抽象秩等式。

### 1.2 行关系只约束 retained range

`proof/K28OrdinarySemanticCompat.lean:80-100` 的 `finrank_range_ordinaryPiModTwo_le` 仅从

```lean
hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0
```

推出

```lean
Module.finrank (ZMod 2) (LinearMap.range ordinaryPiModTwo) ≤ 20.
```

`trivial_reportK_of_rows_and_growth` 尚需 `hgen : ordinaryPi = 0`，才得到 `C/2C` 的维数至多 20。`proof/K28OrdinarySemanticCompat.lean:244-305` 同样保留：

- `hgen : ordinaryPiModTwo = 0` 推出 `twoRank C ≤ 20`；
- 已有 `ordinaryPiModTwo_subsingleton_iff` 把该 `hgen` 精确化为 retained 模平方式的 ℤ-span 为 `⊤`；
- `ordinary_twoRank_eq_twenty_of_lower_bound` 同时要求 `hrows`、`hgen` 和 lower bound。

故实际短族可直接替换最后一个定理中的抽象 lower 参数，但 `hrows` 与 `hgen` 仍是原前提，这不是新的无条件定理。

代数上的反例形状很直接：令 `C = (ZMod 2)^21`，取 retained range 为任意 20 维子空间，短族的像为另一个 20 维子空间。此时 `twoRank = 21`、`range ≤ 20`、`20 ≤ twoRank`、`2^20 | card C` 全可同时成立。所以这些命题的形式本身不可能夹出 `twoRank = 20`；这不是在具体数域中寻找反例，而是证明所给假设缺少覆盖条件。

### 1.3 积分呈现、类数界与有限指数没有隐藏替代输入

- `proof/K28IntegralKernelObstruction.lean:32-82`：`ordinaryPi_ordinaryClass_range_eq_top_of_surjective` 和 `ordinaryPi_rows_eq_zero_of_surjective` 都显式要求 `hpi : Function.Surjective ordinaryPiInt`。后一个定理还另需真实的整关系。
- `proof/K28OddPrimaryFiniteIndex.lean:69-142`：模平方呈现关系仍保留 `hrows`、`hpi`/`hgen`；`ordinary_twoRank_le_twentyone_of_classNumber_lt_two_pow_22` 要求真实的 `classNumber K28Cubic.K < 2^22`，且只给 `≤ 21`。
- 因而外部分 presented quotient 的 `Q = 2^20` 不能当作 `Nat.card OrdinaryClassGroup28` 或真实类数，也不能只凭商群元素分解推出 ordinary 模平方生成。

若另证真实 `#C < 2^21`，现有 `twoRank_le_twenty_of_card_lt` 足以给 `≤20`；若只有 `#C < 2^22`，即使与实际 lower-20 合用，也仍留下 20、21 两种可能。这里欠的是实际类群/其二-primary 部分的算术，不是重新定义 `δ`。

## 2. Selector / ordinaryPi 桥不能由现有 `hclass` 实例化

`proof/K28ClassTwoTorsionBridge.lean:306-347` 的两个桥要求：

```lean
hclass : ∀ t,
  ClassGroup.mk K28Cubic.K (J t) =
    (ordinaryPrime (selector t)).classGroupMk
```

其中 `selector : Fin 20 → Fin 92638`。`ordinaryPi_binaryExponent_eq_coe_binaryClassHom` 用它识别 retained 类和与短理想类积；`ordinarySelector_fiber_eq_zero_iff` 还使用 signed-nonsquare 假设来判定零纤维。

全库声明搜索只有 `K28ClassTwoTorsionBridge.lean` 自身引用这两个桥；`shortIdeal` 只在 `K28ActualTwoTorsionShort.lean:2071-2132` 出现。没有找到把任何 `shortIdeal` 类等同于某个 `ordinaryPrime` 类的定理，更没有所需的全称 `hclass`。因此不能实例化它们。

另有两个独立限制：

1. 桥使用 `Fin 20`，实际短族使用 `Fin 22`；即使未来构造 `shortIdx : Fin 20 → Fin 22`，也仍须逐项证明上述类等式。
2. 即使补出 `hclass`，桥与 `hrows` 合力至多说明所选 retained 类的 20 维独立性，从而得到 retained range 恰为 20 维；它仍不说明 range 为 `⊤`。所以这不是把 `hgen` 免费消去的路线。

`proof/K28ClassTwoTorsionBridge.lean:41-73` 的矫正是：平方理想类为主类时，理想积主化；覆盖集合利用的是有符号平方和有限主分式理想单位。它不证明任意平方代表的类为 1，更不把任意短类运输到指定素理想类。

## 3. 半理想公式与 Kummer 局部化也没有提供 ordinary 上界

`proof/K28QuadraticIdealCorrection.lean:77-90` 的
`exists_twoTorsion_correction_of_classCharacter` 精确结论只是：存在 `J`，

```lean
(spanSingleton ... (a : K)) = (J : FractionalIdeal ...) ^ 2
∧ (ClassGroup.mk K J) ^ 2 = 1.
```

它没有给出 `[J] = 1`，也没有给出 `IsSquare (a : K)`。而且每个 radicand `a` 自己选择 `J`，不是一个已经控制的统一有限代表集。理想主化后还会引入相应局部化整数环的 **S-units**；不能把这些单位误当成 `Kˣ`，也不能把短族对有限个显式积的 nonsquare 检查扩张成所有 S-unit 的全覆盖。

`proof/K28LocalizedMod2Characters.lean:45-90` 明确了真正的对象：

- `Character` 是 small-localized `ModTwoClassGroup` 的 `F₂`-对偶；
- `ordinaryToSmall` 是类群扩张的加法映射，已证满射，但不是已证单射/等价；
- `characterEvaluation χ j = χ (localizedModTwo j)`。

`proof/K28LocalizedKummerTriviality.lean:137-163` 的新定理精确等价于：实际 supported radicand 若在 `smallKPlaces` 和全部 `Fin 92638` 个 retained ordinary primes 处均局部平方，则全局平方。它刻画的是 **small-localized evaluation kernel**，不是 ordinary retained span 为 `⊤`。即使未来证出这个核为零，也不能沿满射 `ordinaryToSmall` 反推出 ordinary generation；扩张的核仍需另行控制。

## 4. 一个可直接形式化的条件拼接（不是 ordinary 上界）

`proof/K28LocalizedFiveEndpoint.lean:23-53` 已无条件提供实际五坐标证书 `five_nsCertificate` 和秩证书 `five_le_rank_fiveRestriction`，并把原曲线目标收敛到恰好两个输入：`hrows` 与 `hdefect`。新局部化 Kummer 定理可把第二个输入改写为其真实局部—整体形式。

建议签名如下（沿用原文件的 `open`，并补上 Kummer radicand 所在命名空间）：

```lean
import K28LocalizedFiveEndpoint
import K28LocalizedKummerTriviality

open Polynomial NumberField IsDedekindDomain
open Elkies28 Elkies28.FactorRingTransport Elkies28.K28OrdinaryPresentation
open Elkies28.K28ActualKummerCharacter Elkies28.K28LocalizedMod2Characters

namespace Elkies28
noncomputable section

theorem rank_elkies28_of_rows_of_supported_local_global
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0)
    (hlocal :
      ∀ (a : K28Cubic.Kˣ) (ha : New.IsTotallyPositive a.val)
        (hodd : ∀ v ∉ smallKPlaces, (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal)
        (heven : ∀ v ∉ smallKPlaces, Even (v.valuation K28Cubic.K a.val).log)
        (hsq : ∀ v ∈ smallKPlaces,
          IsSquare (algebraMap K28Cubic.K (New.LocField v) a.val)),
        (∀ j : Fin 92638, IsSquare (algebraMap K28Cubic.K
          (New.LocField (ordinaryPrime j)) a.val)) → IsSquare a) :
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28 :=
  Elkies28.K28LocalizedFiveEndpoint.rank_elkies28_of_rows_and_zero_evaluationKernel
    hrows
    ((Elkies28.K28LocalizedKummerTriviality.
      characterEvaluation_ker_eq_bot_iff_kummer_local_global).2 hlocal)

end
end Elkies28
```

其依赖链为：

1. `characterEvaluation_ker_eq_bot_iff_kummer_local_global` (`proof/K28LocalizedKummerTriviality.lean:137-163`)；
2. `rank_elkies28_of_rows_and_zero_evaluationKernel` (`proof/K28LocalizedFiveEndpoint.lean:48-53`)；
3. 一般终点 `rank_of_rows_and_zero_evaluationKernel` (`proof/K28LocalizedDefectEndpoint.lean:71-84`)。

这是一条真实、很短的 Lean 胶水定理，且不需要 `hpi`、`hgen`、`hclass` 或真实 ordinary 类数公式。但它只是新 iff 与既有终点的组合，**没有证明任何剩余前提，逻辑强度上也没有把 `hdefect = 0` 变弱**。尚欠的两项真实输入是：

- 完整 `FullData.A.row i` 在实际 ordinary 类群中的主关系 `hrows`；
- 上述 supported Kummer radicands 的局部平方到全局平方命题 `hlocal`（等价于 92638 个素点分离 small-localized 二次字符）。

所以该拼接不能被报告为新的 ordinary 二秩上界、retained generation 证明或无条件 `rank_elkies28 = 28`。它的价值仅在于避免再去证明 ordinary 整满射，并把原曲线终点转接到新 Kummer 接口。

## 5. 对普通二秩问题，究竟还欠什么

下列任一条都能构成实质输入，但现有文件没有无条件提供：

1. **retained 模平方生成**：`Set.range ordinaryClass` 的 ℤ-span 为 `⊤`，或等价的 `ordinaryPiModTwo = 0`；积分版本可由真正 `ordinaryPiInt` 满射推出。仅 row-rank/Nmod 信息不足。
2. **直接的整体类群上界**：例如真实 `Nat.card C < 2^21`，或更精确地证明 `C` 的二-primary 部分阶至多 `2^20`。外部分 presented quotient 的基数不是这个输入。
3. **完整的类代表与 S-unit 算术**：若坚持 Kummer/Hilbert-90 路线，需要统一控制全部相关二阶理想类代表，并控制所有 `(a) = J²` 产生的相应 S-unit 平方类，再证明所得 supported radicands 被有限 retained 条件分离。22 个类的独立下界不是完整代表集，普通 `Kˣ` 也不是这里全部的 S-unit 群。

给 selector 补 `hclass` 只属于“把一些短类与 retained 类对齐”；它本身不在上述任一充分条件中，也不会消除生成/整体控制需求。

## 审查边界

仅做只读源码、声明及引用搜索，并创建本文件。未修改 production、`lakefile` 或另一仓库，未提交；未运行 Lean build、GP、BNF、矩阵/范数分解或外部模型，未派子代理。
