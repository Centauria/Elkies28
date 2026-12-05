# Elkies28：远程算术攻关分工

## 当前基线与边界

- 分支 `checkpoint/prime-above-26` 已包含八批本地组件以及 `RawMatrixCertificate/src/` 下的全部 **1351 个外部 Lean 文件**。
- 原题的版本仍为 Lean **4.36.0**，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`；Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，TauCeti `d91980bd…`，DedekindZeta `15f9d0d3…`，FormalConjectures 上游 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。
- 目标不是重新验证已有包装，而是证明 `g_S≤13`。已有非平凡下界 `28≤finrank`，已有显式 `13≤g_S` 和 `¬g_S≤12`，以及经独立编译的字面类型适配器
  `g_S≤13 → finrank ℤ elkies28.Point = 28`。因此当前条件链需要真正的 **`g_S=13`**，不是接口重命名。
- 已完成的有效材料见 `checks/K28MaximalOrder/`、`RawMatrixCertificate/`、`BDFLocalization/`、`LargeRamified/`、`SmallLocalization/`、`QuadraticBDF/`、`K28RelationProducers/`、`VerificationBaseline/`。有状态摘要在 `CoordinatorCheckpoint20261205.md`。
- 这是未解问题，不是已经形式化的秩 28。没有 `hg` 也不存在可以向原题提交的完整证明。

## 远程执行环境须知

这些忽略目录是指**协调者当前 Linux VM 的本地缓存**，克隆者不应假定远端自动拥有：
`.scratch/review-real-sign-fixed-v2/olean`、`.scratch/dk-sw-layer-36/source`、`.ultramath/`。
可在自己的工作区准备同版本 Lean/依赖，或向协调者索取明确的缓存交付路径。**不要把 `/opt` 中 Lean 4.33/4.35 与 4.36 源码混用。** 固定 Lean 4.36 和 14-entry LEAN_PATH；不要把 TauCeti 与旧 LowerBoundLocal 的 FractionalIdeal 名字冲突误判为数学事实重命名。
大包可选重放一向耗时的前 1351 编译请不要作为工作开场白重跑。优先各组件的集中 Lean 证明和审计。

### 交付门槛

每个方向都必须先复制实际源码到自己的私有工作目录，给出可执行 `replay.sh`、真实退出码/时间、源码和依赖 SHA-256、展开签名、原始 `#print axioms`，标明 fresh 与 accepted-cache 的界限。
新结果只许 `{propext, Classical.choice, Quot.sound}`。不允许 `sorry`、`admit`、`native_decide`、自定义公理、`opaque`、`unsafe` 或隐藏内容承载的 `Fact`/`Datum`。不要把必需的 `hgen`、`hBDF`、`hcover`、`hA`、精确呈现、`dimW=2`、`Re>1/2` 非零、`g_S≤13` 作为假设或重命名结构交回。不要声称"仅矩阵秩下界"或"保留 rank deletion"推出精确性、生成或 rank=13。

每批通过门槛后才纳入有效 `checks/<component>/`，并单独 commit。不要把未完成文件留作最终语义完成声明。持锁的单一资源按需 `-j1`；各人的 `REPLAY_OUT` 必须不同。不要 reset、force-push 或改写他人提交。

## 任务 T1 — 普通类群精确呈现与保留因子基（owner: ordinary-class）

**目标：** 构造真实 K28 的保留理想族和纪律化 `Fin 92638` 索引，将每一保留行证明为真最大阶主理想，并连接原矩阵到这个类群的精确呈现。

1. 从 `Columns.txt` / RelationInput 逐列恢复真 `HeightOneSpectrum` 对象，使用 `p=41`、`p=59`、dyadic 的已验证模式，不能套用 mod-h 分解下标到最大阶指数位置。
2. 行/列编号与 `Path` 信息须在 Lean 内可见；`rank>=92618` 只能给出关系空间的下界。请明确区分 `\pi` 是否满射、原始关系空间的大小和 `ker \pi`。
3. 若得到类生成，利用矩阵秩给出普通类群模二秩 `≤20`；若有另外的 `≥20`，才得到精确呈现。不得直接用 `hgen` 作为前提把精确性再包一层。
4. "149155 个真实关系"如果只是外部 PARI/HNF 计算记录，不等于它的 Lean 算术制造完成。README 中已经记录的处理历史不能补足此步。

**起点：** `checks/K28RelationProducers/`。最大阶、ERRATA 等已提交内容可复用，不要重新做三个 p 的样例或声称它们就是全局精确呈现。

## 任务 T2 — 小局部化秩 `g_S0 = 15`（owner: small-local-rank）

**目标：** 在实际小素理想/`FactorIntegers` 语境下计算 `g_S0=15`，而非再展示 17×20 数值矩阵。

1. 用真实 17 小素列、其右核限制坐标和完整普通呈现来建立 small-dual 的语义字典。抽象维度 5/15 的数值事实不自动推广到真实类群。
2. 明确 7、11、13 的第二类次数类已由 `smallPlaces_sdiff_classTorsionRank2` 处理，保留的 degree-one 类不能被又误删一次。
3. 不得假定普通呈现精确性或直接照抄 `LOCALIZED_CLASS_NO_GO` 的结论代替实际对象；必须导出实际 rank 或给出严格反例。

**起点：** `checks/SmallLocalization/`，以及小 dual 的现有数据和 `FullMatrix` 关系／右核证书。最终要与 T3 无关的 `smallPlaces` 对接，而不是同构名称不同的替代集合。

## 任务 T3 — 三个大分歧类的独立性 `dim W = 2`（owner: dim-W）

**目标：** 在 `LargeRamified` 的真实模二局部化 `smallPlaces` 环境下证明
$\dim\langle \mathfrak r_1,\mathfrak r_2,\mathfrak r_3\rangle=2$。

1. 可使用实际导数赋值 $\nu_{\mathfrak r}(\mathrm{deriv})=1$、$\nu_{\mathfrak u}(\mathrm{deriv})=0$，但这些本身不是独立性证明。
2. 构造真实的两个 Kummer/类特征或加性泛函，给出 `110/101` 的求值，或称量化的赝独立的实际关系 `r1+r2+r3=0` 及二维张成。
3. 交付真实对象而非抽象 `Fin 3 → V` 上界；若发现维数小于 2，必须展示严格反例，而不是隐藏规范化或错误填充。

**起点：** `checks/LargeRamified/`。这里预计 $g_S=15-\dim W=13$，不先预声称存在三组独立切割；第三类关系不可忽略。

## 任务 T4 — BDF 障碍分支排除与全局生成（owner: BDF）

**目标：** 证明真正的 BDF/二次生成，或在允许的公理下找到一个替代全局类生成证明。

1. `checks/QuadraticBDF/` 证明的只是 `生成 OR 阻碍`：若没有小素类生成，则有非主二次 ray 特征，且在所有真实小素理想上平凡。请阅读 `200440` 与 `31/32` 的严格范围，不将其升级成 `Re>1/2` 或 RH。
2. 实际 BDF 精密反证需要解析边界中对应的零和自由分布/显式公式，不能只重新编译有限不等式或切换旧类名。完全实字段上的归一化和 gamma 完成需要现存兼容层的真实计算，而不是直接套 CM。
3. 若使用 BDF 的统一形式（非字符 strip 转移），必须同名准确说明所用文献定理及其完整字符范围与来源。变量名为 `hH` 的半平面非零仍需生产；`External.*` 的三个已有文献公理不能拿来当作新成果。
4. 只能把真正的解析矛盾闭合，`hgen` 不是可包装输入。若纯 K28 算术生成另行可证，保留证明路径而非偷偷换成无验收范围的 ERH 公设。

**起点：** `checks/QuadraticBDF/` 及材料 `OnBach.txt`（如果当前环境中存在），不重复已完成的字典。

## 任务 T5 — 最终代数汇总（reserve: integration）

等待 T1–T4 真实结果。汇总接口必须仍是现有 $g_S\le13$ 而非一个改名为 `Datum`/ `Fixed`/`Normalized` 的假设包装：

$$g_{S_0}=15,\quad \dim W=2 \Rightarrow g_S=13,$$

再调用现有字面类型条件终点，与 $28\le r$ 合并到原题 $r=28$。这是为什么普通精确呈现、T2、T3 和 BDF 都是**仍待证明的算术步骤**，而不是已经由先前提交完全消去的步骤。若走替代路线，必须明列后果并保持完全形式化的算术接口。

召集时请让每个所有者各自提交其源文件和回放，而不是互相签一个“already solved”的模板。没有所有必需构件被独立验证前，T5 不得发布最终结论。

## 通常无需重新执行

- 1351 个 raw-matrix Lean 模块的全量 fresh 重放（已完成；源已入逗提交）；
- 完整 67 模块 Lean 4.36 闭包和字面目标适配器（已验证）；
- 旧的最大阶、外部清单或压缩归档的再次复制（已有有效文件）；
- 不再把纯条件 forwarding 适配器或任意 kernel lemma 声明为推进 $g_S$ 的真实算术证明。
