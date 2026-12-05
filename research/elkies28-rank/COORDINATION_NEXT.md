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

---

# 并行任务与认领总表（自留 / 远程）

下面是**总协调者与远程机器共同使用**的任务表。它重述每个人的持有物与可验收输出，而不是把“处理了”当作“证明了”。上一次确认远端 `main` 为 `e4b8f17`。任务开发现在**各自的分支**上进行：当前协调者为 `local/elkies28-arithmetic`，远程另建自己的工作分支，先保留独立提交，最终统一验证后合并。不得直接覆盖彼此路径或 `main`。

## 0. 总目标与完成判定

最终需要 `hg : g_S ≤ 13`。现有已验收接口才把这一个真实算术假设转换为原题的 `finrank ℤ elkies28.Point = 28`，同时已有 `13≤g_S` 与 `¬g_S≤12`。因此完成真目标时应有

1. 实际 `g_S=13` 的 Lean 证明；
2. 由现有字面类型适配器产生的目标等式；
3. 新导出项全部只有 `{propext, Classical.choice, Quot.sound}`。

原上游 `rank_elkies28` 自带 `sorryAx`，既不是合法最终导出，也不能作为隐藏依赖。没有上述第 1 条时，T1–T4 各自也只允许提交**有明确范围的组件**。

## A. 总协调者（当前 Linux VM）的任务

| 编号 | 持有任务 | 可验收结果 / 禁止情况 |
|---|---|---|
| C0 | **验收、重放与集成**：复核所有远程报告和源码，特别是对象、selector、index 与公理。按目录分批 `git add`，每批 commit 后再进行下一批。 | 不得接受成员自报的“编译成功”代替独立复制重编译；不得把接口重命名或自证书当作证明。未实际运行新鲜 Lean 检查的内容必须明确标为参考材料。 |
| C1 | **新增一个合法的非 index 小素数主关系试点**：以 `p=43` 为首选候选，先积分性、conductor coprimality、真多项式根与分解形状，再构造真实最大阶素理想和类关系；若 $43$ 的分裂的形状不合适，选择其他被已验证指数排除条件允许的素数。 | 保持 `K28ScalarFortyOne` 和 `K28RawColumns59` 的模板。不得照抄三个根、GP 位号或拟设出完全分裂的样子。`C1` 只证明素数特有的 p-fibre/主关系，不宣称由此导出 hgen 或全局呈现。 |
| C2 | **实际 small-localized 的一个坐标/素类语义桥**：选择尚未 proofed 的有理小素数，连接真 `HeightOneSpectrum`、`absNorm`、inertia 与原始列标签，补足 small-dual 坐标所需的实际含义。 | 不能只证明一次 generic quotient kernel。要有实测 K28 对象及对应数量/标签/坐标。优先加入 T2 需要而尚未被 7/11/13 覆盖的素数；如果首候选不适用，报告首个具体代数问题。 |
| C3 | **远程提交的独立审核与提交纪律**：每个组件检查批注、源与依赖哈希、展开签名和公理，区分 Windows 原产出与 Linux fresh replay，使用显式目录进行操作。 | 不重写他人工作、不 stash、不 reset、不 amend、不强推。失败构建与变化终端日志不能进入静态自哈希；不要只收最后 SUCCESS 而丢失第一次源错误。 |

**C1 与 C2 先作为短途 Lean 算术生产任务进行，不与远程 T1–T4 的全面方向重复；C0/C3 是验收与集成角色，防止误把通用封装收为新算术。**

## B. 远程机器的任务

| 编号 / owner | 真正未解决的问题 | 必须产出后方能验收的内容 |
|---|---|---|
| T1 / ordinary-class | **普通类群精确呈现**：真实 `Fin 92638` 保留因子基、每个主关系、真实的满射和核关系。 | 对全部应计数列有真实最大阶对象与正确的原列索引；不能只以关系矩阵或四个样例充当全局。`rank≥92618` 只在满射和所有行都为主关系时给出 dim≤20；精确性需另证。 |
| T2 / small-local-rank | **实际小局部化秩 `g_S0=15`**。 | 真实 17 小素列/坐标与 genuine class quotient 的维度公式，`classTorsionRank2 (smallPlaces.integer FactorField)=15`。抽象 17×20 矩阵不是交付终点；不得以普通精确性作为默认前提。 |
| T3 / dim-W | **真实三个大分歧类的 `dim W=2`**。 | 实际 Kummer/类特征或加性泛函的 `110/101` 求值与独立性，或者严格反例。三元关系（若得到）只提供 dim≤2，不足以证明独立。 |
| T4 / BDF | **BDF 阻碍分支排除（生成反证）**：或另一合法的全局类生成证明。 | 用论文对应的完整字符范围/解析估计关闭阻碍分支，精确给出小素类生成。`Re>31/32` 非零不是全局 BDF 所需，也不能将已有 `External.*` 的三个文献公理当作新许可。不能偷借 CM-only normalization。 |

**T1 与 T4 可能互相依赖“生成”的真正内容，但不得一例代替另一例声称完成：T4 的值需要实际消除 analytic obstruction，而 T1 的矩阵不能自证 hgen。** T2 借用 T1 的 ordinary exactness 时必须等待或注明这是真正依赖，不只是抽象矩阵延迟。

## C. 预留给汇总的工作（不预先标为已开始）

最终计分路线是 $g_{S_0}=15$ 与 $\dim W=2$ 推出 $g_S=13$，再与已证明的 28-point 下界和字面类型适配器合并。此汇总只能在 T1–T4 的真实对象和证明都完成后启用。禁止：

- 用“固定层”、“归一化数据”、“AddedGapInput”代替待证事实；
- 调用只有条件结论的模块而声称 hg 获得证明；
- 把信息来源不明的数值位置/类群卡片代替真实 K28 对象；
- 直接到 `/opt` 找旧 Lean 4.33/4.35 导入 4.36 源码。

若某个方向得到严格反例，也要给出可运行的最小反例和证明不依赖任何文献型未证输入；该书式该方向的证据路线，而不是失败的证明。

## D. 状态标签

- **已收口：** 最大阶/整基、外部矩阵 Lean 源码（基线重放）、深度二度残差与局部化关系、二次字典与 $31/32$ 小区域结果为本地 checked components。
- **远程认领中：** T1–T4，均尚未闭合。
- **本地短期任务：** C1 与 C2 的具体 Lean 生产，然后转入 C0/C3 验收；它们的全部进度必须由 fresh replay 支撑。
- **保留到各缺口完成后：** 最终 `hg` 与原题汇合，以及任何官方目标验证。
