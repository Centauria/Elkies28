# 旧图与当前证明路径的实质差别

**项目文档索引**：这是迁移过程中的旧图对比记录，不是当前状态页。
下文“当前”“下一道阻塞”均指该记录形成时；当前项目图见
[PROOF_FLOW.mmd](PROOF_FLOW.mmd)。

比较基线：用户提供的较早 Mermaid 图，而不是把“旧图未画出的节点”自动解释为当时不存在。

## 1. 实质进展

这些是当前已经实际取得的、主要是迁移工程上的进展：

| 事项 | 当前证据 | 范围 |
|---|---|---|
| `PadicHodge/Characters` 修复 | `dec1f5c`；根目标与六条标准公理报告通过 | 只关闭相应兼容性问题 |
| `PrimeError` 修复 | `ffa468c`；coordinator 八个 fresh target、26 条公理报告、根 Lake 29,761 jobs 和 12 条审计通过 | 不证明 BDF generation 或 rank；其后出现的是新一层构建问题 |
| `Matrix.det_blockDiagonal'` 去重 | 两个来源的数学结论现阶段统一；三个直接 `LowerBoundLocal` 消费者、六层消费者链、八条公理报告通过 | 按已验证字节纳入此次有界修复；隐参/宇宙顺序与 `simp` 属性发生 API 变化，不作完全保持 API 的宣称 |
| 旧保留 main 目标的再验证 | `K28Audit.All` 和选定迁移消费者的根构建已 RC0（19,219 jobs，7,424.80 秒）；34 个主审计声明仍仅标准三公理 | 只验证行列式候选与选定消费者，不是完整 `K28Arithmetic.Audit` 或 rank 证明 |

9,149 个非 main provider 的来源/目标哈希连续通过，证明的是来源字节一致性，**不是全部形式化内容的编译完成**。

## 2. 旧图的节点为何不同：多数是信息与口径变化

| 旧图 | 新图 | 性质与准确含义 |
|---|---|---|
| `LOWER`，蓝色 | 仍为历史下界，恢复蓝色 | 只是分类口径。它是迁入 `main` 前就有的证明，不应重新涂作本次新完成的工作 |
| `MAINW`，蓝色 | 仍为 `dim W = 2`，恢复蓝色 | 同上；没有新增三个大分歧类、类特征或新的维数结论 |
| `EXACT` | 拆成 `INT`、`ODD` 再汇入 `EXACT` | 细化了同一缺口，不是新完成了精确类群呈现或 index 数据 |
| `TWO` | 展开为 `twoSpan = top`、mod-2 核包含、`2e_j` 包含关系 | 是显示缺口内容更完整，不是二局部饱和已证 |
| `GS` | 保留为最终 Selmer/descent 目标，同时显示 `dimNormSel` 和 KSW 条件接口 | 把仓库原有的真实 Lean 合约明确画出来，非新增证明；`dimNormSel ≤ 28` 及 KSW 的三项实际输入都还没有 |
| `SCALAR` | 仍明确写数量 15,515、`i ≥ 133640` | 范围没有改变，更没有把 scalar 扩展为全部 149,155 行 |
| `VAL` | 合并进 `NONSCALAR` 的注释：“局部公式和一个元素不等于整行” | 是防止误读的标注方式；没有整行或整批 non-scalar 形式化新进展 |
| `FK` | 展开为右 $\mathbb F_2$ 核、`A·N=2H`、CSR/minor，再明确否定 Smith 推断 | 同样的数据与范围，未把它误升级成整数核 |
| `AUG`、`FIN` | 放入“条件接口”子图 | 只是分组；仍要求残余秩、行关系、生成、实际下界、解析界等未供给前提 |
| 未画 Minkowski | 新增“已有一般生成，但不是所需保留族生成”节点 | 是旧信息初次出现在图里，不是本次新证明并完成了 `Fin 92638` generation |
| 未画完整 prime family | 新增 `Fin 92638` 和 `ordinaryPi` 节点 | 显示已有的真实数据构造，特别注明对象构造不等于满射 |
| 未画 BDF 小截断负结果 | 新增 $1<T\le2^{34}$ 的 $S(T)<D(K28)$ 节点 | 是有界负面事实，排除这一条小截断用法，不是 ordinary generation 的证明或反证 |
| 只画 rank 总目标 | 展示 `rank ≤ dimNormSel` 及带 `dimNormSel ≤ 28` 前提的等式接口 | 前者是已证归约；后者缺的条件没有改变；不能因此说 rank 已证 |
| 简单“已完成/未完成”颜色 | 蓝色=迁入前 main，绿色=有界已证结果，黄色=条件接口，红色=实际缺口，灰色=工程状态 | 原来是蓝/绿/黄/红的含义略有混用，现在把“继承自 main”和“当前已核验局部事实”分开 |

## 3. 没有关闭的关键数学缺口

下列实质内容与旧图所指相同；节点名称或拆分方式改变，不意味着已经获证：

1. **133,640** 条 non-scalar 行关系；
2. `ordinaryPi` 的真实整数满射及所需小素族生成；
3. 二局部饱和、`twoSpan = top`、mod-2 核包含及 `2e_j` 行包含；
4. 实际整数核精确性 `R = ker ordinaryPi`；
5. 真实 ordinary class number、完整 odd-primary presentation 和全局 index certificate；
6. `g_S = 13`、`dimNormSel ≤ 28` / KSW 输入及最终 Selmer/descent 接线；
7. `rank_elkies28` 本身。

## 4. 新增的下一道工程阻塞

行列式去重的私有重放已越过其对应碰撞，随后实际暴露：

```text
environment already contains 'FractionalIdeal.toPrincipalIdeal_eq_one_iff'
from LowerBoundLocal
```

另一来源为迁入的 `TauCeti.RingTheory.FractionalIdeal.Operations`。这是**当前待修的迁移问题**，不是数学主定理的反例，也不使已完成的行列式编译与公理检查倒退。

整合中已得到模块边界的反面证据：试图只做 vendored 文件单侧重导出，会在“必须导入非 `module` 的 `LowerBoundLocal`”和“真实 `module` 消费者无法导入非 `module` 重导出文件”之间失败。那个路线没有被画成绿色修复。

当前项目色标主图：[PROOF_FLOW.mmd](PROOF_FLOW.mmd)。
历史形式化覆盖快照：[PROOF_COVERAGE.md](PROOF_COVERAGE.md)。


## 5. 当前进度更新：ClassGroup 与 classGroupMk 已完成有界修复

此前列为阻塞的 `ClassGroup.mk_eq_one_iff_exists`、`ClassGroup.mk_toPrincipalIdeal` 已经验收。只删除前两项的错误候选真实触发了第三处重复 `HeightOneSpectrum.classGroupMk`，没有将它漏算为已修复。完整候选保有这一个同体透明定义所需的公开 class map。

它们的类型/参数化范围分别是：ClassGroup pair 的数学前提相同，但 `[IsDomain R]` 的 instance 顺序改变，故属明确 API 差异；`classGroupMk` 的 type、定义体与透明度均已在三个环境中检验通过。

独立重放为 44 成功 + 6 预期失败、68 个 fresh artifacts 与 68 条标准公理报告。聚焦根构建为 RC 0（20,533 jobs，44.20 秒）。技术力投入已改为具体边界修复配合剩余重复声明普查，不再为每个发现都重新书写一笔孤立“完成迁移”的报告。

下一个实际阻塞为 `HeightOneSpectrum.comapOfNeBot`，仍未解决；更重要地，所有生成、133,640 个非 scalar 行、整数核、真实 ordinary class number 以及 rank 的原有数学缺口均未改变。


## 颜色的统一

当前项目图 [PROOF_FLOW.mmd](PROOF_FLOW.mmd) 已统一：蓝色与绿色曾经混入的
“main 原有/后续集成”区别取消了。证明和真实数据构造是否已经完成，
不按 Git 来源区分；绿色统一表示已形式化完成，黄色表示条件接口，
红色表示未供给的数学输入，灰色仅表示工程收据。上述历史配色描述保留
作旧图对比，不是当前分类规则。
