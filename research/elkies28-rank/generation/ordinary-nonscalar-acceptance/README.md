# ordinaryPi 小范围验收（受限、未完成）

> Historical status report (2026-12-14): the restricted replays recorded here
> failed because of missing oleans and resource limits, not a mathematical
> counterexample. The complete aggregate and the original rank-28 theorem were
> subsequently built and audited; see `FINAL_ACCEPTANCE.md` and
> `DELIVERY_MANIFEST.md`.

日期：2026-12-14（Asia/Shanghai）。工作副本：`D:\Spaces\Lean\Elkies28-line1`。

**结论：本次没有验收 `[0,100)`、`[0,1000)` 或 `[0,133640)`；没有目标的 `#print sig` 或 `assert_axioms_only` 完成。以下是缺失 Olean、时间/资源中止的证据，不是数学证明失败。普通行关系不是生成关系，更不是 rank=28 的结论。没有启动大范围计算。**

## 实际运行与结果

运行器见 [Run-Lean.ps1](./Run-Lean.ps1) 和 [Run-Lake-Dependency.ps1](./Run-Lake-Dependency.ps1)。直接 Lean 均以 `lake env lean -M 8192 -j1 -o <research Olean> -i <research Ilean> <source>` 启动。只有命名 PID 树会被停止。250 ms 采样；内存为 Windows `WorkingSet`（有硬 `-M` 限制，但没有 job-object 的真实 commit 峰值）。`PeakTreeWorkingSetBytes` 是监视器对存活进程的 `max(WS,PeakWS)` 之和的最大采样值，可能包含共享页，不能当成精确同时页驻留或 RAM 上界。

| 尝试 | 实际结果 | 真实时间 / RC | Lean CPU / 采样内存 | 证据 |
|---|---|---|---|---|
| 轻量 import/probe：[Probe.lean](./Probe.lean)，含 `ordinaryPiOn_0_20` 的签名及公理检查 | 120 s 超时并停止自己的 PID 树；未产生目标 Olean，stdout/stderr 均为空，**没有签名/公理结果** | 120.700 s；RC=-1（强制停止，不是 Lean 正常退出）；root PID 52916，Lean PID 28420 | 9.0625 s；Lean 323,870,720 B；tree 811,515,904 B；最多 1 个 Lean | [metrics](./00-probe.metrics.json)，[stdout](./00-probe.stdout.log)，[stderr](./00-probe.stderr.log)，[采样](./00-probe.resources.csv) |
| 正式 1：`NonScalar.GeneratedShards.R000000R000100.BatchInterval`，目标源码声明 `ordinaryPiOn_0_100` | **RC=1：缺少 `NonScalar...Batch000000000100.olean`，未进入目标检查**。不是 theorem/axiom 错误 | 56.107 s；RC=1；root PID 52528，Lean PID 35440 | 5.96875 s；Lean 480,096,256 B；tree 968,101,888 B；最多 1 个 Lean | [metrics](./01-aggregate-0-100.metrics.json)，[stdout](./01-aggregate-0-100.stdout.log)，[stderr](./01-aggregate-0-100.stderr.log)，[采样](./01-aggregate-0-100.resources.csv) |
| 正式 2：`lake -K moreLeanArgs=["-M","8192","-j1"] ... build NonScalar.GeneratedColumns.Blocks.R02000R03000:leanArts` | 实际子 Lean 无 `-M` 或 `-j1`，即时停止自己的 PID 树；未生成该 Block Olean。**不声称这些参数成功转发** | 11.647 s；RC=-1（强制停止，无子 Lean 自然 RC）；root PID 31952，Lake PID 23400，Lean PID 44172 | 0.453125 s；Lean 112,533,504 B；tree 840,785,920 B；最多 1 个 Lean；自有进程 affinity mask 15 | [metrics（完整子命令）](./02-column-R02000-R03000-build.metrics.json)，[stdout](./02-column-R02000-R03000-build.stdout.log)，[stderr](./02-column-R02000-R03000-build.stderr.log)，[采样](./02-column-R02000-R03000-build.resources.csv) |

Probe 使用的 [K28Audit.AxiomCheck](../../../../proof/K28Audit/AxiomCheck.lean#L13-L26) 的 `assert_axioms_only` 允许项恰好为 `[propext, Classical.choice, Quot.sound]`；但本次针对小范围的命令没有完成，所以这只是检查器设计，不是目标通过报告。

命令版本和初始资源在 [environment.log](./environment.log)：Lean/Lake 4.36.0，Lake 5.0.0-src+611c117；32 logical CPUs，93.6 GiB 物理内存，起初空闲约 65.54 GiB；`gp.exe` 未找到（PowerShell `gp` 是 `Get-ItemProperty` 别名）。

诊断用的 `lake ... --no-build --no-cache ... R000000R001000` 仅退出 3 并重放大批 trace/out-of-date 文本，见 [stdout](./lake-no-build.stdout.log) 和 [stderr](./lake-no-build.stderr.log)。这不是独立证明成功，也不是正式验收尝试。正式 2 的大日志同样主要是 `Replayed` 和旧 trace；其文本里的 `D:\Spaces\Lean\Elkies28` 是历史记录。实际被监控的 Lean 子进程以本 repo `Elkies28-line1` 的源/输出运行，见 metrics 中完整命令；没有把另一个 repo 的 Olean 加入 `LEAN_PATH`。

## 真实行语义（静态有限样例）

目录内没有单独的 `Row00000.lean`。读到的首个原子行实际位于 [Batch000000000100.lean](../../../../proof/NonScalar/GeneratedShards/R000000R000100/Batch000000000100.lean#L752-L772)：`row00000_certificate` 由 `ShardRowSupport.mkExtendedRowCertificate` 装配，带真实稀疏 entries、raw、denominator、scaled、a/b、`hA`、`hraw`、`hmerge`、`hden`、局部整除 `hlocal` 和 norm 等假设；结尾的 `row00000_ordinaryPi` 精确为 `K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨0, by decide⟩) = 0`。

它调用 [RowScaledCertificate.lean](../../../../proof/NonScalar/RowScaledCertificate.lean#L80-L112)：先证 scaled 素理想幂乘积等于 `Ideal.span {scaledRaw ...}`，再重写 `c.A_row`、ordinaryPi/main 和 sparse-row relation，并使用 `merge`、scaled 和 denominator 的因子化。该 Batch 也显式重写非平凡范数并 `norm_num`，例如 `:746-750`；`RowScaledCertificate` 原始结构在 :20-70，含 `A_row`、`raw_matches`、`merge`、denominator/scaled factorization 和 local/norm 字段，而不是 `True`。

依赖方向：`BatchInterval` → `Batch000000000100` → `ClassRowBridge`、`ShardRowSupport`、93 个 `GeneratedColumns.Blocks`。仅对命名文件的静态 [forbidden-scan](./forbidden-scan.json) 未发现词级 `sorry`/`native_decide` 或行首 `axiom`；**这不是传递公理审计，也绝不能代替未完成的 `#print axioms`/`assert_axioms_only`**。`by decide` 是 Lean kernel reduction，不是 `native_decide`。

## 余量与成本：仅从事实作风险判断

[dependency-summary](./dependency-summary.json)（由 [Collect-Evidence.ps1](./Collect-Evidence.ps1) 重新统计）：完整范围有 1,337 个 Batch、1,337 个 BatchInterval 源，Batch 源合计 5,205,020,574 B；BatchInterval Olean 数为 0。93 个 Column Block 源合计 81,949,825 B；仅 8 个 Olean/ILean 对存在，缺 85 个。故 `[0,1000)` 依赖的 10 个 Batch 不能运行，`[0,133640)` 不能运行，不能从缺依赖状态推断证明错误。

[cost-estimate](./cost-estimate.json) 只能给出**磁盘外观规划情形**：8 个已有 Block 的源 6,994,878 B、Olean 53,679,000 B，比例 7.67404；按该任意比例推余下 85 个 Block 源 74,954,947 B，额外 Olean 约 575,207,545 B（约 0.54 GiB）。若机械套用于 Batch 源，则情形值约 39.94e9 B（约 37.2 GiB），但 Batch 与 Block 的比例可能完全不同；这不是已测磁盘需求、不是 RAM 上限、更不是 CPU 估算。

任何 Column/Batch 都没完成，探针也超时，因此单核总 CPU、墙钟时间及最终聚合 import 的内存峰值皆 **UNKNOWN**。小聚合虽只有少量定理组合行，其 Olean 依赖链并不小；需要一个代表性 Block 和 Batch 在合规 `-M`、单线程下真实成功后，才能外推 CPU/峰值内存。在此之前，以串行、共享依赖复用、分批/增量构建并保存日志；同时导入的最终 Olean 以及 Ilean 另有 I/O、空间风险。本次没有构建 85 个 Blocks、任何 Batch 或整个 133640 聚合。

## 哈希与副作用

源文件哈希见 [source-hashes.json](./source-hashes.json)，包括 Batch、BatchInterval、两个聚合文件和 Probe；结束时复核五个文件均未改变。所有 raw stdout/stderr 与资源采样保留在本目录；没有 replay `.txt`。

未改 proof 源、lakefile、Git 或另两个 repo，未删除源/草案，未提交。第二次命名 Lake 构建允许写入本 repo build artifacts，但未产生目标 Olean/ILean/trace；发现产生的元数据为 `.lake/build/ir/NonScalar/GeneratedColumns/Blocks/R02000R03000.setup.json`。此外，诊断/正式运行的 artifacts 仅落在本研究目录。

## 主 agent 收尾确认

主 agent 已核对本报告、相关源码接口与后台作业状态；所有本任务的进程都已停止。
这不是新通过的算术定理，也不会供应 `K28OrdinaryAggregateBridge` 尚未偿还的输入。
本报告本身作为受限验收的边界记录提交；大量日志、采样、探针以及 replay `.txt`
仅保留在本地诊断目录，不纳入本次 Git 提交，也不是默认应删除或无用的文件。
后续终端聚合必须先验证正确的依赖构建与参数传递，再决定资源预算，不重复这一
无目标 Olean/超时试验来冒充全行验收。
