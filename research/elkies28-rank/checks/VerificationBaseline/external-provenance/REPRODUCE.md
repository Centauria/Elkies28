# 复现命令与证据边界

本文件描述**已使用的工具链和复现命令**；是否已完成最终定理只以 `OUTPUT/STATUS.md` 和最终的 `OUTPUT/REPRO/*FINAL_BUILD_AUDIT*.json` 为准。一个 `.olean` 文件或外部程序的 `rank` 输出本身不是证明。

## 固定环境

- Windows 11 专业工作站版，64-bit，实际版本和 CPU/RAM 见 `OUTPUT/REPRO/02_environment.log`。
- Lean `4.36.0`，`x86_64-w64-windows-gnu`，commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（正式 v4.36.0）；其余八个依赖提交见 `OUTPUT/REPRO/13_dependency_lock.log` 和 `OUTPUT/manifest.json`。
- Lake lock SHA-256 `092dd8b788bf0f0b3bf750c9d2ecfbf0acfc821d536ff72ce07185a094870a3c`。
- Python 统一通过 `uv 0.13.10`、CPython `3.12.14`、`--offline --no-project` 执行。
- Lean 使用 `-j1 --tstack=400000`。驱动器的 `-M` 是每个 Lean 子进程的内存上限，不是机器总内存上限。

在包根目录（含 `MANIFEST.sha256` 和 `OUTPUT` 的目录）运行以下 PowerShell：

```powershell
$uv = "$env:USERPROFILE\scoop\shims\uv.exe"
$PY = @('run','--offline','--no-project','--python','3.12.14','python','-I','-B','-u')
elan run leanprover/lean4:v4.36.0 lean --version
elan run leanprover/lean4:v4.36.0 lean --print-prefix
```

## 原始材料、G1 和独立证书复核

```powershell
& $uv @PY OUTPUT/SCRIPTS/verify_projection.py .
& $uv @PY OUTPUT/SCRIPTS/verify_staircase.py
& $uv @PY OUTPUT/SCRIPTS/verify_krylov.py --certificate OUTPUT/DATA/FROZEN/wiedemann_quotient.cert.txt
& $uv @PY OUTPUT/SCRIPTS/verify_krylov.py --self-test
& $uv @PY OUTPUT/SCRIPTS/verify_direct_packets.py --staged-source OUTPUT/SOURCE_COMPLETE
& $uv @PY OUTPUT/SCRIPTS/verify_direct_packets.py --self-test
& $uv @PY OUTPUT/SCRIPTS/verify_exact_checks.py
```

前两项分别从冻结的有符号整数 CSR 重建原始奇数支撑、307 个零奇数列和 92638 列投影，并复核 81841 行阶梯见证。Krylov 复核器重新读取整数 CSR，不导入 C++ 生成器；直接数据复核器重算全部 83418 个逆向首击包、9200 个残差点积和发出的 Lean 字面量。

外层归档（如果位于包根目录上两级，与原工作区一致）：

```powershell
Get-FileHash -Algorithm SHA256 ..\..\Elkies28LinearCertMaterials.tar.gz
# 必须等于 753559d74f585380099c9282f2b829acd68bbec0726820e155172f1e9b64b259
```

## 从零开始的新输出目录构建

下面的 `FINAL_CLEAN` 与 `FINAL_CLEAN_LOGS` 必须尚不存在。驱动器从导入图计算传递闭包，按依赖调度，逐模块记录实际 meter 日志；失败时保留 `run.jsonl` 并停止未启动的下游模块。

```powershell
& $uv @PY OUTPUT/SCRIPTS/build_lean_graph.py `
  --source OUTPUT/SOURCE_COMPLETE `
  --build OUTPUT/BUILD_FINAL_CLEAN `
  --logs OUTPUT/REPRO/FINAL_CLEAN_LOGS `
  --jobs 6 --memory-mib 12000 --timeout 3600 `
  DirectExportAudit
```

若使用已验证的阶段继承，第一阶段必须从新目录开始。第二阶段会逐项检查第一阶段的完成事件、源码和 `.olean` 哈希、路径、参数、工具链以及依赖闭包，然后才接受继承。它不能把任意现成 `.olean` 当作证明。

```powershell
# 已执行的实际第一阶段：新目录 BUILD_PROOF_179 / 日志 179_STAGE1
& $uv @PY OUTPUT/SCRIPTS/build_lean_graph.py `
  --source OUTPUT/SOURCE_COMPLETE `
  --build OUTPUT/BUILD_PROOF_179 `
  --logs OUTPUT/REPRO/179_STAGE1 `
  --jobs 6 --memory-mib 10500 --timeout 3600 `
  FinalChecks DirectQuotient GenericQuotient KrylovData

# 用已修正的导出源码正常复现；全新日志目录请更换后缀：
& $uv @PY OUTPUT/SCRIPTS/build_lean_graph.py `
  --source OUTPUT/SOURCE_COMPLETE `
  --build OUTPUT/BUILD_PROOF_179 `
  --logs OUTPUT/REPRO/192_STAGE_DIRECT `
  --extend-from OUTPUT/REPRO/179_STAGE1/run.jsonl `
  --jobs 6 --memory-mib 12000 --timeout 3600 `
  DirectExportAudit
```

第一条命令不允许在现有实测目录上重跑；要重跑请换全新后缀，保留原始日志。正常复现只能继承明确列出的成功阶段，不能跨越失败阶段。

本次历史第二阶段中，995/996 个模块成功，唯一失败是导出审计把根命名空间 `KrylovCert` 错写为 `Elkies28.KrylovCert`；失败日志 `192_STAGE_DIRECT/0996-DirectExportAudit.log` 仍保留。秩定理本身在该日志第 6–7 行已经成功打印。只修正该 `#print axioms` 名称后，用下列显式部分继承完成审计修复：

```powershell
& $uv @PY OUTPUT/SCRIPTS/build_lean_graph.py `
  --source OUTPUT/SOURCE_COMPLETE `
  --build OUTPUT/BUILD_PROOF_179 `
  --logs OUTPUT/REPRO/195_DIRECT_AUDIT_REPAIR `
  --extend-from OUTPUT/REPRO/192_STAGE_DIRECT/run.jsonl `
  --allow-partial-extend --jobs 1 --memory-mib 12000 --timeout 3600 `
  DirectExportAudit
```

`--allow-partial-extend` 只继承逐项源码/产物 SHA 验证成功且依赖闭合的模块；失败模块没有 `.olean`，也不能进入继承集合。最终审计还要求后续收据显式引用该失败收据，并逐项排除其失败清单，绝不把它改写为成功。

## 导出公理与源码约束

`DirectExportAudit.lean` 显式 `#check` 矩阵 `FullData.A : Matrix (Fin 149155) (Fin 92638) ℤ`，打印最终定理及电路/标量证明的公理。允许的集合只有：

```
propext
Classical.choice
Quot.sound
```

构建完成后，以实际阶段收据运行：

```powershell
& $uv @PY OUTPUT/SCRIPTS/audit_lean_build.py `
  --source OUTPUT/SOURCE_COMPLETE `
  --output OUTPUT/REPRO/FINAL_BUILD_AUDIT.json `
  OUTPUT/REPRO/179_STAGE1/run.jsonl `
  OUTPUT/REPRO/192_STAGE_DIRECT/run.jsonl `
  OUTPUT/REPRO/195_DIRECT_AUDIT_REPAIR/run.jsonl
```

额外语义检查使用独立的新输出根 `OUTPUT/BUILD_EXACT_FULL_193`，目标 `FullData.Exact`，收据为 `OUTPUT/REPRO/193_EXACT_FULL/run.jsonl`。它不改写或替代秩证明的构建链。完成后单独审计：

```powershell
& $uv @PY OUTPUT/SCRIPTS/audit_lean_build.py `
  --source OUTPUT/SOURCE_COMPLETE --semantic-only `
  --output OUTPUT/REPRO/FINAL_EXACT_AUDIT.json `
  OUTPUT/REPRO/193_EXACT_FULL/run.jsonl
```

不能仅凭独立 Python 检查宣称 `FullData.keep_exact` 成立；只有全部真实检查组编译并通过该审计才可这样报告。若以后把该定理导入最终秩导出模块，也可以在同一构建链审计时使用 `--require-exact-keep`。

审计器检查源码中的禁止捷径（排除注释和字符串）、每个实际执行模块的 meter 成功记录、继承链、精确 A 类型和允许的公理。普通 `decide` 只有在 Lean 内核归约成功且导出不引入其他公理时才计入通过。

## 最终 SHA-256 清单

只有在所有构建和验证进程结束后生成清单；在仍在增长的日志上生成的清单不是最终清单。

```powershell
& $uv @PY OUTPUT/SCRIPTS/make_manifest.py
& $uv @PY OUTPUT/SCRIPTS/verify_manifest.py --package . --sums `
  --archive ..\..\Elkies28LinearCertMaterials.tar.gz
```

`make_manifest.py` 再次核对冻结包内 26 个输入的 SHA、完整最终源码、生成器、独立校验器、日志和九个依赖的实际 Git HEAD/工作树状态。`verify_manifest.py` 独立重算每个记录的大小和 SHA，并检查路径安全、必需文件、工具链、锁文件和独立 `SHA256SUMS`。两者都不能替代 Lean 内核证明。

## G0/G2/G3/G4 的证据边界

- G0 的 8000 项基线已逐字节重建并实测编译；详细 meter 日志在 `OUTPUT/REPRO/15_G0-*`。
- G1 冻结 81841 项见证和 1295702 次比较独立通过；这不是 92618 秩证明。
- G2 最优已测试的纯原行见证为 83418，距目标 9200；已测试的列序失败不等于不存在更好列序。
- G3 的旧稀疏消元试验在填充上限处停止，最佳仅 71732；没有计算巨大稠密行列式。
- G4 的 200/2000/8000 均是从冻结原行抽取的样本，不是完整 A。8000 的递归深度和 heartbeat 失败保留在日志中。替代掩码扫描实际测量见 `OUTPUT/REPRO/33/35/37/39/45/114_*`。
- C++ 仅用于外部稀疏搜索、GF(2) 状态生成和独立回放。最终数学声明必须来自 Lean 导出，而不是这些程序打印的计数。
