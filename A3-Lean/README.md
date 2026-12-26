# A3 · 最小伸展三角剖分

**[中文简报](中文简报.md) · [自足证明稿](证明稿.md) · [Lean 主定理](Result.lean) · [本地验收](验收记录.md)**

[JoCG 猜想 7.3](https://doi.org/10.20382/jocg.v17i2a1)（[arXiv 猜想 8](https://arxiv.org/pdf/2502.18189#page=27)）的渐近等式不成立。正多边形最优伸展的上极限至多 1.4452，一般点集最坏值至少 1.44532592241。主证明已编译、导出并重放。

## 复算

在解压后的本目录打开 PowerShell。所有命令均可离线执行。已有结果随包提供。

**先检查数据。** 只需 Python 3.11 或以上的标准库。不要带 `-O`。这里的反查脚本可快速核对两侧证书、坐标、拓扑和矩形计价，通用数学引理见 Lean。

```powershell
python -B -X utf8 countercheck.py
```

**完整复算。** 运行以下一条命令。它会在本目录创建新的 `clean-*` 子目录，复制源码和证明数据，重生成并比对，编译、导出、检查闭包以及运行两个核验程序。成功末行以 `PASS clean-` 开头。

```powershell
python -B -X utf8 audit.py
```

依赖为 [Lean 4.38.0-rc1](lean-toolchain)、[固定的 Mathlib 和包版本](dependencies.json)，以及同工具链下的 leanexport.exe、leanchecker.exe、leanchecker-paranoid.exe。本机默认位置在 [build.py](build.py)。其他 Windows 机器设置 `A3_LEAN_BIN` 指向工具链 bin 目录，`A3_PACKAGES` 指向现成的 .lake/packages 目录。各包需有 .lake/build/lib/lean 缓存。构建使用 3 个并行编译槽，重放用 2 个，可分别设 `A3_JOBS=1` 和 `A3_REPLAY=1` 降低峰值。重生成比较逐字节进行，请保留包中行尾。工具链和第三方库未打包。

**只重放已导出的证明。** 本发布包提供源码和日志，请先运行 audit.py，再将示例中的 clean-br_urkh1 改为新生成的目录名。 下列命令使用本机工具链或上述环境变量。核对文件摘要与 [验收记录](验收记录.md) 后，无需重新编译。

```powershell
$bin = $env:A3_LEAN_BIN
if (-not $bin) { $bin = Join-Path $HOME '.elan/toolchains/leanprover--lean4---v4.38.0-rc1/bin' }
$proof = '.\clean-br_urkh1\proof.ndjson'
Get-FileHash -Algorithm SHA256 -LiteralPath $proof
& (Join-Path $bin 'leanchecker.exe') --from-export $proof
if ($LASTEXITCODE -ne 0) { throw 'leanchecker failed' }
& (Join-Path $bin 'leanchecker-paranoid.exe') --from-export $proof
if ($LASTEXITCODE -ne 0) { throw 'paranoid replay failed' }
```

**可选的证书发现重演。** 有 GNU g++ 及 libstdc++ 的 C++20 环境时，可运行 `python -B rediscover.py`。它会用 [旧删边记录](trace.txt) 和 [压缩程序](reduce.cpp) 复现势函数记录，逐词核对已有证书。此步骤不在信任链内，完整复算不需要 C++。

## 阅读索引

|入口|内容|
|---|---|
|[Base](Base.lean)、[Geometry](Geometry.lean)、[Metric](Metric.lean)|平面、极大性、行走、伸展、上确界及极值桥接|
|[LowCheck](LowCheck.lean)、[Lower](Lower.lean)|整数判据、势函数与必要边析取的可靠性|
|[genlow.py](genlow.py)|把 [点集](Z.csv) 和 [下界记录](witness.txt) 编成 Sites、Generic、Bits0–5、Exclusion|
|[Circle](Circle.lean)、[OrderChord](OrderChord.lean)、[Layout](Layout.lean)|圆参数、交错判据和取整保平面性|
|[triggen.py](triggen.py)、[Taylor](Taylor.lean)、[Price](Price.lean)|正弦截断、舍入及整数计费|
|[Travel](Travel.lean)、[Middle](Middle.lean)、[Short](Short.lean)|周界路径、扇形直连、标记移植及短弧|
|[Boxes](Boxes.lean)、[SoundBox](SoundBox.lean)|矩形树核查器及其正确性|
|[genup.py](genup.py)|由 [14 标记](cut1.json) 生成 Network、Cover0–5、Whole|
|[Upper](Upper.lean)、[Padding](Padding.lean)|对全点对完成上界／添加远点保持下界|
|[Result](Result.lean)|具体上下界、上极限分离、非收敛和任意趋于无穷的子列|

主结果是 `A3.refutation`。无条件不等式为 `limsup regularMDT atTop < worst`。更强的 `A3.asymptotic_separation` 把右侧换成 `liminf worstAt atTop`。`A3.conjecture73_false` 给出对极限读法的直接否定。主文件只依赖本包 Lean 源码和所列公共库。

[编译清单](clean-br_urkh1/manifest.json) 记录证明输入哈希，[audit.txt](clean-br_urkh1/audit.txt) 记录实际受检声明。打包时只保留必要文件、验收证据、辅助复算与说明，不含模型会话和试验文件。
