# Reproducing the certificate checks

MercuryOM · [Overview](README.md) · [Proof](proof.md) · [Stronger bounds](extensions.md)

Work in the directory containing [replay.py](replay.py). Use Python 3.10 or later. The Python programs use the standard library and require no network access. Use the distributed bytes, including line endings, for the optional digest check.

~~~sh
python -I -B -S replay.py --check
python -I -B -S replay.py
~~~

The first command compares each listed file with [SHA256SUMS](SHA256SUMS), which omits itself. It checks consistency with this copy of the list. The second is the entire computational part of the short proof.

| Stage | Code and data | Expected result |
|---|---|---|
| Exclude all plane graphs at the threshold | [lower_check.py](lower_check.py), [Z.csv](input/Z.csv), [trace.txt](trace.txt) | 630 edges, 57,348 conflicts, 42,437 deletions, 456 splits, 457 terminal leaves, maximum split depth 128 |
| Cover the circle | [continuous.py](continuous.py), [cut1.json](input/cut1.json) | 14 marks, target 1445200 parts per million, 71 short and 386 route leaves, 366 splits |
| Compare thresholds | [replay.py](replay.py) | `PASS core certificate checks` |

For the short proof alone, the files in this table suffice. The replay compares rational constants in the transfer estimate. The order argument, interpolation inequalities and transfer itself require the written proof.

## Optional computations

~~~sh
python -I -B -S replay.py --extended
python -I -B -S replay.py --full
~~~

The first runs only the two 22-mark checks. The second runs the core and these checks, then compiles and executes the entire finite range. Use a writable copy for `--full`. It requires a little-endian platform with eight-byte Python `array('q')` entries and a `g++` compiler on the search path supporting C++17, signed 128-bit integers and OpenMP. The tested setup used Windows, Python 3.13.7 and MSYS2 UCRT64 GCC 16.2.0. The driver uses `-std=c++17 -O3 -fopenmp` and defaults to four workers unless `OMP_NUM_THREADS` is set. It creates a temporary directory here for the generated tables, executable and compiler scratch files and removes it on normal exit.

| Input | Target | Short leaves | Route leaves | Splits |
|---|---:|---:|---:|---:|
| [circle.json](input/circle.json), radius 0 | 1.445060 | 198 | 1,031 | 998 |
| [tail.json](input/tail.json), radius 7000 in units of $10^{-10}$ turns | 1.445100 | 198 | 486 | 453 |

The [preprocessor](finite_input.py) converts [layouts.txt](input/layouts.txt) and [exceptions-all.txt](input/exceptions-all.txt) and generates a rigorous sine table. Run it through the driver so that [finite.cpp](finite.cpp) consumes fresh files in the same temporary directory. The checker tests every size from 3 through 714285. Its expected final counts are 714,283 tested, 3,732 overrides, zero unresolved, 601,529,332 boxes, 133,202,199 triangle-test successes and 1,376,837 collapsed sectors. Look for `FULL PASS 14451/10000` followed by `PASS all certificate checks`. The continuous tolerance calculation covers all larger sizes.

## Controls and scope of this replay

~~~sh
python -I -B -S lower_check.py
python -I -B -S continuous.py
~~~

These optional direct invocations also test deliberately altered cases. Expected `REJECT` messages concern a truncated tree, a threshold raised by one unit of $10^{-24}$, an unsupported root contradiction, crossing spokes, a lower route target and a larger displacement charge. The finite checker likewise rejects a square target of 1.4 and the default layout without the replacement at size 15. Failure of a sufficient test alone cannot prove impossibility. Only a successful process exit with the expected positive checks counts as a replay.

All three continuous certificates, the supplied exclusion tree and the complete finite range were rerun for this draft. The finite counts above refer to the included triangle-based program. An earlier rectangle-based enumeration used a different subdivision and was not rerun for this draft. No earlier log is an input.
