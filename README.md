# OEIS A402918 · Area of right-angle spirolaterals

[Illustrated proof in Chinese](A402918.pdf) · [Lean proof](Area.lean) · [Verification log](lean-check.txt) · [OEIS entry](https://oeis.org/A402918)

This project proves the two conjectures in revision 11 of OEIS A402918. It includes a Lean 4 formalization using only `Std`, a geometric proof, and a separate Python computation.

## What is being counted?

Start at the origin facing east. Walk lengths 1 through k in order, turning left by 90 degrees after each step. Repeat until position, heading and step-length phase all reset. Choose k as the n-th positive integer not divisible by four. A unit square counts once if the winding number about its center is nonzero.

For example, at k = 7 the walk winds once around 80 cells and twice around 16 others. The answer is 96.

## Result

Write $n=3m+r$ with $m\geq 0$ and $r\in\{1,2,3\}$. Then $k=4m+r$.

| Index | Area |
| --- | --- |
| $3m+1$ | $48m^2+8m+1$ |
| $3m+2$ | $28m^2+10m+2$ |
| $3m+3$ | $48m^2+40m+8$ |

The ordinary generating function is

$$
\sum_{n\ge 1}a(n)x^n=
\frac{x(1+2x+8x^2+54x^3+34x^4+72x^5+41x^6+20x^7+16x^8)}{(1-x^3)^3}.
$$

The proof replaces each group of four steps by a shorter path and the boundaries of two counterclockwise rectangles. All contributions have the same sign. The inner rectangles lie inside the union of a fixed number of outer rectangles, so only that union contributes to the cell count.

## Reproduce the checks

Run these commands from the directory containing `Area.lean` using [elan](https://github.com/leanprover/elan) and Python 3.11 or newer. Use `python3` if that is the name of your Python executable.

```sh
elan toolchain install leanprover/lean4:v4.36.0
lean --version
python verify_lean.py
python check_walk.py
```

The pinned toolchain is specified in [lean-toolchain](lean-toolchain). No Mathlib or third-party Python packages are needed.

- `verify_lean.py` compiles with warnings treated as errors, checks the axiom reports for nine named theorems, and replays the compiled module with `leanchecker`. It writes `lean-check.txt`. The expected final line is `Lean and leanchecker exited with code 0.`
- `check_walk.py` independently traces the walks for n = 1 through 240. It checks winding numbers, support, areas and generating function coefficients. For the published prefix, it compares the SHA-256 of the first 46 computed values, joined by commas with no spaces or trailing newline, with the digest of the [OEIS revision 11 data](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A402/A402918.seq). It writes `walk-check.json`.

## Formal scope

| Lean declarations in namespace `Spirolateral` | Statement |
| --- | --- |
| `rank`, `firstPeriod`, `loop1`, `loop2`, `loop3` | Indexing, first joint period of heading and lengths, and closure of the walk |
| `unwind`, `support1`, `support2`, `support3` | Rectangle decomposition and exact characterization of the cells counted |
| `outside`, `closedForm` | Vanishing outside the counting window and the three area formulas for all positive indices |
| `generatingFunction`, `allCoefficients` | The generating function identity coefficient by coefficient, including the zero tail |

Lean uses the signed crossing count of a rightward ray from each cell center. The paper invokes the standard connection to winding numbers. The generating function is verified after multiplying by its denominator, whose constant coefficient is 1.

## 中文说明

本项目给出 OEIS A402918 第 11 版中两条猜想的证明。请从[四页图解](A402918.pdf)或 [Lean 源码](Area.lean)开始阅读。全称结论由证明给出，前 240 项的计算用于交叉检查。在本目录运行上面的两条 Python 命令即可复核。

重排中文证明需要带有 ctex、Fandol 和 TikZ 的 XeLaTeX。图形源文件已包含在仓库中。

```sh
python examples.py
xelatex -interaction=nonstopmode -halt-on-error A402918.tex
xelatex -interaction=nonstopmode -halt-on-error A402918.tex
```

## Attribution and status

The [OEIS revision history](https://oeis.org/history?seq=A402918) credits Brooklyn Appling with the entry and the conjectured area formulas. Jason Yuen edited the generating function to its present form in revision 8. The proof, formalization and checks were developed with OpenAI Codex under human direction. Independent review is welcome. No claim of priority is made.
