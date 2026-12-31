# Disjoint partitions do not detect a triangle obstruction to volume

[Zenodo archive](https://doi.org/10.5281/zenodo.25834845)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

Another proof of the known affirmative answers to [Brändén–Huh, Question 4.9(1)–(4), pp. 873–874](https://annals.math.princeton.edu/wp-content/uploads/annals-v192-n3-p04-s.pdf#page=53). An integer Lorentzian sextic in four variables lies outside the closure of the union of projective volume polynomials over all algebraically closed fields. The [authors’ cubic](https://arxiv.org/pdf/1902.03719v8#page=47) fails a bipartition and the [Huh–Michałek–Wang–Xiao quartic](https://arxiv.org/pdf/2610.34562#page=29) fails a three-block partition. Here a block contraction certificate proves all partitions of six labelled nonnegative directions coefficientwise; an overlapping two-cover from their Theorem 1.2 excludes the form. Openness and unbounded ratios on independent products are additional results. No assertion about all coalesced multiset tests, minimum degree or priority.

[Brändén–Huh 问题 4.9(1)–(4)，第 873–874 页](https://annals.math.princeton.edu/wp-content/uploads/annals-v192-n3-p04-s.pdf#page=53)四个已知肯定答案的另一证明。同一个四元整系数 Lorentzian 六次式不在所有代数闭域上射影体积多项式之并的闭包内。[原作者三次式](https://arxiv.org/pdf/1902.03719v8#page=47)违反二分割，[Huh–Michałek–Wang–Xiao 四次式](https://arxiv.org/pdf/2610.34562#page=29)违反三块分割。本稿通过块合并逐系数证明所有六标签非负方向的分割检验成立，改以该文定理 1.2 的重叠二重覆盖排除体积实现。开集和独立乘积比值无界是附加结果。不声称通过合并重复标签后的全部多重集检验，不主张次数最小或方法首创。

## Verification

Lean 4.36.0 and precompiled Mathlib, 13 standard-axiom reports. Checked: index enumeration, positive support, 35 pivot tests, quadratic signs, nondecomposition of the three-block cover, normalization, closedness, exact gap, four exclusions conditional on the common cover inequality and the numerical power bound. Geometry, derivative interpretation, inertia, Lorentzian criterion, partition argument, openness and products are on paper. Standard-library Python checks all leading determinants and 262442 strict coefficient comparisons. Use a trusted package, Python 3.9+ and a preconfigured nonempty LEAN_PATH of trusted absolute dependency directories. Inspect the Lean version and path yourself. The source script refuses an empty path; the distributor wrapper prepends the package directory and can invoke lake env on an empty or unset path, potentially fetching dependencies. TeX is built separately.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Petter Brändén and June Huh · Lorentzian polynomials · Annals of Mathematics 192 (2020), 821–891 · Question 4.9, pp. 873–874](https://annals.math.princeton.edu/wp-content/uploads/annals-v192-n3-p04-s.pdf#page=53)
- [Brändén–Huh · journal record · DOI 10.4007/annals.2020.192.3.4](https://annals.math.princeton.edu/2020/192-3/p04)
- [Brändén–Huh · revised manuscript v8 · footnote 15, p. 47](https://arxiv.org/pdf/1902.03719v8#page=47)
- [June Huh, Mateusz Michałek, Botong Wang and Jian Xiao · Correlation inequalities for volume polynomials · Theorem 1.2 and Corollary 1.3](https://arxiv.org/pdf/2610.34562#page=4)
- [Huh–Michałek–Wang–Xiao · Examples 5.3–5.4](https://arxiv.org/pdf/2610.34562#page=29)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
