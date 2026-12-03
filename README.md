<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Discrete Symplectic Phase-Space Rigidity (`0TH-2026-020`, v2.0.0)

[![License: Apache-2.0](https://img.shields.io/badge/Code_License-Apache--2.0-blue.svg)](LICENSE)
[![License: CC BY 4.0](https://img.shields.io/badge/Paper_License-CC--BY--4.0-lightgrey.svg)](LICENSE-DOCS)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0_zero--Mathlib-4C1D95.svg)](lean/)
[![CI](https://github.com/0thernes/quantum-phasespace-rigidity/actions/workflows/ci.yml/badge.svg)](https://github.com/0thernes/quantum-phasespace-rigidity/actions/workflows/ci.yml)
[![Observatory](https://img.shields.io/badge/Web-Observatory_%26_Blueprint-0072B2.svg)](https://0thernes.github.io/quantum-phasespace-rigidity/)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24618587.svg)](https://doi.org/10.5281/zenodo.24618587)
[![Project Status: Active](https://www.repostatus.org/badges/latest/active.svg)](https://www.repostatus.org/#active)

**Author:** [Alexander Stephen Donahue](https://orcid.org/0009-0006-8168-9648) (`ORCID 0009-0006-8168-9648`)
**Affiliation:** Independent Researcher, Spokane, WA, USA
**Archive ID:** `0TH-2026-020` · **Version:** `v2.0.0` · **Zenodo DOI:** [10.5281/zenodo.24618587](https://doi.org/10.5281/zenodo.24618587) (v2026-11-28: [10.5281/zenodo.24618588](https://doi.org/10.5281/zenodo.24618588)) · **Maintenance status:** Active · **Master Archive:** [0thernes/0thernes-research-archive](https://github.com/0thernes/0thernes-research-archive)

![Discrete Symplectic Phase-Space Rigidity Overview](docs/media/social-preview.png)

> **Three chained studies in discrete symplectic phase-space geometry** — addressing open questions from 2025–2026 quantum information literature ([arXiv:2603.18193](https://arxiv.org/abs/2603.18193), [arXiv:2608.29201](https://arxiv.org/abs/2608.29201), [arXiv:2607.12933](https://arxiv.org/abs/2607.12933), [arXiv:2602.22336](https://arxiv.org/abs/2602.22336), [arXiv:2512.16777](https://arxiv.org/abs/2512.16777)) with a **zero-Mathlib Lean 4.35.0 formalization** (Palomar Comparator + `leanchecker-paranoid` + 311-declaration whole-module `Lean.collectAxioms` sweep in CI), **seven independent polyglot verification engines** (unified `REQUIRE_ALL_ENGINES=1` differential CI across Rust, Zig, C++20, ISO C11 + x86-64 NASM Assembly + vendored MIT Moonlab/QGTL/QRNG, Eshkol Dual-Number AD, and Python 3.12 exact arithmetic), **12/12 (100%) surgical mutation testing**, and a journal-grade **AMS-LaTeX white paper**.

---

## Core Results at a Glance (`lean/PalomarChallenge.lean` vs. Paper & Polyglot Scope)

Each row distinguishes what is **directly checked by Lean/Comparator** from **separate paper-level or polyglot results** (`paper/main.tex` and native engines; see [`docs/statement-fidelity.md`](docs/statement-fidelity.md) for the exact theorem-by-theorem map):

| Pillar | Literature Context | Comparator-Checked Lean Targets (`lean/PalomarChallenge.lean`) | Separate Paper / External-Engine Conclusions |
| :--- | :--- | :--- | :--- |
| **Pillar I** (`T1a`–`T1e`) | Cyclic even-$d$ stabilizer $\mathrm{AME}(N, 2\ell)$ existence ([Wójcik et al. 2026](https://arxiv.org/abs/2603.18193)) | Radical-CRT lifts (`T1a`), universal unimodular graph lifts $K_2, K_3, C_5, \mathrm{Prism}_6, W_5$ for all $d \ge 2$ (`T1b`), universal Pless bounds (`T1c`), binary commuting-weight additivity, Rains shadow contradictions at $N \in \{4,7,9,11\}$ and $0/64$ binary $N=4$ graphs (`T1d`), and (`T1e`) a bounded-sum natural-number arithmetic lemma (with no torsion group, code, or rank defined in Lean), additive $\mathbb{F}_4$-MDS impossibilities ($A_6 = -21$ at $N=7$, odd $N \ge 9$), even-$d$ canonical graph non-existence at $N=4$, and an explicit $\mathbb{Z}_4$-vs.-$\mathbb{F}_4$ separation at $(4,4)$ | Torsion Singleton rank consequence (applying `T1e`'s arithmetic lemma) and the complete cyclic $\mathbb{Z}_{2\ell}$-stabilizer classification (exists **iff $N \in \{2,3,5,6\}$**) are **separate paper-level arguments** (`paper/main.tex`) combining `T1a`–`T1e` with external finite-abelian $2$-Sylow and Hilbert-space bridges |
| **Pillar II** (`T2a`–`T2d`) | Maximal-cardinality $t$-$\mathrm{RQLS}(v)$ ([Zhang & Cao 2026](https://arxiv.org/abs/2608.29201)) adapting [Ball & Simoens (2026)](https://arxiv.org/abs/2607.12933) | Abstract `TraceFieldSpec` non-constancy lemma (`T2a` — no quantification over odd primes, Megyesi construction, or RQLS cardinality inside `T2aStmt`); finite-field bijection & trace-nonconstancy certificates at orders $9, 11, 13$, and char-2 order $16$ (`T2b`, orders $11$ and $13$ adapting Ball–Simoens after row negation); **purely abstract combinatorial product theorems** on `ResolvableQLSSpec` and `ClassicalMOLSRes` (`T2c`, where `ortho`/`nonCollinear` are abstract index relations without constructed Hilbert-space inner products); and exhaustive proof that every orthomorphism of $\mathbb{F}_8$ fixing $0$ is $\mathbb{F}_2$-linear (`T2d`) | Odd-prime Megyesi $\frac{p-5}{2}$-$\mathrm{RQLS}(p)$ family and RQLS cardinality conclusions (beyond `T2a`), complex quantum-state RQLS realization of orders $9, 11, 13, 16$ (`T2b`, cross-checked over $198{,}820$ zero-float $\mathbb{Z}[\zeta_p]$ pairs in C++20), and quantum-state instantiation of composite `3-RQLS(143)` / `3-RQLS(55)` products (beyond abstract `T2c`) are proved separately in `paper/main.tex` |
| **Pillar III** (`T3a`–`T3d`) | $\mathrm{ASTAB}$ vs. $\mathrm{AWP}$ vs. $\mathrm{ASEP}$ & stabilizer inball bounds ([Zurel & Davis 2026](https://arxiv.org/abs/2602.22336); [Liu et al. 2025](https://arxiv.org/abs/2512.16777)) | **Conditional ordered-integer tuple quadratic inequalities** in $\mathbb{Z}[\sqrt{3}]$ and $\mathbb{Z}[\sqrt{5}]$ plus strict comparison inequalities (`T3b` — Comparator does not define $\mathrm{ASTAB}$, establish that $\mathrm{ASTAB}$ points satisfy those tuple hypotheses, or prove extremal-vertex attainment); **integer-coefficient degree-2 RLT+SOS lower bound** $M \ge 4^n - 1$ for certificates whose identity holds over integer inputs (`T3d`, restricted to `Int`-valued coefficients and inputs, not arbitrary real-coefficient certificates); plus elementary targets `T3a` and `T3c` (excluded from `lean/palomar_comparator.json`) | Application of `T3b`'s conditional spectral inequalities to $\mathrm{ASTAB}_{2,2}$ and $\mathrm{ASTAB}_{1,3}$ via Zurel–Davis facets and attainment of the exact circumradius identities $R^2(\mathrm{ASTAB}_{2,2}) = \frac{3(13+4\sqrt{3})}{484}$ and $R^2(\mathrm{ASTAB}_{1,3}) = \frac{7-3\sqrt{5}}{6}$ by explicit extremal vertices are established separately outside `T3bStmt` (`paper/main.tex` and `QPRigidity/MagicGeometry.lean`); Rust/Eshkol cross-checks and physical $\Lambda_n$ overlap verification (`min_ip = -1`) are external |
| **QGTL & QRNG** | Differential geometry & hardware-grade witness verification | None (outside Lean) | Provost–Vallee Fubini–Study metric & Berry curvature on Entangled-$\mathrm{ASTAB}$ manifold (`err 1.72e-11` C11 vs. `0.00` Eshkol AD, tagged `numerical_approximation`) & $3$-$\mathrm{RQLS}(11)$ phase torus; Moonlab NIST SP 800-90B + SHA3-256 audited QRNG $\Lambda_2$ witness sampling |

At orders 11 and 13 the prime-field arrays in `T2b` adapt and agree, after row negation, with the earlier Megyesi construction of Ball and Simoens ([arXiv:2607.12933, Example 15 and surrounding construction](https://arxiv.org/html/2607.12933v2#Thmtheorem15)); here those arrays receive kernel-checked finite-field certificates alongside new Lean theorems for orders 9 and char-2 order 16, $\mathbb{F}_8$ orthomorphism linearity, abstract combinatorial products, Pillar I obstructions, and Pillar III spectral/RLT+SOS bounds.

![Pillar III ASTAB Circumradii and Symplectic Marginal Descent](docs/site/assets/fig3_astab_magic_geometry.png)

> **Honest Epistemic Scope (`0/1,900` Mega-Atlas V2):** This repository solves **zero** classical grand open problems from the 0thernes Mega-Atlas V2 (see [docs/MEGA_ATLAS_CROSSCHECK.md](docs/MEGA_ATLAS_CROSSCHECK.md) and [CLAIMS.md](CLAIMS.md)). Non-stabilizer even-$d$ $\mathrm{AME}$ states (e.g., $\mathrm{AME}(4,6)$), Zhang–Cao's 17 sporadic $1$-$\mathrm{RQLS}(v)$ orders (starting at $v=10$), and Zurel–Davis Conjectures 1–2 for $n \ge 3$ qubits remain explicitly `[OPEN]`.

---

## Machine-Checked Lean 4.35.0 Axiom Audit (Verbatim)

Every formal theorem in [`lean/PalomarSolution.lean`](lean/PalomarSolution.lean), [`lean/QPRigidity/NonVacuity.lean`](lean/QPRigidity/NonVacuity.lean), and [`lean/QPRigidity/AdversarialTests.lean`](lean/QPRigidity/AdversarialTests.lean) compiles with `warningAsError = true`, uses **zero Mathlib**, **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and passes both `VerifyAxioms.lean` and the 311-declaration whole-module `Lean.collectAxioms` sweep (`lean/SweepAllAxioms.lean`) strictly within `[propext, Classical.choice, Quot.sound]`.

Verbatim output of `lake env lean VerifyAxioms.lean` ([`results/lean_axioms.txt`](results/lean_axioms.txt)), enforced automatically in CI by [`scripts/check_readme_axioms.py`](scripts/check_readme_axioms.py):

```text
'QPRigidity.Palomar.prove_t1a' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.Palomar.prove_t1b' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.Palomar.prove_t1c' depends on axioms: [propext, Quot.sound]
'QPRigidity.Palomar.prove_t1d' depends on axioms: [propext, Quot.sound]
'QPRigidity.Palomar.prove_t1e' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.Palomar.prove_t2a' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.Palomar.prove_t2b' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.Palomar.prove_t2c' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.Palomar.prove_t2d' depends on axioms: [propext, Quot.sound]
'QPRigidity.Palomar.prove_t3a' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.Palomar.prove_t3b' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.Palomar.prove_t3c' depends on axioms: [propext, Quot.sound]
'QPRigidity.Palomar.prove_t3d' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.Palomar.prove_all_rigidity_theorems' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.NonVacuity.nonvacuity_pillar1_ame' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.NonVacuity.nonvacuity_pillar2_rqls_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.NonVacuity.nonvacuity_pillar3_magic' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.AdversarialTests.refute_path5_ame' depends on axioms: [propext, Quot.sound]
'QPRigidity.AdversarialTests.refute_pless_even_n8_p2' depends on axioms: [propext, Quot.sound]
'QPRigidity.AdversarialTests.refute_pless_odd_n13_p2' depends on axioms: [propext, Quot.sound]
'QPRigidity.AdversarialTests.refute_f8_swap67_direction' depends on axioms: [propext, Quot.sound]
'QPRigidity.AdversarialTests.refute_deg2_rlt_conjecture2_n2' depends on axioms: [propext, Classical.choice, Quot.sound]
'QPRigidity.AdversarialTests.refute_2qubit_astab_in_gb_ball' does not depend on any axioms
```

---

## Seven-Engine Polyglot Verification Stack

| Engine | Directory | Exact Verification Scope |
| :--- | :--- | :--- |
| **1. Lean 4.35.0** (zero Mathlib) | [`lean/`](lean/) | All 13 pillar theorems (`T1a`–`T3d`, 11 selected in `lean/palomar_comparator.json`), 3 non-vacuity witnesses, 6 adversarial refutations, 311-declaration `SweepAllAxioms.lean`, `leanchecker-paranoid`, `lake check --paranoid`, and `lake comparator --paranoid` in GitHub Actions CI |
| **2. Rust 1.94** (`#![forbid(unsafe_code)]`) | [`rust/`](rust/) | Exact rational 60-facet $\Lambda_2$ check, **all 1,770 facet pairs** (`min_ip = -1`), **all 240 CNC $m=1$ vertices** ($C_2 = 2$), **all 336 $n=3$ 4D symplectic subspaces** ($r = 80$), 512-case Deg-2 RLT sweep, Rains shadows $N=2..14$ |
| **3. Zig 0.17** (`comptime` + runtime) | [`zig/`](zig/) | Compile-time verified Megyesi $t$-$\mathrm{RQLS}$ ($q \in \{7,9,11,13,16,17,19\}$) + exhaustive 5,040 $\mathbb{F}_8$ & $\mathbb{F}_7$ sweeps |
| **4. C++20** (zero-float $\mathbb{Z}[\zeta_p]$) | [`cpp/`](cpp/) | Exact cyclotomic-ring inner products over $198{,}820$ state pairs across $2$-$\mathrm{RQLS}(9)$, $3$-$\mathrm{RQLS}(11)$, $4$-$\mathrm{RQLS}(13)$, $3$-$\mathrm{RQLS}(16)$, $6$-$\mathrm{RQLS}(17)$ |
| **5. ISO C11 + x86-64 NASM + Moonlab + QGTL + QRNG** | [`c/`](c/), [`asm/`](asm/) | Portable Win64/SysV NASM POPCNT/BSF symplectic kernel (`n <= 24` bounds-guarded, $100{,}000$ fuzz checks), $\mathrm{Prism}_6$/$W_5$ unimodularity, exact $N=4$ ($0$) & $N=5$ ($132$) graph counts, QGTL metric/Berry curvature, NIST SP 800-90B + SHA3-256 QRNG |
| **6. Eshkol Forward-Mode Dual-Number AD** | [`eshkol/`](eshkol/) | Scheme/Lisp dual-number KKT gradients for $R^2(\mathrm{ASTAB}_{2,2})$, $R^2(\mathrm{ASTAB}_{1,3})$, and QGTL $g_{\phi\phi}'(\theta)$ to machine precision ($\le 2.8\times 10^{-17}$, tagged `numerical_approximation`) |
| **7. Python 3.12 Exact Oracle** | [`src/`](src/), [`tests/`](tests/) | Exact `Fraction` + 80-digit `Decimal` oracle, Hypothesis properties, unified `REQUIRE_ALL_ENGINES=1` 7-engine differential tests, Draft 2020-12 `repo.yaml` validation, 12/12 (100%) surgical mutation testing |

---

## Quickstart & One-Command Replication

See [`REPLICATION.md`](REPLICATION.md) and [`docs/configuration.md`](docs/configuration.md) for full cross-platform prerequisites and environment variables.

```bash
# 1. Verify zero-Mathlib Lean 4.35.0 suite + paranoid kernel checker + 311-decl axiom sweep
cd lean && lake build && lake build PalomarChallenge \
  && lake env leanchecker-paranoid --fresh PalomarSolution \
  && lake env lean VerifyAxioms.lean && lake env lean SweepAllAxioms.lean && cd ..

# 2. Build & run all 5 native/AD engines, REQUIRE_ALL_ENGINES=1 pytest + Hypothesis,
#    12/12 mutation suite, ruff, mypy, and export data/certificates.json
python scripts/verify_all.py

# 3. Verify README axiom lock, live arXiv/Crossref citations, timestamps, and Build Standard v1.2.0
python scripts/check_readme_axioms.py
python scripts/check_citations.py
python scripts/stamp_timestamps.py --verify
python scripts/hardening_audit.py
bash scripts/audit-repo.sh
```

## Usage Examples

```python
from fractions import Fraction

from qp_rigidity import (
    exact_astab_circumradii,
    exact_cyclic_ame_dichotomy,
    exact_megyesi_rqls_prime,
    exact_symplectic_marginal_bound,
)

# Pillar I: Complete cyclic Z_{2l}-stabilizer AME(N, 2l) dichotomy
assert [n for n in range(2, 13) if exact_cyclic_ame_dichotomy(n, 4)] == [2, 3, 5, 6]

# Pillar II: Maximal-cardinality 3-RQLS(11) with 121 pairwise non-collinear states
r11 = exact_megyesi_rqls_prime(11)
assert r11["t"] == 3 and r11["directions"] == [7, 8, 10]

# Pillar III: Exact 80-digit ASTAB circumradii & unconditional 15/7x inball gain
assert exact_astab_circumradii(80)["r2_2qubit_gt_gb"] is True
assert exact_symplectic_marginal_bound(5)["inball_ratio"] == Fraction(15, 7)
```

See [`examples/quickstart_demo.py`](examples/quickstart_demo.py) for a runnable end-to-end demonstration.

---

## White Paper, Figures, and Interactive Observatory

- **Frozen PDF:** [`dist/Donahue_2026_quantum_phasespace_rigidity.pdf`](dist/Donahue_2026_quantum_phasespace_rigidity.pdf)
- **Clean-Room arXiv Source Tarball:** [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz)
- **AMS-LaTeX Source & Vector Figures:** [`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib), [`paper/figures/`](paper/figures/)
- **Interactive Web Observatory & Lean Blueprint DAG:** [https://0thernes.github.io/quantum-phasespace-rigidity/](https://0thernes.github.io/quantum-phasespace-rigidity/) ([`docs/site/`](docs/site/))
- **Claims Ledger & Statement-Fidelity Audit:** [`CLAIMS.md`](CLAIMS.md) · [`docs/statement-fidelity.md`](docs/statement-fidelity.md)
- **3 × 1,000-Check Zero-Padding Hardening Audit & Index:** [`HARDENING_LOG.md`](HARDENING_LOG.md) · [`HARDENING_INDEX.md`](HARDENING_INDEX.md)
- **Cryptographic Manifests & Timestamps:** [`MANIFEST.sha256`](MANIFEST.sha256) · [`SHA256SUMS`](SHA256SUMS) · [`timestamps/`](timestamps/)

---

## Citation & Licensing

- **Code** (`lean/`, `rust/`, `zig/`, `cpp/`, `c/`, `asm/`, `eshkol/`, `src/`, `scripts/`, `tests/`): [Apache-2.0](LICENSE)
- **Papers, Documentation, Figures, Data** (`paper/`, `docs/`, `dist/`, `data/`, `*.md`): [CC-BY-4.0](LICENSE-DOCS)
- **Vendored Third-Party Code** (`c/third_party/moonlab/`): [MIT](c/third_party/moonlab/LICENSE-MOONLAB) (see [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md))

Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff).
