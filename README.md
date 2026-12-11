# Certified Symmetry Obstructions, Non-Modular Refutations, and Almost-Schur Local Rigidity near $S(6)$

[![Verify Proofs & Integrity](https://github.com/BurakYasayan/schur6-certificates/actions/workflows/verify.yml/badge.svg)](https://github.com/BurakYasayan/schur6-certificates/actions/workflows/verify.yml) [![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25084664.svg)](https://doi.org/10.5281/zenodo.25084664) [![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25086686.svg)](https://doi.org/10.5281/zenodo.25086686)
**Author:** Burak Yaşayan (`yasayanburak@gmail.com`) | **Software Archive (all versions):** [`10.5281/zenodo.25084663`](https://doi.org/10.5281/zenodo.25084663) | **Preprint PDF:** [`10.5281/zenodo.25086686`](https://zenodo.org/records/25086686)  
**Scope & Attribution Notice:** Published world lower bounds remain $S(6) \ge 538$ and $PS(6) \ge 538$ (Adam McKenna, Nov 2026, `doi:10.5281/zenodo.23937655`; following Chen–Zhu–Long, Oct 2026, `arXiv:2610.31362`). **This repository does not claim $S(6) \ge 539$ or $S(6) = 538$.** Instead, it provides machine-checked **LRAT (`cake_lpr`)** refutations, **Lean 4 (`v4.35.0-rc3`)** formalizations, **zero-DNA de novo $c=0$ witnesses** up to $N=532$, and **finite Almost-Schur ($c=1$) rigidity laws** across $N \in \{539, 540, 541\}$.

---

## Key Contributions

| Contribution | Verification Level | Key Quantitative Evidence | Location |
|---|---|---|---|
| **Twisted Multiplicative Symmetry WLOG Refutations ($N=539$)** | **`58` `cake_lpr` `[CERTIFIED_PROOF]`** + `26` solver-UNSAT | `57/57` (`70/70` branches) high/twisted spaces (`M ∈ [541..997]`) + CnC flagship `M=541, u=313, pi=5x1` (`1,485/1,485` cubes + `3` main + `10` sub-tautologies); `+26` PaInleSS/CnC solver-refuted spaces (`M571`, `M601`, `A1`, Wave B b6) | [`certificates/lrat_manifest.jsonl`](certificates/lrat_manifest.jsonl), [`certificates/proofs/`](certificates/proofs/) |
| **Non-Modular `--no-amo` CZL Frame-$g$ Refutations ($N=539$)** | **`9 / 9` (`100%`) `cake_lpr` `[CERTIFIED_PROOF]`** | Exhaustive refutations over $Q \in [151..157], d \in \{38,39,40\}$ with `98,088,602` LRAT conflicts | [`certificates/proofs/paket3_czl/`](certificates/proofs/paket3_czl/) |
| **Domain-Restricted & Mod-Prime Structural Collapses** | **`242 / 242` (`100%`) `cake_lpr` `[CERTIFIED_PROOF]`** | `60/60` `K2_3BLOCK`, `162/162` `L2_1BLOCK_UNION`, `10/10` `S2_MODP`, and `10/10` `S1_BRIDGE` refutations | [`certificates/proofs/paket1_showcase/`](certificates/proofs/paket1_showcase/) |
| **Finite Almost-Schur ($c=1$) Local Rigidity & `K`-Flip Bounds** | **`882` Exact SAT Basins** + **`5 / 5` `cake_lpr` Star Basins** | `9,605` unique $N=539$, `1,832` $N=540$, `759` $N=541$ (`100%` forced conflict $z \le 539$); exact `K_unsat <= 65` across all `882` basins (`5/5` certified up to $K=44$ in `cake_lpr`) | [`data/basin_exact_radius_unsat.jsonl`](data/basin_exact_radius_unsat.jsonl), [`data/almost_schur_checkpoints.tar.zst`](data/almost_schur_checkpoints.tar.zst) |
| **Lean 4 Pure-Kernel Formalizations (`0 sorry`, `0 native_decide`)** | **`11 / 11` `lake build` Passed** (`Lean v4.35.0-rc3`) | Formalizes `no_strict_palindrome_of_three_dvd_M`, `ps6_ne_539`, `ps6_ge_538` (`ev0001`), de novo `denovo_b1_532` & `denovo_b3_526`, and `S(1)>=1..S(6)>=538` | [`lean_cert/`](lean_cert/), [`lean_cert/AXIOMS_REPORT.txt`](lean_cert/AXIOMS_REPORT.txt) |
| **Zero-DNA De Novo $c=0$ Witnesses** | **Double-Verified (`verify.py` + `verify.c`) + Lean 4** | `43` independent de novo $c=0$ 6-colorings covering $N \in [520..532]$ without template seeding | [`witnesses/denovo_c0/`](witnesses/denovo_c0/) |

Total certified LRAT tally: **`1,814 / 1,814` (`100.0%`) planned jobs + `14` `march_cu` sub-tautologies + `224` sub-leaves = `2,052` latest `CERTIFIED` proofs** (`536,856,006` SAT conflicts verified by `CaDiCaL 3.1.0 --lrat=true --no-binary` + HOL4/CakeML `cake_lpr`, `rc = 0`, stored in `383` compressed artifacts totaling `51.92 MB`).

---

## Visual Summary (Generated Directly from Repository Data)

![LRAT Certification Summary](plots/lrat_certification_summary.svg)
![Almost-Schur K-Flip Rigidity](plots/kflip_basin_rigidity.svg)
![Almost-Schur Phase Collapse](plots/almost_schur_collapse.svg)

---

## One-Command Verification & Reproduction

### 1. Zero-Solver Local Verification (Python 3 + NumPy + `zstd` + C compiler)
Verifies `src/verify.c` compilation and unit tests (`x+y=z` and `2x=z`), all `24` canonical seeds, all `43` de novo $c=0$ witnesses, the complete `13,898`-coloring `data/almost_schur_checkpoints.tar.zst` landscape (`0` unexpected $N \ge 539, c=0$), all `2,052` manifest rows + `383` `.zst` `SHA-256` checksums, algebraic equivalence of all `1,485` Paket 4 cubes against the `3` archived tautologies, exhaustive $S_6$ centralizer orbits ($720$ permutations across `11` classes), and structural + witness-satisfaction checks across all `6/6` CNF encoders:

```bash
python3 scripts/verify_all_local.py
```

### 2. Full Formal Check (With `lrat-check` / `cake_lpr` + `Lean v4.35.0-rc3`)
Replays all **`245 / 245`** stored `.lrat.zst` certificates (`53` stored `.cnf.zst` + `.lrat.zst` pairs + `192` deterministically reconstructed Paket 1 CNFs with `cnf_sha256` equality checks) and builds `lean_cert/`:

```bash
bash scripts/reproduce_lrat.sh
```

Check file integrity manifest:

```bash
shasum -a 256 -c SHA256SUMS   # or sha256sum -c SHA256SUMS on Linux
```

*(Note: Larger uncompressed LRAT logs >500 KB are SHA-256 attested in `certificates/lrat_manifest.jsonl` to respect GitHub repository size limits; run `bash scripts/reproduce_lrat.sh --regen-missing` with `cadical` and `cake_lpr`/`march_cu` to regenerate every large proof from scratch.)*

---

## Repository Structure

```text
├── README.md                              # Project overview & verification guide
├── CITATION.cff / LICENSE                 # Attribution & MIT / CC-BY-4.0 dual license
├── SHA256SUMS                             # Cryptographic manifest checksums
├── .github/workflows/verify.yml           # Automated Linux CI (Integrity + 245 LRAT replay + Lean 4 build)
├── lean_cert/                             # Standalone Lean 4 (v4.35.0-rc3) pure-kernel proofs (0 sorry)
├── certificates/                          # ENCODER_AUDIT.md, lrat_manifest.jsonl, 383 .zst proof blobs
├── data/                                  # Compressed 14,352-file checkpoints archive, 882 basins, 6 campaign inputs
├── witnesses/denovo_c0/                   # 43 double-verified Zero-DNA c=0 colorings (N=520..532)
├── seeds/                                 # 24 canonical S(4..6) seeds + ev0001 strict palindrome
├── src/                                   # Double verifiers (verify.py, verify.c), 6 CNF encoders, C++20 engines
├── scripts/                               # verify_all_local.py, reproduce_lrat.sh, LRAT runners, generate_plots.py
├── plots/                                 # Deterministic SVG figures generated by scripts/generate_plots.py
├── docs/                                  # Detailed findings & 2026-12-11 literature novelty audit
└── paper/main.tex                         # arXiv-ready LaTeX preprint source
```

---

## Detailed Reports & Citation

- Full theorem catalog & experimental audit: [`docs/THEOREMS_AND_FINDINGS.md`](docs/THEOREMS_AND_FINDINGS.md)
- Literature demarcation & reproducibility notes: [`docs/LITERATURE_AND_NOVELTY_AUDIT.md`](docs/LITERATURE_AND_NOVELTY_AUDIT.md)
- Preprint source: [`paper/main.tex`](paper/main.tex) — **Published Open-Access PDF (Zenodo):** [`10.5281/zenodo.25086686`](https://doi.org/10.5281/zenodo.25086686) (Concept DOI: [`10.5281/zenodo.25086685`](https://doi.org/10.5281/zenodo.25086685))

If you build upon these formal proofs, LRAT certificates, or Almost-Schur datasets, please cite using [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{yasayan2026schur6cert,
  author       = {Ya\c{s}ayan, Burak},
  title        = {Certified Symmetry Obstructions, Non-Modular Refutations, and Almost-Schur Local Rigidity near S(6)},
  year         = {2026},
  month        = {dec},
  publisher    = {Zenodo},
  version      = {v1.0.0},
  doi          = {10.5281/zenodo.25084664},
  url          = {https://doi.org/10.5281/zenodo.25084664}
}
```
