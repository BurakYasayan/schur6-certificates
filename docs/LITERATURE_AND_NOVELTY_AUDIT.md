# Literature Cross-Check, Novelty Audit & Attribution Guide

- **Verification Date:** `2026-12-11`
- **Status:** Active record search paused; all existing theorems, SAT/LRAT refutations, witnesses, and Lean 4 formalizations cross-checked against public literature.

---

## 1. Published Literature Baseline (Verified Online on 2026-12-11)

Online searches across arXiv, Zenodo, GitHub, OEIS, and community SAT benchmark repositories confirm the following **prior published state of the art**:

1. **Standard Schur Number $S(6)$:**
   - **Historical:** Fredricksen & Sweet (2000) proved $S(6) \ge 536$ via symmetric palindromic colorings.
   - **CZL (Oct 2026, `arXiv:2610.31362`):** Chen, Zhu, & Long raised the lower bound to **`S(6) >= 537`** using structured modular/frame encodings.
   - **McKenna / `schur-538` (Nov 2026):** Adam McKenna (`Zenodo 10.5281/zenodo.23937655`, `schur-538`, `leapsinbounds.org`, `opendiscovery.app`) constructed asymmetric and modular witnesses proving **`S(6) >= 538`** (incl. `s6_538`, `evolve538` `714` distinct $M=539$ words).
   - **Published Open Status on `2026-12-11`:** **`S(6) >= 538` remains the world lower bound.** Neither `S(6) >= 539` nor the exact equality `S(6) = 538` has been published online.
2. **Weak / Modular / Palindromic Schur Numbers:**
   - Palindromic Schur numbers $S_{\text{pd}}(k)$ and modular Schur numbers $S_{\text{mod}}(k)$ are established in Fredricksen & Sweet (2000), Eliahou et al., Heule (2018, noting *"For all known values $S(k) = S_{\text{mod}}(k) = S_{\text{pd}}(k)$"*), and CZL (2026).
   - In `evolve538` (`Schur-Number-6`), palindromic `M = 539` words up to `N = 538` were already discovered (`1,021` words total, `714` at $M=539$, including `ev0001`).
   - **Arithmetic $3 \mid M$ parity obstruction:** Elementary fact noted qualitatively in symmetric construction discussions; however, **no prior Lean 4 formalization** of `ps6_ne_539` ($3 \mid 540 \implies 180+180=360$) or `ps6_ge_538` was found online (`schur-538` formalized standard $S(6) \ge 538$ in Lean 4 without palindromic `ps6_ne_539` or our de novo witnesses).
3. **Almost-Schur / Minimum Monochromatic Triples $c_k(n)$:**
   - Prior work (Robertson & Zeilberger 1998, Schoen 1999, Datskovsky 2003) established the exact asymptotic minimum number of monochromatic Schur triples for $k = 2$ colors ($n^2/22 + O(n)$).
   - **No prior published literature** was found covering finite **$k = 6$ Almost-Schur (`c = 1`) local rigidity** at $N \in \{539, 540, 541\}$, bounded Hamming `K`-flip UNSAT radii around $c=1$ basins, or non-palindromic / shifted-axis structural traps near $N = 539$.

---

## 2. Novelty Demarcation Matrix (What Belongs to Prior Art vs. This Work)

| Item in `schur6` | Prior Published Art? | Verified Evidence in `schur6` | Scientific & Priority Classification |
|---|---|---|---|
| Standard **`S(6) >= 538`** & **`PS(6) >= 538`** witness values | **Yes** (`McKenna Nov 2026`, `evolve538`, `CZL Oct 2026`) | Stored verbatim under `seeds/refs/` & `seeds/`; independently verified by `verify.py`, C `verify.c`, and Lean 4 | **Prior Literature Baseline** *(credit McKenna / CZL / Fredricksen–Sweet)* |
| **Lean 4 kernel proofs `ps6_ne_539`, `no_strict_palindrome_of_three_dvd_M`, `ps6_ge_538`, `denovo_b1_532`, `denovo_b3_526`** | **No prior Lean 4 formalization found** | `lean_cert/` (`0 sorry`, `0 native_decide`; `[propext, Quot.sound]` for `ps6_ne_539`; `[propext, Classical.choice, Quot.sound]` for witnesses; compiled cleanly on cloud `Lean v4.35.0-rc3`, `AXIOMS_REPORT.txt`) | **Novel Lean 4 Formalization Contribution** *(note: `3 \| M` arithmetic idea is elementary, its machine-checked Lean 4 proof and de novo witness formalizations are original)* |
| **84 Twisted Multiplicative WLOG UNSAT Theorems (`M ∈ [541..997]`)** | **No** (`evolve538` explicitly described partial twisted runs as *"partial and prove nothing"*) | `57/57` (`70/70` branches) Paket 2 + `M541 u=313 5x1` Paket 4 (`1,485` cubes + `3` main tautologies + `10` sub-tautologies) = **`58` `cake_lpr` `[CERTIFIED_PROOF]`** + `26` solver-only `UNSAT` | **Verified Novel Theorem Package** *(world-first complete LRAT/CakeML-checked twisted WLOG refutations at `N=539`)* |
| **9 Non-Modular `--no-amo` CZL Frame-$g$ UNSAT Theorems (`Q ∈ [151..157]`) + `222` `K2/L2` Collapsed Subspaces** | **No** (CZL Oct 2026 studied modular frame patterns only) | **`9/9` Paket 3 `cake_lpr` `rc=0`** (`98.09M` LRAT conflicts) + `60/60` `K2_3BLOCK` & `162/162` `L2_1BLOCK_UNION` `UNSAT` in Paket 1 (`cake_lpr` `rc=0`) | **Verified Novel Theorem Package** |
| **242 Paket 1 Domain/Mod-Prime Refutations (`S1_BRIDGE`, `S2_MODP`, `K2`, `L2`)** | **No** | **`242/242` `cake_lpr` `rc=0`** in `certificates/lrat_manifest.jsonl`, including `2p vs 3p` (`p ∈ {7,11,13,17,19}`) and `0 ∈ F` modular separation | **Verified Novel Theorem Package** |
| **Finite `k=6, N=539..541` Almost-Schur (`c=1`) Rigidity & `K`-Flip Bounds (`882` basins, `5/5` LRAT star basins)** | **No** | `9,605` unique `N=539 c=1`, `1,832` `N=540 c=1` (`100% z<=539`), `759` `N=541 c=1` (`100% z<=539`), `882` unique basins exact `K_unsat <= 65` (`logs/phase4m`+`4n`), `5/5` `K <= 42` **`cake_lpr` `rc=0`**, plus `M=640` false-low-pal trap (`3,067/8,267` legacy) | **Verified Novel Empirical & Certified Package** |
| **43 Zero-DNA De Novo `c=0` Witnesses up to `N = 532`** | **No prior de novo zero-DNA `c=0` corpus of these specific colorings** | `43` double-verified `dn_*_c0_*.txt` files (`max N = 532`), zero overlap with `seeds/` templates, `N=532` & `N=526` Lean 4 certified | **Novel Computational Artifact Corpus** |

---

## 3. Reproducibility & Honest Verification Caveats (`2026-12-11`)

1. **Reproduced Locally on macOS (Zero External SAT/LRAT Solvers):**
   - Verified locally from [the repository root](../README.md) (`python3 scripts/verify_all_local.py` & `python3 scripts/verify_encoders.py --structural-only`):
     - Compiles `../src/verify.c` cleanly (`clang -O3 -Wall -Wextra -Werror`) and passes `../src/test_verifiers.py` (`x+y=z` and `2x=z`).
     - Independently double-checks all `24` `../seeds/s{4,5,6}_*.{txt,json}` files and all `43` De Novo `../witnesses/denovo_c0/dn_*_c0_*.txt` files (`0` conflicts, `max_N=532`).
     - Verifies the full `13,898`-file `../data/almost_schur_checkpoints.tar.zst` landscape (`0` unexpected `N>=539 c=0`, exact `N=539/540/541` `c=1/c=2` counts and `100% z<=539` collapse).
     - Verifies all `2,103` manifest rows (`2,052` latest `CERTIFIED`: `1,814` base + `14` subtautologies + `224` subleaves, all `cake_lpr rc=0`), runs `zstd -t` + streaming `zstd -dc` SHA-256 on all `383` compressed proof files (`135` manifest `.cnf.zst` + `245` `.lrat.zst` + `3` Paket 4a base/cubes = `383`), and algebraically checks all `1,485` Paket 4 cubes (`733 + 752`) against the `3` tautology CNFs.
     - Exhaustively validates WLOG centralizer orbits $C_{S_6}(\pi)$ over all `720` elements of $S_6$ across all `11` classes `S6_CLASSES` and validates structural + witness-satisfaction across all `6/6` CNF encoders.
2. **External Verification Scope & Local Mac Limitations:**
   - **LRAT Proof Binary Replay (`cake_lpr` / `lrat-check`):** Because neither `cake_lpr` nor `cadical` is installed in this Mac environment (and proofs `>500 KB` uncompressed were SHA-256 logged rather than stored to fit `<75 MB`), live binary LRAT replay requires running `bash scripts/reproduce_lrat.sh` (or `--regen-missing` with `cadical` + `cake_lpr`) on a Linux/macOS host with those binaries installed. Notice that for Paket 4a (`M=541 u=313 5x1`), `245` small `.cnf.zst`+`.lrat.zst` pairs including tautologies are stored locally inside `certificates/proofs/`.
   - **Lean 4 Local Build:** `lean_cert/lean-toolchain` pins `leanprover/lean4:v4.35.0-rc3` (matching both our cloud build that sealed `lean_cert/AXIOMS_REPORT.txt` and `seeds/refs/schur-538/lean/lean-toolchain`). Testing against this Mac's installed `Lean 4.33.1` failed solely at `SchurCore.lean:126` (`Nat.eq_of_beq_eq_true` type signature change in `v4.35`), and `elan toolchain install` was blocked locally by sandbox SSL (`curl: (60)`). Run `(cd lean_cert && lake build)` once `v4.35.0-rc3` is installed outside the SSL-restricted sandbox.

---

## 4. What Establishes Formal Priority & Attribution (`Next Actions for Author`)

If you decide to publish these findings cleanly as an independent contribution (even with the $S(6) \ge 539$ search paused), the mathematical/CS community recognizes priority via **cryptographically anchored, citable public artifacts**:

1. **Citation & License Metadata:** Add `CITATION.cff` (real author name, ORCID, preferred citation title), `LICENSE` (`MIT` or `Apache-2.0` for `src/`, `scripts/`, `lean_cert/`; `CC-BY-4.0` for theorems/data), and a top-level English/bilingual `README.md`.
2. **Clean GitHub Repository + Zenodo Archive (Minted DOI):** Push a clean repository (excluding multi-hundred-MB raw search scratch logs if oversized, keeping `src/`, `scripts/`, `lean_cert/`, `certificates/`, `seeds/`, De Novo `c=0` witnesses, and curated `checkpoints/` statistics/hashes) to GitHub, tag `v1.0.0`, and connect Zenodo to mint a permanent timestamped **DOI**.
3. **arXiv / Technical Note Preprint (`cs.LO` / `math.CO`):** Package Sections 1–9 of `THEOREMS_AND_FINDINGS.md` + `LITERATURE_AND_NOVELTY_AUDIT.md` into an English LaTeX paper (*"Machine-Checked Obstructions, Twisted Symmetry Refutations, and Finite Almost-Schur Rigidity near S(6)"*) with a clear honest scope statement (`S(6) >= 538` credited to McKenna/CZL; original contribution = `58+9+242+5` LRAT theorems + `882` basin rigidity + `43` De Novo witnesses + Lean 4 proofs).
4. **Community Ecosystem:** Open a documentation/certificate note or benchmark contribution to `Schur-Number-6` / `leaps-in-bounds` referencing your DOI and `certificates/` LRAT hashes.
