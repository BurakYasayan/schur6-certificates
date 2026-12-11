# ENCODER_AUDIT — Phase 5 CNF Soundness Gate

- **Timestamp (UTC):** `2026-12-07 09:04:15Z`
- **Overall Gate Verdict:** **`PASS`** (`6 / 6` encoder families passed)

| CNF Encoder Family | Structural Check (ALO + `1 <= x <= y, x+y <= 539` incl. `2x=z`) | Compatible `N=538` `c=0` Roundtrip (`CaDiCaL` + `verify.py` + `./src/verify`) | Verdict |
|---|---|---|---|
| WLOG Bükümlü Çarpımsal (`front1_antipal_screen.build_general_twisted_cnf`) | True (ALO=539/539, triples=72630 (2x=z:269)) | SAT (verify.py rc=0; C verify rc=0; conf=0) + N=4,M=5,u=2,2x1: SAT (verify.py rc=0; C verify rc=0) | **`PASS`** |
| Non-Modüler `--no-amo` CZL (`front2_nonmod_sat.build_nonmod_noamo_cnf`) | True (ALO=539/539, triples=72630 (2x=z:269)) | SAT (verify.py rc=0; C verify rc=0; conf=0) | **`PASS`** |
| CZL Frame-$g$ (`sat_frame.build_schur_cnf` — Round 5 Q157) | True (ALO=539/539, triples=72630 (2x=z:269)) | SAT (verify.py rc=0; C verify rc=0; conf=0) | **`PASS`** |
| `K2_3BLOCK` / `L2_1BLOCK_UNION` (`front_f_f5_domain_sat.build_f5_domain_cnf`) | True (ALO=539/539, triples=72630 (2x=z:269)) | SAT (verify.py rc=0; C verify rc=0; conf=0) | **`PASS`** |
| `S1_BRIDGE` / `S2_MODP` (`front_n_synthesis_sat.write_domain_schur_cnf`) | True (ALO_free=True, triples=72630 (miss=0)) | SAT (verify.py rc=0; C verify rc=0; conf=0) | **`PASS`** |
| `M1` / `S3` Global `K`-Flip (`front_n_synthesis_sat.write_kflip_cnf`) | True (ALO=539/539, triples=72630 (2x=z:269)) | K=0:UNSAT -> K=1:SAT (verify.py rc=0; C verify rc=0; conf=0) | **`PASS`** |
