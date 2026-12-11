# THEOREMS_AND_FINDINGS — Standart $S(6) \ge 539$ Kampanyası Tam Proje Denetimi, Özgünlük ve Faz 5 Resmi Sertifika Raporu

- **Denetim & Kapanış Tarihi (UTC):** `2026-12-07 12:14Z` *(Arama Faz 4N kapanışı: `2026-12-07 08:51Z`; Faz 5 LRAT kapanışı: `10:34:49Z`; **Faz 5.1 %100 tamamlama yaması kapanışı: `12:13:41Z`**)*
- **Kapsam:** Faz 0–3 hazırlık & doğrulama kapıları + Mac Faz 4 (Tur 1–8) + Bulut Dalga A/B (Blok 1–7) + Faz 4C–4N arama aşamaları + Faz 4.5 Literatür & Derin Veri Madenciliği + Faz 5/5.1 Bağımsız Lean 4 (`v4.35.0-rc3`) & `cake_lpr` **%100 LRAT Sertifikasyonu (`1.814 / 1.814`)**.
- **Kümülatif Arama Bilançosu (14 Arama Aşaması Kapanışı, `2026-12-07 08:51Z`):**
  - Toplam aktif arama süresi: **`106,33` saat**, **`2.463,64` çekirdek-saat** *(ek olarak Faz 5+5.1 LRAT doğrulama: tekil kesin kanıt toplamı `13,74 + 3,09 = 16,83` çekirdek-saat; yeniden denemeler dâhil toplam LRAT eforu **`24,95` ch `CaDiCaL --lrat` + `3,60` ch `cake_lpr` = `28,56` çekirdek-saat**)*
  - Toplam yerel arama (LS) hamlesi: **`981,55 milyar`** *(Faz 2 dahil `981,76 milyar`; yalnızca Faz 4N: `120,61 milyar`)*
  - Toplam tamamlanan arama SAT/CnC koşusu: **`16.294`** *(+ `70` ara `OPEN` -> toplam **`12.777 UNSAT`**, **`3.515 TIMEOUT/OPEN_TIMEOUT`**, `2 DEFERRED_HEAVY`, `0 SAT` [`N >= 539`])*
  - Kayıtlı arama SAT/CnC çatışması: **`8.889.747.651`** *(artı Faz 5+5.1 LRAT kampanyasında tekil `453.032.038` / deneme toplamı **`765.026.067`** çatışma)*
- **Mevcut Dünya Rekoru & Kesin Dürüstlük Durumu:**
  - **Bilinen Literatür Sınırları (Aralık 2026):** **`538 <= S(6) <= 1836`** (Alt sınır: A. McKenna, Kas 2026, Lean 4 doğrulamalı; üst sınır: Fettes–Kramer–Radziszowski 2004). Ek güncel sınırlar: **`PS(6) >= 538`** (`evolve538/evolved_words.txt.gz`), **`WS(6) >= 650`** (`rodrigo-2026`), **`S(7) >= 1778`** (`amaru-2026`), **`S(8) >= 5845`** (`masbatin-2026a`), **`S(11) >= 204588`** (`mckenna-2026`).
  - **Kampanya Durumu:** **Kampanya Durduruldu / Mührü Tamamlandı (`N >= 539, c = 0` bulunamadı):** (`records/` boş, `lean/` boş, `WORLD_RECORD_FOUND.flag` yok). Hem arama (`schur4n`) hem Faz 5/5.1 doğrulama (`schur5_cert`, `schur5_finish`) oturumları temizce kapatılmıştır (`ZERO_STRAY_PROCS`, `TMP_CLEAN`); bağımsız Lean 4 paketi ([lean_cert/](../lean_cert/)) ve **`1.814 / 1.814` (`%100`)** `cake_lpr`-doğrulamalı LRAT kanıt envanteri ([certificates/](../certificates/)) arşive eklenmiştir.

---

## Kanıt Statüsü Etiket Sözlüğü

| Etiket | Kesin Anlamı |
|---|---|
| **`[CERTIFIED_PROOF]`** | Bağımsız mekanik doğrulayıcı ile kesinleşmiş sonuç: **Lean 4 `v4.35.0-rc3`** (`0 sorry`, `0 native_decide`, `decide +kernel` -> `lean_cert/AXIOMS_REPORT.txt`), **`verify.py` + `src/verify`** çift doğrulaması (`c = 0`), veya **`CaDiCaL 3.1.0 --lrat=true --no-binary` + HOL4/CakeML `cake_lpr` (`s VERIFIED UNSAT`, `checker_rc = 0`)**. |
| **`[SAT_UNSAT_COMPUTATIONAL]`** | `CaDiCaL 3.1.0`, `Kissat 4.0.4` veya `PaInleSS` üzerinde elde edilmiş `UNSAT` / çürütme sonucu; tek-çekirdek Faz 5 LRAT zaman aşımına giren (`TIMEOUT`) veya LRAT'ı çalıştırılmamış log sonuçları dürüstçe bu statüde bırakılmıştır. |
| **`[EMPIRICAL_FINDING]`** | Deneysel ölçüm, `c = 1` / `c = 2` havza istatistiği, ayna/Hamming analizi veya faz-geçişi gözlemi; evrensel matematiksel imkânsızlık ispatı değildir. |

---

## SEPET A — Kesin Varlık İspatları (Doğrudan Lean 4'e Girecekler)

Tüm `c = 0` tanıkları hem saf Python stdlib `src/verify.py --expected-n N --max-colors K --count-all` hem saf C `src/verify --expected-n N --max-colors K --count-all` ($1 \le x \le y, x+y \le N$, $2x=z$ dahil) ile bağımsız çalıştırılarak **`rc = 0, conflicts = 0`** doğrulamasından geçirilmiştir (`[CERTIFIED_PROOF]` tanık statüsü).

### A1. Kanonik Kilometre Taşı Tanıkları (`S(1)..S(5)`, `N = 150`, `S(6) >= 537`, `S(6) >= 538`)

| Hedef (`k, N`) | Doğrulanan Göreli Dosya Yolu | Dosya SHA256 (tam / ilk 16) | Dizi SHA256-16 | Çift Doğrulama (`verify.py` & `src/verify`) | Yapı / Kaynak Notu |
|---|---|---|---:|---|---|
| **$S(1) \ge 1$** (`k=1, N=1`) | `seeds/refs/leaps-in-bounds/certificates/schur/schur-1-lower-1.yml` | `338ce8e8bd93adecfa83604a0ebdae75c5bd0d3ba3bcdfb7f4fded76934a8e60` | `6b86b273ff34fce1` | `PASS (0, 0)` | Veri: `'0'` (0-indeksli) |
| **$S(2) \ge 4$** (`k=2, N=4`) | `seeds/refs/leaps-in-bounds/certificates/schur/schur-2-lower-4.yml` | `a0968b1593d375fcfb3c86471455d0ea373a1f3bae70db3e145006c1d68621bd` | `866f50c1531c6534` | `PASS (0, 0)` | Veri: `'0110'` |
| **$S(3) \ge 13$** (`k=3, N=13`) | `seeds/refs/leaps-in-bounds/certificates/schur/schur-3-lower-13.yml` | `c7122dfbb15c9cc073a6a3695993679bd9a9719e4560d0468dd4ff26a98203be` | `0f8a8fb150db4137` | `PASS (0, 0)` | Veri: `'0110221220110'` |
| **$S(4) \ge 44$** (`k=4, N=44`) | `seeds/s4_44.txt` (+ `.json`), `checkpoints/ls_n44_k4_c0_t0_0001.txt`, `leaps/schur-4-lower-44.yml` | `s4_44.txt`: `22cdc4eed0779f61a33ee77d1c77ee0bece82e02e58fe3f07023749883c19b1e` \| `ls_n44`: `6b61d544743e5732...` | `s4_44`: `ba0ffa52c5611c05` \| `ls_n44`: `25b647d3c3e498a7` | `PASS (0, 0)` | Yerel arama (`ls_n44`) bağımsız yeni tanık |
| **`N = 150, k = 5`** | `checkpoints/ls_n150_k5_c0_t3_0001.txt` | `c6c59f257ab9f9e20fbd349af7428452b716bd167f65c16a7640ae445399c1b0` | `39614aa8a44f510a` | `PASS (0, 0)` | Faz 2 C yerel arama kapı tanığı |
| **$S(5) \ge 160$** (`k=5, N=160`) | `seeds/s5_160.txt` (+ `.json`), `checkpoints/sat_gate2_s5_160.txt`, `checkpoints/sat_gate3_s5_160_near_c1.txt`, `leaps/schur-5-lower-160.txt` | `s5_160.txt`: `15f902f7f319ad3164b50aa91eb42debc85d19e646d13e7fd87e61136b8031d5` \| `sat_gate2`: `73d7826841478436...` \| `sat_gate3`: `f3bc1d2880d99f40...` | `s5`: `846519a2fa2296c5` \| `gate2`: `903c58acd7f5d6ad` \| `gate3`: `37b864fd7b4190d7` | `PASS (0, 0)` | `s5_160` %100 `M=161` pal; `sat_gate2/3` SAT/LNS yeniden keşfi (`0,068s` / `0,274s`) |
| **$S(6) \ge 537$** (`k=6, N=537`) | `seeds/s6_537.txt` & `s6_537_f2..f5.txt` (+ `.json`), `checkpoints/sat_lns_gate1_537.txt` | `s6_537.txt` & `sat_lns_gate1_537.txt`: `8f8f91fe5f824f5685b7fb5368e94c303644fe6cea01f72c4cf807fd71a4e2b9` | `s6_537`: `9c0c843c93afe4b7` (`f2..f5`: `3ad456...`, `5a1a06...`, `940096...`, `a2c7ac...`) | `PASS (0, 0)` | Ayrıca `solutions537.txt` (`131/131` c=0) + `evolved_words.txt.gz` içinde `450` adet `N=537` + `leaps/schur-6-lower-537.txt` |
| **$S(6) \ge 538$** (`k=6, N=538`) | `seeds/s6_538.txt`, `s6_538_b.txt`, `s6_538_ev_maxdist.txt`, `s6_538_ev_nonpal.txt`, `s6_538_ev_q40.txt` (+ `.json`), `checkpoints/sat_lns_gate1_538.txt` | `s6_538.txt`: `85a586d933ddb202f5b19ec53a74ceb35fdc55f6aa022c712c822c163badc31a` \| `sat_lns_gate1_538`: `0e924ea9ced9c158cadd2328554c61bb77bfa8879a5ca9be58a4a5ed15345023` | `s6_538`: `16358fbdca5c69a5` \| `gate1_538`: `30c9fd34615c5d1e` | `PASS (0, 0)` | Ayrıca `seeds/evolve538_diverse_200.txt` (`200/200` benzersiz `N=538 c=0`), `evolved_words.txt.gz` (`1.021` `N=538` + `158` `N∈[531..536]`), `schur6-538{.word,-b.word}`, `leaps/schur-6-lower-538.txt` |

### A2. Faz 4M / 4M.1 Sıfır-DNA (De Novo) `c = 0` Başarıları (`43` Benzersiz Çift Doğrulamalı Tanık, `N ∈ [520..532]`)

Faz 4M (`evolve_4m_denovo`) dış tohum ve ayna cezası olmadan (`palW = 0`) toplam **`208` adet `c = 0`** olayı (`45` kayıtlı olay -> tekilleştirilmiş disk dosyası **`43`**, **`43 / 43` `verify.py` & `src/verify` `rc = 0`**) üretmiştir:

- **`B1_RAMP` (`N` artırmalı saf PAWS, maks `N = 532`):** Diskte **`35` benzersiz `c = 0`** tanığı (`N ∈ [520..532]`, dağılım: `{520:2, 521:2, 522:2, 523:2, 524:2, 525:2, 526:1, 527:1, 528:1, 529:1, 530:7, 531:6, 532:6}`). En yüksek 6 tanığın tamamı `N = 532` duvarında kalmıştır:
  - Örnek `N = 532` tanıkları: `checkpoints/dn_n532_c0_4m_88abf177a371eacd.txt` (`SHA256: f816a6b11eec4eaf...`, `pal_full = 0,9624` `@ M = 533`, `256/266`), `dn_n532_c0_4m_ebb74e3abf3bb452.txt` (`0,9586`, `255/266`), `dn_n532_c0_4m_ebbba9b7f6605a94.txt` (`0,9549`), `dn_n532_c0_4m_7a2f1f93f83d3d05.txt` (`0,9511`), `dn_n532_c0_4m_d5788cb678205d31.txt` (`0,9474`), `dn_n532_c0_4m_7ba10a3e4ce2b23a.txt` (`0,9436`).
- **`B3_SHIFT_LIFT` (`5`-renkli `c=0` üzerine `3m+1` ötelemeli kaldırma, maks `N = 526`):** Başlangıçta `pal_full < 0,70` şartını zorlamasına rağmen PAWS/açgözlü tırmanışla diskte **`8` benzersiz `c = 0`** tanığı üretti (`N ∈ [520..526]`: `{520:2, 521:1, 522:1, 523:1, 524:1, 525:1, 526:1}`):
  - Maksimum `N = 526`: `checkpoints/dn_n526_c0_4m_0bb6331de7f38a73.txt` (`SHA256: f827f6e7f578e47b0f5db61df937e3af7dc031c93aa9ea8f5e0e850e90941314`, dizi `e79f2cce0aaa5cb3`, `pal_full = 0,9544` `@ M = 527`, `251/263`).
- **Ortak Yapısal Yasa (Spontan Ayna Çöküşü):** Tüm `43` Sıfır-DNA `c = 0` tanığında `pal_full ∈ [0,8649 .. 0,9624]` (medyan `0,9472`); tüm `N = 532` (`B1_RAMP`) çıktıları `M = 533` ekseninde **`%94,4 – %96,2`**, tüm `B3_SHIFT_LIFT` (`N = 520..526`) çıktıları `M = 527` (ve bir `N = 520` için `521`) ekseninde **`%95,3 – %95,8`** kendiliğinden ayna simetrisine çökmüştür.

### A3. Saf Lean 4 (`0` Aksiyom / `0 sorry`) Doğrulanmış Çekirdek Paketi (`lean_cert/`)

Faz 5 kapsamında `leanprover/lean4:v4.35.0-rc3` (`Lake 5.0.0`) kurulmuş ve Mathlib'siz bağımsız `lake` paketi ([lean_cert/](../lean_cert/)) `lake build` (`11` iş) ile hatasız derlenerek **`[CERTIFIED_PROOF]`** statüsüne yükseltilmiştir:
- **[SchurCore.lean](../lean_cert/SchurCore.lean):** Keyfi `k, W, n` için ortak bitmask + `noSum` + `isPalWord` çekirdek sağlamlık teoremleri (`checkSchur_sound`, `colouring_schur`, `colouring_pal`).
- **[PalindromeSchur6.lean](../lean_cert/PalindromeSchur6.lean):** Genel `no_strict_palindrome_of_three_dvd_M` teoremi, **`ps6_ne_539`** ($M=540, 180+180=360$ imkânsızlığı) ve `evolved_words.txt.gz` (`ev0001`) tanığı ile **`ps6_ge_538`** (`decide +kernel`).
- **[DeNovoWitnesses.lean](../lean_cert/DeNovoWitnesses.lean):** Sıfır-DNA `c = 0` rekorlarımız **`denovo_b1_532`** (`dn_n532_c0_4m_88abf177a371eacd.txt`) ve **`denovo_b3_526`** (`dn_n526_c0_4m_0bb6331de7f38a73.txt`) saf çekirdek ispatları.
- **[CanonicalMilestones.lean](../lean_cert/CanonicalMilestones.lean):** `S(1) >= 1 .. S(6) >= 538` kanonik alt sınırlarının literatür atıflarıyla bağımsız yeniden doğrulaması (`schur1_ge_1 .. schur6_ge_538`).
- **Aksiyom Raporu ([AXIOMS_REPORT.txt](../lean_cert/AXIOMS_REPORT.txt)):** `no_strict_palindrome_of_three_dvd_M` ve `ps6_ne_539` yalnızca `[propext, Quot.sound]`; diğer tüm tanıklar yalnızca `[propext, Classical.choice, Quot.sound]` kullanır (`0 sorry`, `0 native_decide`, `Lean.ofReduceBool` YOK).

---

## SEPET B — Kesin Çürütme / Olumsuzluk Teoremleri (`UNSAT` & LRAT/Lean 4 Adayları)

### B1. Güncel Literatür Karşılaştırma Tablosu (Aralık 2026)

| Kaynak | Tarih | Temel Sonuç | Statü | Repodaki Karşılığı / Çapraz Kontrol |
|---|---|---|---|---|
| **I. Schur** | 1916 | $S(k) < \infty$, $S(k+1) \ge 3S(k)+1$ | `[CERTIFIED_PROOF]` | `seeds/refs/schur-538/paper/schur-six-538.md` |
| **Fredricksen & Sweet** | 2000 | $S(6) \ge 536$, $R_6(3) \ge 538$ | `[CERTIFIED_PROOF]` | `Electron. J. Combin. 7 (2000), #R32` |
| **Fettes, Kramer, Radziszowski** | 2004 | $S(6) \le R_6(3) - 2 \le 1836$ | `[CERTIFIED_PROOF]` | `seeds/refs/leaps-in-bounds/literature/bounds/schur.csv` |
| **M. J. H. Heule** | 2017/2018 | **$S(5) = PS(5) = 160$** (kesin değer) | `[CERTIFIED_PROOF]` (`2 PB LRAT`, `ACL2`) | `Proc. AAAI 32 (2018)` (`1.616` backdoor); `evolve538/README.md` |
| **Chen, Zhu, Long** (`arXiv:2610.31362`) | Eki 2026 | **$S(6) \ge 537, PS(6) \ge 537$**, `131` mod-538 bölme ($\mathcal{F}_1$–$\mathcal{F}_5$) | `[CERTIFIED_PROOF]` (tanık) | `seeds/refs/Schur-Number-6/paper/main.tex` |
| **A. McKenna (`schur-538` / `evolve538`)** | Kas 2026 | **$S(6) \ge 538$**, **`PS(6) >= 538`** (`714/1.021` `M=539` pal), **$S(11) \ge 204588$** | `[CERTIFIED_PROOF]` (`SchurSix538.lean`) | `seeds/refs/schur-538/lean/SchurSix538.lean`, `evolve538/evolved_words.txt.gz` |
| **Amaru** (`leaps-in-bounds`) | 2026 | **$S(7) \ge 1778$**, **$S(8) \ge 5672$** | `[LITERATURE_BOUND]` | `seeds/refs/leaps-in-bounds/literature/bounds/schur.csv` |
| **Masbatin** (`leaps-in-bounds`) | 2026 | **$S(8) \ge 5845$**, **$WS(6) \le 3912$** | `[LITERATURE_BOUND]` | `seeds/refs/leaps-in-bounds/literature/bounds/schur.csv`, `weak-schur.csv` |
| **Rodrigo** (`leaps-in-bounds`) | 2026 | **$WS(6) \ge 650$** (önceki: `646` Ageron 2021, `642` Rowley 2020, `572` Eliahou 2012) | `[LITERATURE_BOUND]` | `seeds/refs/leaps-in-bounds/literature/bounds/weak-schur.csv` |
| **Chen–Zhu–Long `evolve538`** | Kas 2026 | `1.021` `N=538` çözümü; `S(5)=160` -> `537` (`1.616` backdoor CnC `UNSAT`) | `[SAT_UNSAT_COMPUTATIONAL]` | `seeds/refs/Schur-Number-6/evolve538/README.md` |

> **Kritik Zincirleme Sınır Düzeltmesi (`schur.csv` Çapraz Kontrolü):** Güncel doğrudan alt sınırlar $S(7) \ge 1778$ ve $S(8) \ge 5845$ değerlerine zaten ulaşmıştır (ayrıca $S(9) \ge 18920$, $S(10) \ge 62373$, $S(12) \ge 675788$, $S(13) \ge 2221248$, $S(14) \ge 7282660$). Bu nedenle olası bir $S(6) \ge 539$ tanığı $S(8)$'i ($5392 < 5845$) **iyileştirmez**; yalnızca **$R_6(3) \ge 541$** ve **$S(11) \ge 204968$** ($380 S(k) + 148$ şablonu) rekorlarını iyileştirir.

### B2. Kampanyada Kanıtlanan Olumsuzluk & `UNSAT` Teoremleri Envanteri

> **Faz 5 + 5.1 LRAT Sertifikasyon Durumu:** [lrat_manifest.jsonl](../certificates/lrat_manifest.jsonl) üzerinde planlanan **`1.814` işin tamamı (`1.814 / 1.814` = `%100,0`) `CaDiCaL 3.1.0 --lrat=true --no-binary` + HOL4/CakeML `cake_lpr` (`s VERIFIED UNSAT`, `checker_rc = 0`, sıfır fallback) ile `[CERTIFIED_PROOF]` seviyesine yükseltilmiştir** (`0` `TIMEOUT`, `0` hata; ek olarak otomatik `march_cu` alt-küplemesinden doğan **`14` saf yerel alt-tautoloji + `224` alt-yaprak** da `cake_lpr rc = 0` ile mühürlenmiş, **`383` sıkıştırılmış dosya** [`245` `.lrat.zst` + `135` manifest `.cnf.zst` + `2` Paket 4a baz `.cnf.zst` + `1` `cubes.jsonl.zst`, `51,92 MB`] `certificates/proofs/` altında saklanmıştır).

1. **Analitik ve Lean 4 Doğrulamalı Temel Yapısal Teoremler `[CERTIFIED_PROOF]`:**
   - **Tam $3 \mid M$ Palindrom İmkânsızlığı (`PalindromeSchur6.lean`):** `no_strict_palindrome_of_three_dvd_M` ve **`ps6_ne_539`** ($M = 540$, $180 + 180 = 360$) teoremleri Lean 4 çekirdeğinde `[propext, Quot.sound]` ile ispatlanmıştır (`PS(6) >= 538` tanığıyla birlikte `PS(6) ≠ 539` kesin kapanış).
   - **$S(5) = 160 \implies Q \le 161$ Sınırı:** Heule (2018) $S(5) = 160$ teoreminin doğrudan 1 satırlık sonucudur: $N \ge 161$ için 6. renk en geç $161$'de başlamak zorundadır.

2. **`84` Tam WLOG Bükümlü Çarpımsal Simetri `UNSAT` (`N = 539`): `58` `[CERTIFIED_PROOF]` + `26` `[SAT_UNSAT_COMPUTATIONAL]`:**
   - **Paket 2 (`57 / 57` teorem = `70 / 70` dal = `%100` `[CERTIFIED_PROOF]`):** **`37 / 37` `b6_hi`**, **`14 / 14` `b7` (`26/26` dal)** ve Faz 5.1'de tamamlanan **`6 / 6` Mac Tur 2–8 (`7/7` dal: `3` doğrudan `@ 565s–1.157s` + `4` `march_cu -d 4` alt-küplemeli [`4` saf yerel alt-tautoloji + `64` alt-yaprak])** tamamı **`cake_lpr rc = 0`** ile mühürlenmiştir (`16 + 4` kalıcı `.lrat.zst`, `65 + 4` `.cnf.zst`).
   - **Paket 4 (`M = 541, u = 313, pi = 5x1`, `324v` Amiral Gemisi = `%100` `[CERTIFIED_PROOF]`):** **`3 / 3` ana küp tautolojisi** (`1.486` / `733` / `752` cl) + **`1.485 / 1.485` (%100) yaprak küpü** (`1.475` doğrudan + Faz 5.1'de `900s` aşan `10` küp için `march_cu -d 4` ile **`10` saf yerel alt-tautoloji + `160` alt-yaprak**) tamamı `cake_lpr rc = 0` ile sertifikalandırılmıştır.
   - Kalan `26` teorem (Wave B `13` hızlı + `6` PaInleSS + `2` `b7` PaInleSS + `5` diğer 4C boss) LRAT kuyruğuna alınmadığından dürüstçe `[SAT_UNSAT_COMPUTATIONAL]` bırakılmıştır.

   | Alt Küme | Teorem Sayısı | Faz 5 + 5.1 `cake_lpr rc = 0` Durumu | Kayıtlı Çatışma & Süre | Doğrulanan Kanıt Dosyası |
   |---|---:|---|---|---|
   | **Mac Tur 2–8 İlk Bükümlüler** | `6` (`7` dal) | **`6 / 6` (`7 / 7` dal `%100`) `[CERTIFIED_PROOF]`** *(`3` doğrudan + `4` `march_cu`)* | `60,04M` LRAT conf (`4` alt-tautoloji + `64` alt-yaprak) | `certificates/proofs/paket2_twisted{_subtautology}/` |
   | **Dalga B Blok 6 Hızlı + `PaInleSS`** | `19` | LRAT çalıştırılmadı -> `[SAT_UNSAT_COMPUTATIONAL]` | `991,6s` (`PaInleSS`) + `<3s` | `logs/wave_b/b6_twisted_survivors.json` |
   | **Yüksek Asal `b6_hi` + `b7` (`M ∈ [631..991]`)** | `51` (+`2` `PaInleSS`) | **`51 / 51` (`63 / 63` dal) `[CERTIFIED_PROOF]` (`cake_lpr rc = 0`)** | `b6_hi+b7`: `25,61M` LRAT conf; `244,1s` (`PaInleSS`) | `certificates/proofs/paket2_twisted/`, `lrat_manifest.jsonl` |
   | **Faz 4C Büyük Patronlar (`A1` + `A2`)** | `6` | `M541 u=313 5x1`: **`3/3` ana + `10/10` alt-tautoloji + `1.485/1.485` (%100) `CERTIFIED`**; diğer `5` `[SAT_UNSAT_COMPUTATIONAL]` | CnC `878,95M` + LRAT `262,60M` conf | `certificates/proofs/paket4_cnc*`, `logs/cnc_4c/*` |

3. **`9 / 9` (`%100`) Non-Modüler `--no-amo` CZL Frame-$g$ (`N = 539`) — Tamamı `[CERTIFIED_PROOF]` (`cake_lpr rc = 0`):**
   - **Faz 5 Sertifikalı (`4` Teorem):**
     - `M = 541, Q = 157, d = 40` (`1.620v / 147.604 cls`, `--no-amo --no-pin-d`): **`5.028.176` conf**, `483,6s` + `117,6s`, `1,829 GB` `.lrat`.
     - `M = 540(b180), Q = 154, d = 39, dp = 0, h = 0`: **`7.737.523` conf**, `887,0s` + `217,1s`, `2,826 GB` `.lrat`.
     - `M = 540(b180), Q = 151, d = 38, dp = 0, h = 0`: **`11.695.010` conf**, `1.549,6s` + `337,6s`, `4,539 GB` `.lrat`.
     - `M = 540(b180), Q = 152, d = 38, dp = 0, h = 0`: **`12.017.635` conf**, `1.585,7s` + `364,0s`, `4,693 GB` `.lrat`.
   - **Faz 5.1 Sertifikalı (`5` Teorem — `0` kalan `TIMEOUT`, `.cnf.zst` saklı):**
     - `M = 542, Q = 152, d = 38, dp = 0, h = 0`: **`11.971.789` conf**, `1.604,0s` + `369,7s` (`s VERIFIED UNSAT`).
     - `M = 542, Q = 151, d = 38, dp = 0, h = 0`: **`12.236.063` conf**, `1.694,0s` + `379,2s` (`s VERIFIED UNSAT`).
     - `M = 540(b180), Q = 153, d = 38, dp = 0, h = 0`: **`13.315.369` conf**, `1.912,2s` + `434,3s` (`s VERIFIED UNSAT`).
     - `M = 541, Q = 152, d = 38, dp = 16, h = 4`: **`11.774.429` conf**, `1.985,6s` + `398,5s` (`s VERIFIED UNSAT`).
     - `M = 541, Q = 151, d = 38, dp = 16, h = 4`: **`12.312.608` conf**, `2.188,6s` + `446,6s` (`s VERIFIED UNSAT`).

4. **Anti-Palindrom / 2-Adik (`S(4)=44, S(5)=160`), Küçük Şablonlar & `3.810` Homotopi Yörünge-Salma `UNSAT` `[SAT_UNSAT_COMPUTATIONAL]`:**
   - Renk değiştiren anti-palindrom ve 2-adik katlama: `S(4)=44`, `S(5)=160` üzerinde `0,01s–2,0s` `UNSAT` (`src/front1_antipal_screen.py --selftest`).
   - Sabit orta-bloklu şablonlar `mod 13` (`4,3s`), `mod 14` (`129,4s`), `mod 17` (`108,1s`), `starts Q45/Q49` (`1,3s`), `f5_pool_539 (max_asym=12)` (`0,34s`) -> `UNSAT` (`FINAL_REPORT.md`, `checkpoints/round_5_report.json`).
   - *(Düzeltme/Doğrulama Notu: `STATUS_CLOUD.md` ve eski notlarda `seeds/s5_160.txt`'nin doğrudan non-palindromik `539` yükseltmesinin `1,17s` `UNSAT` verdiği ve logunun `logs/wave_b/f3_b3_w0.log` olduğu yazılmıştır; doğrudan dosya taramasında `f3_b3_w0.log`'da `dom3` CausalLNS koşuları kayıtlıdır (`1,17s` sadece `r=16/17` süresidir), evrensel `S(5)=160 -> N=537` imkânsızlığı ise Chen–Zhu–Long `evolve538/README.md` (`1.616` Heule backdoor CnC) tarafından belgelenmiştir.)*
   - **`3.810 / 3.810` Bükümlü Homotopi Yörünge-Salma `UNSAT`** (`15–16` yörünge serbest, `384–540v`, `314` conf, `393,0s` — `logs/wave_b/front1d.jsonl`).

5. **Alan-Kısıtlı & Blok-Dondurmalı Yapısal `UNSAT` Aileleri (Faz 4B–4L) `[SAT_UNSAT_COMPUTATIONAL]`:**
   - **CausalLNS (`logs/wave_b/front3_*.jsonl`):** `2.055` hızlı `UNSAT` + `88` `DEEP_UNSAT` (maks açık düğüm `455 / 539` [%84,4] serbest iken `clns_w1_u_0cccb5c0_c10`: `2.730v / 315.558 cls`, `482.422` conf, `35,0s` `cadical_sat` `UNSAT`; katlı `M=540` `365/393` temsilci `32,1s` `UNSAT`).
   - **Erken `dom3`/`ff2` `PaInleSS` (`logs/wave_b/front1_results.jsonl`):** `5/5` `UNSAT` (`18,9s–298,3s`).
   - **Hamming `K`-Topu (Dalga B `front4_*.jsonl`, `183,06M` conf):** `K=20` (`429/429`), `K=35` (`25/25`), `K=55` (`6/13`), katlı `K_fold=30` (`9/16`) `UNSAT`.
   - **`Family F5` `avg_dom ∈ [2,00..3,09]` (Faz 4F):** **`2.090 / 2.090` `UNSAT`** (`2.076` T1 `85,78M` conf / `7.607,4s` CPU + `14/14` T2 `12c PaInleSS` `30,0s–259,0s`, `1.022,2s` toplam — `logs/phase4f/front_f_a_tier1/2.jsonl`).
   - **Faz 4K `K2_3BLOCK` (`60 / 60`) & Faz 4L `L2_1BLOCK_UNION` (`162 / 162`):** Tamamı Faz 5 Paket 1 altında `CaDiCaL --lrat` + `cake_lpr (rc = 0)` ile yeniden üretilip **`[CERTIFIED_PROOF]`** statüsüne yükseltilmiştir (`50` `K2` + `162` `L2` = `212` kalıcı `.lrat.zst`!).

6. **Faz 4M & 4M.1 & Faz 4N Kapanışı — `882` Havza Yerel Yarıçap & `5 / 5` (`%100`) Yıldız Havza `[CERTIFIED_PROOF]`:**
   - **Havza Kesin Yarıçap Haritası (`logs/phase4n/basin_exact_radius_unsat.jsonl`, kapanış `08:51Z`):** Toplam **`882` benzersiz `N = 539` havzası** (`52` yeni Faz 4N; maks `K = 65` — `checkpoints/dn_n539_c1_4m_31d58739049078c8.txt`, `821,0s` PaInleSS `[SAT_UNSAT_COMPUTATIONAL]`).
   - **Faz 5 + 5.1 Paket 5 (`5 / 5` `%100` Yıldız Havza `[CERTIFIED_PROOF]`):** `31d58739 K=44` (`45,4s`), `04899f77 K=38` (`45,5s`), `e2f6c2b8 K=42` (`67,5s`), `884be21b K=42` (`53,9s`) ve Faz 5.1'de `dn_002d4bf0 K=38` (`1.361.117` conf, `352,7s` + `52,8s`, `.cnf.zst` saklı) tamamı **`cake_lpr rc = 0`** ile sertifikalandı.
   - **Tam Faz 4M + 4M.1 Toplamı:** `34,16h / 819,96 ch`, `2.945` SAT (`1.854 UNSAT / 1.091 TIMEOUT`, `1.779.800.037` conf).

7. **Faz 4N ("Büyük Sentez") Kapanış Bilançosu (`2026-12-07 08:51Z`) & `S1/S2` Vitrin Sertifikaları:**
   - **Toplam Faz 4N SAT:** `1.354` koşu (`T1 = 1.252`, `T2 = 102`) -> **`682 UNSAT` / `672 TIMEOUT` / `0 SAT`** (`824.839.169` T1 conf): `S1_BRIDGE` (`319/631` T1 + `11/33` T2), `S2_MODP` (`180/366` T1 + `3/11` T2), `S3_KFLIP` (`111/255` T1 + `58/58` T2).
   - **Faz 5 Paket 1 Vitrin Sertifikaları `[CERTIFIED_PROOF]` (`cake_lpr rc = 0`):** **`10 / 10` `S2_MODP`** (`p ∈ {7, 13}`, `w_free = 474`, `0` serbest, `1,4–58,3s`) ve **`10 / 10` `S1_BRIDGE`** (`n_parents = 2`, `avg_dom ∈ [4,857..4,866]`, `1,1–27,6s`) doğrulandı!

### B3. Faz 5 + 5.1 `CaDiCaL --lrat` + `cake_lpr` Mühürleme Bilançosu (`1.814 / 1.814` — `%100` `CERTIFIED_PROOF`)

Ön şart olarak **[ENCODER_SOUNDNESS_GATE](../scripts/verify_encoders.py)** (`6 / 6` CNF üretici ailesi: yapısal `ALO=539/539` + `72.630` üçlü [`2x=z` dahil] + uyumlu `N=538` `SAT -> verify.py + src/verify` `rc=0`) **`PASS`** almıştır ([ENCODER_AUDIT.md](../certificates/ENCODER_AUDIT.md)). Ardından `24` çekirdekte (`--lrat=true --no-binary -> cake_lpr`, sıfır fallback) Faz 5 ve Faz 5.1 ([run_lrat_finish_51.py](../scripts/run_lrat_finish_51.py)) ile tamamlanan **5 paketin** tekilleştirilmiş kesin sonuçları ([lrat_manifest.jsonl](../certificates/lrat_manifest.jsonl), [live_status.json](../certificates/live_status.json)):

| Paket | Planlanan | `cake_lpr rc = 0` Sertifikalı | `TIMEOUT` | Hata | Kalıcı `.lrat.zst` / `.cnf.zst` | Tekil Çekirdek Süresi & Çatışma *(Faz 5+5.1)* |
|---|---:|---:|---:|---:|---|---|
| **Paket 1 (`S2` 10 + `S1` 10 + `K2` 60 + `L2` 162)** | `242` / `242` | **`242` (`%100`)** | `0` | `0` | `212` `.lrat.zst` + `43` `.cnf.zst` (`40,18 MB`) | `1.163,6s + 260,0s` \| `4.793.323` |
| **Paket 2 (`37` `b6_hi` + `14` `b7` + `6` `Mac`)** | `70` dal / `57` teorem | **`70/70` dal (`57/57` teorem, `%100`)** | `0` | `0` | `16` `.lrat.zst` + `65` `.cnf.zst` + **`4` alt-taut** (`6,72 MB`) | `10.144,8s + 2.023,8s` \| `85.644.872` |
| **Paket 3 (`9` Non-Modüler CZL Frame-$g$)** | `9` / `9` | **`9 / 9` (`%100`)** | `0` | `0` | `0` `.lrat.zst` + `5` `.cnf.zst` (`1,47 MB`) | `13.890,2s + 3.064,5s` \| `98.088.602` |
| **Paket 4a (`M541 u=313 5x1` Ana Tautoloji + Bazlar)** | `3` / `3` | **`3 / 3` (`%100`)** (`1486` / `733` / `752` cl) | `0` | `0` | `3` `.lrat.zst` + `5` `.cnf.zst` + `1` `.jsonl.zst` (`0,29 MB`) | `0,5s + 0,7s` \| `3.944` |
| **Paket 4b (`M541 u=313 5x1` Yaprak Küpler)** | `1.485` küp | **`1.485 / 1.485` (`%100`)** | `0` | `0` | **`10` alt-taut `.cnf+.lrat.zst`** (`3,7 KB`; `160` alt-yaprak silindi) | `23.717,2s + 5.675,4s` \| `262.595.277` |
| **Paket 5 (`5` Yıldız Havza `K`-Flip)** | `5` / `5` | **`5 / 5` (`%100`)** (`K ∈ {38,38,42,42,44}`) | `0` | `0` | `0` `.lrat.zst` + `5` `.cnf.zst` (`3,25 MB`) | `564,9s + 94,9s` \| `1.906.020` |
| **TOPLAM** | **`1.814` iş** | **`1.814` (`%100,0`)** *(`+14` alt-tautoloji & `+224` alt-yaprak)* | **`0`** | **`0`** | **`245` `.lrat.zst` + `137` `.cnf.zst` + `1` `.jsonl.zst`** (**`51,92 MB`**) | **Tekil: `16,83 ch` (`453,03M`) \| Kümülatif: `28,56 ch` (`765,03M` conf)** |

---

## SEPET C — Deneysel & Yapısal Keşifler (`[EMPIRICAL_FINDING]`)

### C1. 1. Günden Faz 4N & Faz 5.1 Kapanışına Kümülatif Arama ve Doğrulama Envanteri (`12:14Z`)

| Aşama | Çekirdek | Süre (Saat) | Çekirdek-Saat | LS Hamlesi (`milyar`) | SAT/CnC Koşusu | `UNSAT` / `CERT` | `TO` / Diğer | Kayıtlı SAT Çatışması | Yeni `N=539 c=1` Dosya (Havuz) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **Faz 0–3** *(Kapılar/Benchmark)* | 1–6 | — | — | `~0,21B` *(Faz 2+test)* | `~10+` | — | — | `< 1M` | `0` (`c=2` N=539) |
| **Mac Faz 4 (Tur 1–8)** | 6 | `4,91` | `29,46` | `32,85B` | `389` | `122` | `267` | `488.334.323` | `26` *(+`2` N=540, `1` N=541)* |
| **Bulut Dalga B (Blok 1–7)** | 24 | `7,09` | `170,16` | `17,60B` | `7.103` *(+70)* | `6.537` | `566` | `1.931.483.702` | `949` *(+`1.832` N=540, `759` N=541)* |
| **Faz 4C** (`schur4c`) | 24 | `2,42` | `58,17` | `18,62B` | `11` | `9` | `2` | `878.946.062` | `4` |
| **Faz 4D** (`schur4d`) | 24 | `3,48` | `83,55` | `37,02B` | `9` | `0` | `7` + `2 DEF` | `126.979.206` | `1` |
| **Faz 4E** (`schur4e`) | 24 | `2,63` | `63,12` | `28,76B` | `1` | `0` | `1` | `0` *(PaInleSS)* | `7` |
| **Faz 4F** (`schur4f`) | 24 | `1,50` | `36,01` | `12,09B` | `2.104` | `2.090` | `14` | `831.940.470` | `13` |
| **Faz 4G Gündüz+Gece** (`schur4g`) | 24 | `13,02` | `312,50` | `96,91B` | `1.271` | `789` | `482` | `1.073.261.342` | `108` |
| **Faz 4H** (`schur4h`, `+prev28c`) | 24 | `1,46` | `35,01` | `9,51B` | `99` | `69` | `30` | `74.185.698` | `25` |
| **Faz 4I** (`schur4i`) | 24 | `2,53` | `60,81` | `21,21B` | `268` | `192` | `76` | `180.265.718` | `73` |
| **Faz 4J** (`schur4j`) | 24 | `1,55` | `37,19` | `12,25B` | `113` | `75` | `38` | `74.305.502` | `19` |
| **Faz 4K** (`schur4k`) | 24 | `2,61` | `62,55` | `28,12B` | `161` | `126` | `35` | `85.980.351` | `1.039` |
| **Faz 4L** (`schur4l`) | 24 | `13,95` | `334,86` | `194,51B` | `466` | `232` | `234` | `539.426.071` | `6.003` |
| **Faz 4M + 4M.1 (Tam)** | 24 | `34,16` | `819,96` | `351,50B` | `2.945` | `1.854` | `1.091` | `1.779.800.037` | `379` *(De Novo; +`43` c=0)* |
| **Faz 4N (Kapanış `08:51Z`)** | 24 | `15,01` | `360,30` | `120,61B` | `1.354` | `682` | `672` | `824.839.169` | `985` *(4N c=1; `882` havza)* |
| **ARAMA TOPLAMI** | **6–24** | **`106,33h`** | **`2.463,64 ch`** | **`981,55B`** *(+0,21B F2 = `981,76B`)* | **`16.294`** | **`12.777`** | **`3.515 + 2`** | **`8.889.747.651`** | **`9.631` dosya / `9.605` benzersiz `N=539 c=1`** |
| **Faz 5 + 5.1 LRAT (`12:14Z`)** | 24 | — | `28,56` *(`24,95+3,60`; tekil `16,83`)* | — | `1.814` *(+238 alt)* | **`1.814/1.814` `rc=0`** | `0` (`0` hata) | `765.026.067` | `245` `.lrat.zst` + `137` `.cnf.zst` + `lean_cert/` |

- **Tam Havuz Envanteri (`checkpoints/`, `08:51Z` final arama kapanışı):**
  - **Eski `c1_n539_*.txt`:** **`8.267` dosya / `8.241` benzersiz**; + `1.834` (`1.832` benzersiz) `N=540 c=1`; + `760` (`759` benzersiz) `N=541 c=1`.
  - **Sıfır-DNA (De Novo `dn_*`):** **`43`** `N∈[520..532] c=0`, **`379`** benzersiz `N=539 c=1`; + **`985`** `N=539 c=1` Faz 4N (`c1_n539_4n_*.txt`) ve `1` ultra-elit `c=2 < 0,55`. *(Toplam `9.631` dosya / `9.605` benzersiz `N=539 c=1`.)*
  - *(Not: Bölüm 7.2'deki `9.588` derin veri madenciliği kesiti `2026-12-07 08:40Z` anına aittir.)*

### C2. Temel Yapısal Keşifler

1. **Gizli $M = 640$ & İkincil $M = 569$ Kaymış Ayna Tuzağı:**
   - Faz 4K–4L palindrom ölçerinin $M \le 620$ kör noktası sebebiyle "`pal < 0,40` derin asimetri rekoru" sanılan `4l` adaylarının tamamında `pal_full` ($M \in [480..1078], \ge 150$ çift) gerçek ekseni **$M = 640$** (`219` çift, $[101..539]$) olarak ölçüldü (`eef4e5c8278621e4`: `old=0,3983` $\to$ **`0,8630 @ M=640`**; `aa8f4b35b81a442d`: **`0,7991 @ M=640`**; `66a5e687bc54343f`: **`0,7900 @ M=640`**).
   - Tüm `8.267` eski `N=539 c=1` havzasının **`3.067` tanesi (`%37,1`)** $M = 640$ üzerinde (`medyan pal_full = 0,8996`), **`62`** tanesi $M = 569$ üzerindedir (`4l` alt kümesinde `%51+` `M=640`).
   - Buna karşılık Sıfır-DNA (De Novo) motoru $M = 640$ tuzağından neredeyse tamamen kaçmıştır: De Novo `c = 1` (`268` dosya) içinde **`M = 640: 0 / 268` (`%0,0`)**, `M = 569: 3 / 268`; De Novo `c = 2` (`1.196` dosya) içinde **`M = 640: 1 / 1.196` (`%0,08`)**, `M = 569: 24 / 1.196`.

2. **Sıfır-DNA `c = 0` Kollarında Kendiliğinden Ayna Çöküşü (`%94–96`):**
   - `palW = 0` olmasına rağmen `B1_RAMP` (`N = 532`, `6/6` dosya) **`M = 533` ekseninde `%94,4 – %96,2` (`0,9436..0,9624`)**, `B3_SHIFT_LIFT` (`N = 520..526`, `8/8` dosya — başlangıçta `3m+1` öteleme + `pal < 0,70` zorlamasına rağmen!) **`M = 527` (`521`) ekseninde `%95,3 – %95,8` (`0,9533..0,9577`)** ayna simetrisine çökmüştür (`N = 526`: `dn_n526_c0_4m_0bb6331de7f38a73.txt`, `251/263`). Doğada `N >= 520` `c = 0` havzaları güçlü biçimde eksen-simetrik çekicilere oturmaktadır.

3. **Evrensel Çekici Yakınsaması (`min_ham_old`):**
   - `src/evolve_4m_denovo.cpp` içindeki tam $6!$-permütasyonlu `exactAlignedHamming` ölçümüne göre (`4.141` `B2`/`B3` olayı): genel `min_ham_old` medyanı **`300`**, ortalaması **`312,1`**, `p10 = 279`, `max = 398` iken **`min_ham_old = 79`** gözlenmiştir (`dn_n539_c1_4m_f802019f6ff98a6c.txt`, `b2_05`, `pal_full = 0,9470 @ M = 551`, tek çakışma `(7, 272, 279)`). De Novo `c = 1` (`268` olay): `min = 79, med = 334, mean = 327,6, max = 395`. Sıfır-DNA araması rastgele başlasa bile büyük çoğunlukla eski çekici kümesine (`ham ~ 300`) veya doğrudan yakınlarına (`79/539` = `%85,3` renk-eşdeğeri örtüşme) inmektedir.

4. **Aşırı Düşük-`pal` İstisnaları:**
   - **De Novo `c = 2` Rekoru:** `checkpoints/dn_n539_c2_4m_f7976242c2fdafca.txt` $\to$ **`pal_full = 0,5097`** (`M = 560, 132/259`, çakışmalar `[(18,18,36), (18,36,54)]`); toplam `39` benzersiz `< 0,60` elit `c = 2` (diskteki min `0,5097`, med `0,7809`).
   - **De Novo `c = 1` En Düşük `pal_full`:** `checkpoints/dn_n539_c1_4m_002d4bf08d4594fb.txt` $\to$ **`pal_full = 0,6965`** (`M = 564, 179/257`, çakışma `(19,19,38,c=5)`) ve `dn_n539_c1_4m_31d58739049078c8.txt` $\to$ **`0,7068`** (`M = 546, 188/266`, `(1,1,2,c=5)`).
   - **Eski Havuz En Düşük `pal_full`:** `checkpoints/c1_n539_4l_04899f77fe3da4e4.txt` $\to$ **`0,5526`** (`M = 546, 147/266`, `(2,2,4,c=2)`).

5. **`2x = z` Duvarının Kırılması vs. Spontan Orta-İkiz Çökmesi:**
   - Eski `8.267` `c = 1` havuzunda non-`2x=z` oranı `%3,8` (Mac `1/26`) $\to$ `%45,2` (Dalga B `441/975`) $\to$ **`%66,5` (`5.500/8.267`)** seviyesine çıkmış, ancak bunların `4.585`'i baskın eksen merkez-ikizine (`b + z = best_M`) yapışmıştır. Sıfır-DNA `c = 1` (`268` adet) içinde non-`2x=z` oranı **`%14,6` (`39/268`)** olarak ölçülüp `%85,4` küçük `2x = z` (`(1,1,2)..(31,31,62)`) ile sonuçlanmıştır.

6. **Kesin `K`-Flip Faz Geçişi Eğrisi (Faz 4M + 4M.1):**
   - **`c = 1` T1 (`180s CaDiCaL`):** `K ∈ [16..34]` arası **`94/94` (`%100`) `UNSAT`**; ilk `TIMEOUT` **`K = 36`** (`5U / 2T`); `K ∈ [38..50]` geçit bandında `UNSAT` oranı `%55 -> %49` (`K=49: 33U/29T`, `K=50: 28U/28T`); `K >= 58` üzerinde T1 neredeyse tamamen `TIMEOUT` (`K=58: 2U/14T`, `K=62: 2U/38T`, `K=64..65: 0U/14T`).
   - **`c = 1` T2 (`20 dk PaInleSS`):** `K ∈ [42..65]` bandında T2 `K = 65` (`1U / 3T`) seviyesine kadar havza kapatmayı sürdürmüş (`K = 64: 3U/0T`), `c = 2` hedeflerinde ise `K = 59` (`27U/1T`), `K = 62` (`57U/0T`), `K = 63` (`7U/0T`) neredeyse tamamen kapanmıştır.

---

## SEPET D — Duvara Çarpan Yöntemler & Mühendislik Dersleri

| Yöntem / Hipotez | Test Kapsamı & Duvar Kanıtı | Mühendislik Dersi & Alınan Karar |
|---|---|---|
| **`B1_RAMP` (Sıfır-DNA artımlı `N`)** | `120B+` hamle; `106` olayda **`max_c0_N = 532`** duvarında %94–96 ayna simetrisine takılıp `0` yeni `N >= 533` üretti | Faz 4M.1'de tamamen emekli edildi (`4c B1 -> 8c B2_PAWS_RAND`) |
| **`B3_SHIFT_LIFT` (`3m+1` ötelemeli kaldırma)** | Başlangıçta `< %70` ayna zorlamasına rağmen `526` ötesine geçemedi (`4M.1` canlı `max_c0_N = 518`); **yüksek `N` için `M=527` aynasına kaçınılmaz çöküş** | Kaldırıldıktan sonra ayna kıran serbest PAWS gerekliyse saf `B2` daha hızlı (`1.98M/s`) `c=1` üretiyor (`241` vs `27`) |
| **`M2_CONE_ESCAPE` (Çatışma hunisi sabitleme)** | `W ∈ [90..160]` koni dışı yalnızca `<= 22` flip izni T1'de **`558 / 576` (%96,9) `UNSAT`**, T2'de **`17 / 17` (%100) `UNSAT`** | Dış bölge `<= 22` fliple açılamıyor; Faz 4M.1'de emekli edilip `%100 M1_GLOBAL_KFLIP` mimarisine geçildi |
| **`L1_2BLOCK_ASYM` (`2` renk bloğu dondurma)** | Faz 4L'de T1 **`198 / 198` (`%100`) `TIMEOUT`**, T2 **`22 / 22` (`%100`) `TIMEOUT`** (`0 UNSAT, 0 SAT`) | Yapay 2-renk bloğu kilitlemesi çözücüyü asla karar veremediği düzlemde asılı bırakıyor; **yapay renk kilidi terk edildi** |
| **`L2_1BLOCK`, `K2_3BLOCK`, `J2_LNS_HYBRID`** | `L2`: **`162/162 <= 19,25s UNSAT`**; `K2`: **`60/60 <= 1,13s UNSAT`**; `J2` dağınık pin: **`43/43 < 30s UNSAT`** | Dağınık/3-blok/daraltmalı pinleme anında birim-yayılım çığı ile çöküyor; `K`-flip 6-renk serbest kodlama tek temiz geçiş yoludur |
| **`Pure Asymmetric` (`palW = 0`) & `A > 0` Ters Mıknatıs** | 4E `Pure Asym` `maxN = 516` duvarında kaldı; 4J `antiMult ∈ {1.5, 3.0, 5.0}` verimi `%55–%100` düşürüp `0` tuzak kırdı (`M >= 587` `0` `c=1`) | Ham `palW=0` `N=538` çekiminden kurtulmak için PAWS ağırlıklandırma (`B2`) ve derin `K`-flip şarttır |
| **`28` Çekirdek Aşırı Yüklemesi (`4H`) & `30w` (`Wave A`)** | `30w` **`%steal = %17,06`**, `28c` **`avg %steal = %11,37` (`peak %12,22`)** verdi; `4L` T2 `REFILL` bug'ı kuyruk boşken 12 çekirdeği kilitlemişti | Hypervisor kotası ~24,5 vCPU $\to$ daima **24 worker (`%steal <= %0,4`)** sabitlendi; 4M.1'de 4 kademeli sonsuz besleme ve `0` bekleme eklendi |
| **Tek `20 dk` `PaInleSS` T2 Şişkinliği & `c = 3` Çöpü (`4M`)** | 4M sonunda T2 kuyruğu sıradan `c=2 >= 0,60` ve `c=3` yüzünden `22+` işe şişti; `Kissat` `445k` cümleli `M1` CNF'de `CaDiCaL`'dan `>60×` yavaş kaldı (`>10s` vs `0,166s`) | `4M.1`'de T1 **`CaDiCaL 3.1.0`**'a sabitlendi, `c=3` ve `pal >= 0,60 c=2` diske ve T2'ye tamamen kapatıldı (`try/finally` `/tmp` temizliği) |

---

## 5. Hazırlık & Kapanış Envanteri (Sadece Kontrol — Kurulum Yapılmadı)

### 5.1. Kurulu Araç Zinciri (`2026-12-07 10:35Z` Faz 5 Kapanışı)

| Bileşen | Durum | Sürüm / Yol / Not |
|---|---|---|
| `cadical` | **VAR (Bulut)** | `tools/cadical/build/cadical` — **`3.1.0`** (`--lrat=true --no-binary`, `--checkproof=0..3` destekli; arşivde harici ELF ikilileri hariç) |
| `kissat` | **VAR (Bulut)** | `tools/kissat/build/kissat` — **`4.0.4`** (DRAT `<proof>` destekli; arşivde hariç) |
| `PaInleSS` & `march_cu` | **VAR (Bulut)** | `tools/painless/painless`, `tools/CnC/march_cu/march_cu` (arşivde hariç) |
| `g++`, `python3`, `zstd` | **VAR** | Bulut: `g++ 13.3.0`, `python3 3.12.3` + `.venv`, `zstd`; Mac yerelde `clang`/`zstd`/`python3` ile doğrulandı |
| `lean` / `lake` / `elan` | **VAR (Sürüm Notu)** | Bulut: **`Lean 4.35.0-rc3`**, **`Lake 5.0.0`** (`lean_cert/` `11/11 PASS`). Yerel Mac: `v4.33.1` (`SchurCore.lean:126` `v4.35.0-rc3` gerektirir; sandbox SSL engeli). |
| `cake_lpr` & `lrat-check` | **VAR (Bulut)** | `tools/cake_lpr/cake_lpr` (HOL4/CakeML `cake_lpr.S` SHA256 doğrulamalı) & `tools/drat-trim/lrat-check` (arşivde hariç) |

### 5.2. Temiz Arşiv Boyutu Hesabı (`2026-12-06 07:51Z` Ara Ölçüm + `12:14Z` Kapanış & `2026-12-11` Taşınabilirlik)

- **Ara denetim (`2026-12-06 07:51Z`):** `tools/`, `.venv/`, `__pycache__/` ve ELF ikililer hariç ham mantıksal boyut **`62.524.581 B` (`59,63 MiB`)** (`logs`: `31,98 MiB`, `checkpoints`: `14,66 MiB`, `seeds`: `5,86 MiB`, `archive`: `4,91 MiB`).
- **Faz 5.1 Kapanış Çalışma Alanı (`2026-12-07 12:14Z`) & Yerel Taşınabilirlik Güncellemesi (`2026-12-11`):** `tmux: schur4n`, `schur5_cert` ve `schur5_finish` tamamen durduruldu (**`ZERO_STRAY_PROCS`**, **`TMP_CLEAN`**); eklenen resmi doğrulama çıktıları: `lean_cert/` (`.lake/` hariç) + `certificates/` (`lrat_manifest.jsonl`, `ENCODER_AUDIT.md`, `383` `.zst` dosya: `245` `.lrat.zst` + `137` `.cnf.zst` + `1` `cubes.jsonl.zst`, `51,92 MB`; kaynak paket: `schur6_final_archive.tar.gz`). `2026-12-11` güncellemesiyle tüm sabit `/root/schur6` yolları temizlenip [verify_all_local.py](../scripts/verify_all_local.py), [reproduce_lrat.sh](../scripts/reproduce_lrat.sh) ve [LITERATURE_AND_NOVELTY_AUDIT.md](LITERATURE_AND_NOVELTY_AUDIT.md) eklendi.

---

## 6. Literatür Özgünlük Matrisi (`[NOVEL_THEOREM_CANDIDATE]` vs `[KNOWN_IN_LITERATURE]`)

Aralık 2026 literatürü (`seeds/refs/leaps-in-bounds/literature/bounds/{schur.csv, weak-schur.csv}`, `seeds/refs/schur-538/`, `seeds/refs/Schur-Number-6/`, Heule 2018, Robertson–Zeilberger / Schoen / Datskovsky) ve bu projenin bulguları dürüstçe aşağıdaki 4 kategoriye ayrılmıştır:

| Alan / Sonuç | Literatürdeki Bilinen Sınır | Bizim Doğrudan Kanıtımız | Durum Etiketi |
|---|---|---|---|
| **Standart $S(6)$ alt/üst & zincir sınırlar** | $538 \le S(6) \le 1836$; $S(7) \ge 1778$; $S(8) \ge 5845$; $S(11) \ge 204588$ (`mckenna-2026`, `amaru-2026`, `masbatin-2026a`) | `N <= 538 c = 0` yeniden üretildi (`200+` çeşitlendirilmiş tanık); `N >= 539 c = 0` henüz bulunamadı | `[KNOWN_IN_LITERATURE]` *(rekor kırılırsa yalnızca $R_6(3) \ge 541$ ve $S(11) \ge 204968$ iyileşir)* |
| **Zayıf Schur $WS(6)$** | **$650 \le WS(6) \le 3912$** (`rodrigo-2026`, `masbatin-2026a`) | `2x=z` tekil çelişkili `N = 539..541` `c = 1` boyamalarımız yalnızca $WS(6) \ge 541$ sınırında kalır | `[KNOWN_IN_LITERATURE]` *(sıfır özgünlük; hiçbir iddia yok)* |
| **Palindromik $PS(6)$ (`N = 538` vs `539`)** | $PS(5) = 160$ (`Heule18`); $PS(6) \ge 537$ (`CZL26`); `evolved_words.txt.gz` içinde `714 / 1.021` `M=539` palindromik `N=538` kelimesi | (1) `evolved_words` içinden saf Lean 4 `PS(6) >= 538` mührü; (2) **$3 \mid (539+1) \implies$ `M=540` üzerinde kesin palindrom $PS(6) \ne 539$ imkânsızlığı** (`180+180=360`) | `[KNOWN_IN_LITERATURE]` + temel `M=540` gözlemi *(temiz Lean 4 yan teoremi)* |
| **$S(5) = 160 \implies N = 537$ CnC & kaba `mod p`** | `evolve538/README.md`: `1.616` backdoor ile `N=537` tam kapanış; `N=539..540` için `mod {5,7,8,11,13}` `%0–%83` kısmi testler | `Wlog`/simetri kırması olmayan ham `S(5)=160` uzantısı zaten yapılmış; buna karşılık `M > 540` bükümlü çarpımsal ve non-modüler Frame-$g$ sınıfları yok | `[KNOWN_IN_LITERATURE]` *(ham $S(5)$ backdoor)* |
| **Bükümlü Çarpımsal `M ∈ [541..997]` & `M ∈ {541,571,601}` Tam CnC Kapanışı** | Literatürde standart $S(6)$ yalnızca `M = 538` veya dar `mod 538` kalıplarında incelendi; kaymış `M >= 541` simetrik WLOG tam taramaları yok | **`84`** bükümlü WLOG `UNSAT`: **`57/57` (`70/70` dal) Paket 2 + `M541 u=313 pi=5x1` (`1.485/1.485` küp + `3` ana + `10` alt-tautoloji) = `58` `[CERTIFIED_PROOF]`**; `M571`/`M601` dâhil kalan `26` `[SAT_UNSAT_COMPUTATIONAL]` | **`[NOVEL_THEOREM_CANDIDATE]`** |
| **Non-Modüler `--no-amo` CZL Frame-$g$ Tam Çürütmeleri** | CZL `arXiv:2610.31362` modüler şablonda kaldı | `Q ∈ [151..157], d ∈ {38..40}` için **`9 / 9` (%100) `cake_lpr` `[CERTIFIED_PROOF]`** (`98,09M` LRAT conf) + `K2` `60/60` & `L2` `162/162` `[CERTIFIED_PROOF]` | **`[NOVEL_THEOREM_CANDIDATE]`** |
| **Sonlu $k=6, N=539..541$ Almost-Schur (`c=1`) Yerel Katılık, Omurga & Çapa Yasaları** | Literatür yalnızca asimptotik $c_2(n) = n^2/22 + O(n)$ alt/üst sınırlarını çalışır; sonlu $N=539..541, k=6$ çok-havzalı `K`-flip katılığı yok | `882` havza kesin `K_unsat <= 65`; **`S1_BRIDGE`** (`2p vs 3p` katılığı), **`S2_MODP`** (`0 ∈ F` `%0` vs `%50` UNSAT) ve **`N=540/541` `z<=539` çöküşü** | **`[NOVEL_THEOREM_CANDIDATE]`** *(LRAT + yapısal ampirik yasa)* |

---

## 7. Derin Veri Madenciliği Bulguları (`N = 540/541`, `9.588` `N = 539 c = 1`, `43` De Novo `c = 0`, `S1/S2`)

Tüm taramalar çalışan `tmux: schur4n` oturumuna ve diskteki havuzlara dokunmadan salt-okunur olarak yapılmıştır (`2026-12-07 08:40Z` havuz kesiti; `08:43:05Z` `9.599` benzersiz `c = 1`):

### 7.1. `N = 540` ve `N = 541` `c = 1` Havuzlarının Şok Çöküşü (`0 / 2.594` `z > 539`)
- **`N = 540, c = 1` (`1.834` dosya / `1.832` benzersiz):** `2x = z`: `394` (`%21,5`), `x < y`: `1.440` (`%78,5`). **Tek çelişkinin `z > 539` olduğu dosya sayısı: `0 / 1.834`** (`[:539]` veya `[:538]` önekinden hiç `c = 0` çıkmadı!). Baskın üçlüler: `(14,271,285): 465`, `(7,272,279): 328`, `(9,9,18): 282`, `(17,282,299): 201`, `(5,273,278): 180`. `pal_full`: `[0,7901 .. 1,0000]` (medyan **`0,9084`**); baş eksenler `M = 556` (`653`), `551` (`508`), `581` (`311`), `548` (`143`); `M = 640: 0`. Sıralı `|C_i|` ortalaması: `[134,3, 108,6, 86,7, 77,8, 71,6, 61,2]` (`max = 162, min = 36`).
- **`N = 541, c = 1` (`760` dosya / `759` benzersiz):** `2x = z`: `596` (`%78,4`), `x < y`: `164` (`%21,6`). Burada da **`z > 539` sayısı `0 / 760`**! Havuz **yalnızca `2` eksene** (`M = 557`: `594`, `M = 548`: `166`) ve **yalnızca `4` tekil üçlüye** çökmüştür (`(8,8,16): 594`, `(6,271,277): 163`, `(3,3,6): 2`, `(2,273,275): 1`). `M = 557` üzerindeki `594` örneğin tamamında `263` çiftte `pal_full = 1,0000` (genel medyan **`0,9962`**); sıralı `|C_i|` ortalaması: `[134,2, 114,2, 80,6, 74,9, 71,0, 66,0]`.
- **Anlamı:** Yerel arama `N = 540` ve `541`'e çıktığında yeni `540/541` sınırında esnek bir çözüm oluşturamayıp `M ∈ [548..581]` kaymış ayna çekirdeklerine geri kilitlenmekte ve çelişkiyi zorunlu olarak küçük/orta sayılarda (`z <= 299`) patlatmaktadır.

### 7.2. `9.588` Benzersiz `N = 539, c = 1` Havza Haritası, `Op3_PR-valley` Köprüsü ve Kanonik RGS Omurgası

| Alt Havuz (`2026-12-07 08:40Z`) | Benzersiz | `2x=z` | `x<y` (`mid_twin`) | `pal_full` `[min..med]` | `M = 640` Payı | Ortalama Sıralı `\|C_i\|` |
|---|---:|---:|---:|---|---:|---|
| **`LEGACY`** (`c1_n539_...`) | `8.241` | `2.746` | `5.495` (`5.324 = %96,9`) | `0,3983 .. 0,8995` | `3.067 (%37,2)` | `[134,0, 102,9, 86,7, 77,0, 71,8, 66,6]` |
| **`DN_4M`** (Sıfır-DNA 4M/4M.1) | `379` | `328 (%86,5)` | `51` (`49 = %96,1`) | `0,6965 .. 0,9189` | `0 (%0,0)` | `[132,6, 111,5, 96,6, 79,6, 66,3, 52,4]` |
| **`4N_CROSS`** (`B_CROSS_PR`) | `893` | `727 (%81,4)` | `166` (`164 = %98,8`) | `0,5660 .. 0,8608` | `21 (%2,4)` | `[132,8, 107,7, 90,3, 77,3, 69,6, 61,3]` |
| **`4N_DN`** (`B_DENOVO_PAWS`) | `47` | `39 (%83,0)` | `8` (`8/8`) | `0,7383 .. 0,9132` | `0 (%0,0)` | `—` |
| **`4N_EXT`** (`B_EXTEND_538`) | `28` | `21 (%75,0)` | `7` (`7/7`) | `0,7297 .. 0,9027` | `0 (%0,0)` | `—` |
| **TOPLAM (`08:40Z` derin analiz)** | **`9.588`** | **`3.861 (%40,3)`** | **`5.727` (`5.552 = %96,9`)** | `—` | `3.088 (%32,2)` | *(Üst baskın `4N_CROSS` üçlüsü: `(3,3,6): 155`)* |

- **`Op3_PR-valley` Vadi Köprüsü İzolasyonu (`559` dosya):** `M = 640` oranı yalnızca **`3 / 559 (%0,5)`** ve `pal med = 0,8608`. `120` örneklemli Hamming mesafesinde `379` `DN_4M` havuzuna `med = 237,0 [40..368]`, `8.241` `LEGACY` havuzuna `med = 264,0 [52..400]` mesafededir (karşılaştırma `Op1_modp` `311` dosya: `M = 640` `%5,8`, DN'ye `med = 284`, Legacy'ye `med = 199`). Yani `Op3_PR-valley`, De Novo ve Legacy adaları arasında gerçek bir **ara geçit kümesi** açmıştır.
- **Kanonik RGS (İlk-Görülüş Renk Etiketleme) Omurga Entropisi (`9.588` benzersiz havza):**
  - Ortalama Shannon entropisi `mean H = 2,378` bit (maks `log2(6) = 2,585`).
  - Başlangıç kilidi: **`x = 1: %100,0` (`H = 0`)**, **`x = 2: %98,5` (`H = 0,111`)**, `x = 3: %47,2` (`H = 1,423`), **`x = 4: %59,2` (`H = 1,526`)**.
  - **Orta bölge yüksek katılık çekirdeği (`[216..267]`):** Baskın renk oranları `x = 264: %53,3`, `217: %51,8`, `256: %51,8`, `263: %51,5`, `267: %50,1` ve uçta `x = 538: %46,2`. Bölgesel ortalama entropi: `[1..50] = 2,172 | [51..200] = 2,422 | [201..350] = 2,347 | [351..500] = 2,429 | [501..539] = 2,401`. `[1..50]` ile `[201..350]` dışındaki tüm bantlarda yapı neredeyse tam karışmış durumdadır.
- **Sıfır-DNA `c = 0` (`43` dosya, `N = 520..532`) vs `evolved_words` (`N = 531..538`):** De Novo `c = 0` dizileri `N = 520..526` aralığında `pal min 0,8649 -> 0,9544` yükselip `N = 530..532`'de `19/19 (%100)` **`M = 533`** eksenine (`0,9394..0,9624`, `N = 532` medyan `0,9530`) çöker. Buna karşın `evolved_words` havuzunda `N = 537` (`375/450`, `med = 1,0000`, `min = 0,8843`) ve `N = 538` (`714/1.021`, `med = 1,0000`, `min = 0,9033`; `seeds/s6_538.txt`: `pal = 0,9480 @ M = 539`, `|C_i| = [134, 131, 85, 67, 63, 58]`) doğrudan %100 palindromik tepeye oturur.

### 7.3. Faz 4N Kapanış `S2_MODP` ve `S1_BRIDGE` Kilit Mekanizmaları (`logs/phase4n/front_n_a_t1.jsonl`)

*(`src/front_n_synthesis_sat.py:866-890`: `(x % p) ∈ res_slice` serbest bırakılır; tümleyeni `F = Z_p \ res_slice` sabit çekirdekte **kilitli** kalan çapa sınıflarıdır.)*

| Hat & Rejim (`front_n_a_t1.jsonl` Kapanışı) | Alt Grup / Çapa Türü | `UNSAT / Toplam` (`%`) | Medyan Çatışma / Süre & Mekanizma |
|---|---|---:|---|
| **`S2_MODP` (`p = 7, W_free = 462..463`)** | `0 ∈ F` (`0` kilitli) vs `0 ∉ F` (`0` serbest, `r != 0` kilitli) | `0/1 (%0,0)` vs **`10/10 (%100,0)`** | Tek `r != 0` dilimi kilitliyken anında çelişir *(Faz 5'te sertifikalandı)* |
| **`S2_MODP` (`p = 7, W_free = 474`)** | `0 ∈ F` (`0` kilitli) vs `0 ∉ F` (`0` serbest, `r != 0` kilitli) | **`0/6 (%0,0)`** vs **`24/34 (%70,6)`** | `0 (mod 7)` kilitliyken çelişki yumuşar; sıfırdan farklı çapa kilitliyken `%70,6 UNSAT` *(Faz 5 sertifikalı)* |
| **`S2_MODP` (`p = 13, W_free = 474`, `2` çapa)** | `0 ∈ F` (`0` kilitli) vs `doubling (r,2r)` / `non-doubling` / `sum_zero` (`0 ∉ F`) | **`0/46 (%0)`** vs `4/25 (%16)` / `55/122 (%45,1)` / `7/15 (%46,7)` | Aynı `W_free = 474`'te (`p = 7 + 13` toplam): **`0 ∈ F` (`0` kilitli) = `0/52 (%0,0)`**, **`0 ∉ F` (`0` serbest, `2r`-dışı çapa) = `79/156 (%50,6)`** (`0 ∉ F` tümü `83/181 = %45,9`; `W_free = 462`'de `0 ∈ F` `8/17`, `0 ∉ F` `56/62`) |
| **`S1_BRIDGE` (`avg_dom ~ 4,7..4,9`)** | `n_parents = 2` vs `n_parents = 3` | **`45/45 (%100)`–`115/118 (%97,5)`–`54/57 (%94,7)`** vs **`6/51 (%11,8)`–`6/158 (%3,8)`–`1/87 (%1,1)`** | `2-parent` birleşimi `~144` adet `\|D\|=1..2` katı düğüm bırakır (`10/10` Faz 5 `cake_lpr` sertifikalı, `avg_dom <= 4,866`); `3-parent` esnek `\|D\|∈{2,3}` düğümleri korur. |

---

## 8. İspatlanmamış Resmi Varsayımlar (`[CONJECTURE_UNPROVEN]`)

1. **Varsayım C1 (Orta-İkiz Çekirdek Katılığı):** Herhangi bir $N = 539, c = 1$ `x < y < z` tek-çelişkili boyamada çelişkinin `y + z = bestM` eksenine oturma olasılığı ~%97'dir (`5.552 / 5.727 = %96,9`), çünkü kaymış ayna ekseni `M` dışındaki tek serbestlik noktası çiftlerin merkezi `(y, z)` eklemindedir (`mid_twin` bozulduğu anda ek çelişki doğar).
2. **Varsayım C2 (Öbek-Üstü Çöküş / `z <= 539` Bariyeri):** `N >= 540` üzerine tırmanan `c = 1` yerel arama yörüngeleri `N = 539` sınırına yeni renk yerleştiremediği için sistematik olarak `M ∈ [548..581]` kaymış aynalarına sıkışır ve `c = 1` çelişkisini `z <= 299` içine iter (`2.594 / 2.594` `N=540/541` örneğinde `z > 539` hiç görülmemiştir).
3. **Varsayım C3 (`0 (mod p)` Toplamsal-Kapalılık İstisnası — Kod & Veri Düzeltmeli):** `N = 539` için seçilen küçük modül (`p ∈ {7, 13}`) üzerinde aynı serbest değişken bütçesi `W_free`'de tutulan bir alt-uzayda, yalnızca kendi içinde toplamsal kapalı alt-küme olan `0 (mod p)` dilimi sabit çekirdekte **kilitli tutulduğunda (`0 ∈ F`, yani `0 ∉ res_slice`)** kalan sınıfların serbestliği nedeniyle `UNSAT` zorlaması yumuşar (`W_free = 474`: **`0 / 52 (%0,0) UNSAT`**; `W_free = 462`: `8 / 17 = %47,1`); buna karşın **`0 (mod p)` serbest bırakılıp (`0 ∉ F`, yani `0 ∈ res_slice`)** `{r, 2r}` ikilemesi dışındaki sıfırdan farklı çapa sınıfları (`r, s != 0`) kilitlendiğinde `UNSAT` oranı `W_free = 474`'te **`79 / 156 (%50,6)`** seviyesine sıçrar (`0 ∉ F` toplamı `83 / 181 = %45,9`, `W_free = 462`'de `56 / 62 = %90,3`).
4. **Varsayım C4 (İki-Ebeveyn Domain Eşiği):** `6`-renkli iki `c = 1` havzanın nokta-bazlı domain birleşimi ($D(x) = \{c_1(x), c_2(x)\}$), `avg_dom >= 4,85` olsa bile `|D| <= 2` omurga çekirdeği (`x ∈ {1,2,4} ∪ [216..267]`, `~144` düğüm) nedeniyle `UNSAT` kalırken (`%94,7–%100`), üç-ebeveyn birleşimi (`|D| ∈ {2,3}`) aynı `avg_dom` değerinde faz geçişiyle zorluk eşiğini aşar (`%1,1–%11,8` T1 UNSAT).
5. **Varsayım C5 (Yarı-Palindromik Vadi Ayıracı):** Gerçek `c = 0` sıfır-DNA `N = 532` dizilerinin tamamı (`6/6`) `M = 533`'te `>= %94,4` aynaya çökerken, çapraz `Op3_PR-valley` operatörü `M = 640` tuzağını `%0,5` (`3/559`) seviyesine indirip De Novo ve Legacy arasında orta `pal_full = 0,8608` vadisinde yeni bir ara geçiş havuzu üretir.

---

## 9. Faz 5 + 5.1 (`Lean 4 + LRAT`) %100 Tamamlanan Kapanış Özeti

1. **Tamamlanan Saf Lean 4 Çekirdek Sertifikaları ([lean_cert/](../lean_cert/), `0 sorry`, `0 native_decide`):** `lake build` (`11/11` iş) bulutta başarıyla geçti: **`ps6_ne_539`** ($3 \mid 540$ analitik imkânsızlığı), **`ps6_ge_538`** (`evolved_words/ev0001`), **`denovo_b1_532` & `denovo_b3_526`**, ve **`schur1_ge_1 .. schur6_ge_538`** aksiyom raporu [AXIOMS_REPORT.txt](../lean_cert/AXIOMS_REPORT.txt) dosyasında mühürlendi.
2. **Tamamlanan `cake_lpr` LRAT Sertifikasyonu (`1.814 / 1.814` = `%100,0` `rc = 0`):** [ENCODER_AUDIT.md](../certificates/ENCODER_AUDIT.md) (`6/6 PASS`) sonrası [run_lrat_campaign.py](../scripts/run_lrat_campaign.py) ve [run_lrat_finish_51.py](../scripts/run_lrat_finish_51.py) ile Paket 1 (`242/242`), Paket 2 (`57/57` teorem = `70/70` dal), Paket 3 (`9/9` dev CZL Frame-$g$), Paket 4a (`3/3` ana tautoloji), Paket 4b (`1.485/1.485` küp; `14` `march_cu` saf alt-tautoloji + `224` alt-yaprak dâhil) ve Paket 5 (`5/5` yıldız havza) eksiksiz sertifikalandı.
3. **İleri Opsiyonel Hedefler (Planlı `1.814` Dışında Kalan Eski Arama Logları):** Planlı Paket 1–5 hedeflerinde `0` zaman aşımı kalmıştır; daha önceki Faz 4B/4C döneminden kalan `26` bükümlü (`M571`, `M601`, `A1`) ve Wave B `b6` çözücü-only `UNSAT` hedefi şu an duraklatılmıştır ve istenirse aynı boru hattıyla sertifikalanabilir.

---

## 10. İnternet Literatür Doğrulaması (2026-12-11) ve Yerel Tekrar Üretilebilirlik

1. **Çevrimiçi Öncelik (Priority) Denetimi (bkz. [LITERATURE_AND_NOVELTY_AUDIT.md](LITERATURE_AND_NOVELTY_AUDIT.md)):** `2026-12-11` tarihinde yapılan kapsamlı web taraması, yayımlanmış dünya rekorunun hâlen **`S(6) >= 538`** (McKenna, Kasım 2026, `Zenodo 10.5281/zenodo.23937655`) ve `CZL` (`arXiv:2610.31362`, `S(6) >= 537`) olduğunu; bunun yanında **`84` bükümlü çarpımsal simetri UNSAT teoremimizin (`58` `cake_lpr` LRAT sertifikalı)**, **`9/9` non-modüler `--no-amo` CZL çürütmemizin (`cake_lpr`)**, **sonlu $N=539..541, k=6$ Almost-Schur (`c=1`) yerel katılık (`882` havza, `5/5` LRAT `K`-flip yıldız havza, `43` De Novo `c=0` `max=532`) yasalarının** ve **Lean 4 çekirdek formalizasyonlarının (`ps6_ne_539`, `ps6_ge_538`, `denovo_b1_532`)** literatürde daha önce yayımlanmadığını doğrulamıştır. (Not: Palindromik $3 \mid M$ engeli temel modüler aritmetik olmakla birlikte bu projenin Lean 4 formel ispatı özgündür; standart $S(6) \ge 538$ rekoru ve $S_{\text{pd}}(6) \ge 538$ sınırları mevcut literatüre atfedilir.)
2. **Taşınabilir Yerel Doğrulama:** Tüm `/root/schur6` sabit yolları `src/` ve `scripts/` içinden kaldırılmıştır. Sıfır dış çözücü ile bütün tanıkların, `9.605`/`1.832`/`759` `c=1` havzalarının, `383` `zstd` kanıtının SHA-256 sağlama toplamlarının, Paket 4 cube-tautoloji eşleşmesinin, $S_6$ merkezleyici yörünge tamlığının (`720` permütasyon) ve `6/6` CNF üretecinin doğrulaması için:
   - `python3 scripts/verify_all_local.py`
   - `bash scripts/reproduce_lrat.sh` (veya LRAT binary replay olmadan `bash scripts/reproduce_lrat.sh --offline`)
3. **Yerel macOS Sınırlamaları (Şeffaf Beyan):** Bu yerel Mac ortamında `cadical` / `cake_lpr` kurulu olmadığından ikili LRAT tekrar-oynatımı yalnızca Linux/`cake_lpr` bulunan makinede çalışır; ayrıca `lean_cert/` paketi `leanprover/lean4:v4.35.0-rc3` ister (`SchurCore.lean:126` `Nat.eq_of_beq_eq_true`), bu makinedeki `v4.33.1` altında `elan` indirmesi kurumsal/sandbox `curl (60) SSL` hatasıyla engellendiği için yerel Lean derlemesi harici sertifikasız ortama bırakılmıştır.
