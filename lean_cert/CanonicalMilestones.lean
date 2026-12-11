import SchurCore

/-!
# Canonical Lower-Bound Milestones `S(1) ≥ 1 .. S(6) ≥ 538`

Literature Attribution:
- `S(1)≥1, S(2)≥4, S(3)≥13`: canonical small Schur witnesses (`leaps-in-bounds`).
- `S(4)≥44, S(5)≥160`: Baumert / Golomb / Fredricksen-Sweet / Heule (2018).
- `S(6)≥537`: Chen, Zhu, Long (`arXiv:2610.31362`, Oct 2026).
- `S(6)≥538`: Adam McKenna (`schur-538`, Nov 2026).
Note: This module independently re-verifies the witness strings in `decide +kernel`;
no novelty claim is made on `S(6)≥538`, `S(8)≥5845`, or `WS(6)≥650`.
-/

namespace SchurCert.Milestones

def wS1 : Nat := 1
def wS2 : Nat := 1221
def wS3 : Nat := 1221332331221
def wS4 : Nat := 14413333144122243312222221334422144133133441
def wS5 : Nat := 1223314241444233412213122143314441424133331512233125415445354255155555552155554554555512555555515524535445145213322151333314241444133412213122143324441424133221
def wS6_537 : Nat := 123412233441431422131213132413314443251422151235152535454535553532553255555355452355535322534414534221532151224122344413314221312131224134144332214321612341223344143142213151613641336646335662366556665643666656656666666666666666666666656666666666666666666666666666666666666666666666666666666666666666656666666666666666666666656656666346566655663266533646633146316151312241341443322143216123412233441431422131213122413314443221422151235122435414435223535553254553555552355235355535454535251532151224152344413314231312131224134144332214321
def wS6_538 : Nat := 1214532151415455221412131223442151413435231512441225413135322515141312233421314255522313123452214421513353131415524432213122432215151435332141216142453215141545512141216362141216145641516161626666141316564651614166626616161626666166616666666666666636616166666666666666666666666666666666666366666661666666161666666261666666266616666564656131416666261616156465416121412636121412156451415123542416121412335141515122342213122344255141313523151244122543213132255524131243322131415152235313145221442151325343141512443221312141225545141512354121

theorem check_s1 : checkSchur 1 wS1 1 = true := by decide +kernel
theorem check_s2 : checkSchur 2 wS2 4 = true := by decide +kernel
theorem check_s3 : checkSchur 3 wS3 13 = true := by decide +kernel
theorem check_s4 : checkSchur 4 wS4 44 = true := by decide +kernel
theorem check_s5 : checkSchur 5 wS5 160 = true := by decide +kernel
theorem check_s6_537 : checkSchur 6 wS6_537 537 = true := by decide +kernel
theorem check_s6_538 : checkSchur 6 wS6_538 538 = true := by decide +kernel

theorem schur1_ge_1 :
    ∃ c : Nat → Fin 1, ∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ 1 → ¬ (c x = c y ∧ c y = c (x + y)) :=
  ⟨colouring 1 wS1 1 (by decide), colouring_schur (by decide) check_s1⟩

theorem schur2_ge_4 :
    ∃ c : Nat → Fin 2, ∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ 4 → ¬ (c x = c y ∧ c y = c (x + y)) :=
  ⟨colouring 2 wS2 4 (by decide), colouring_schur (by decide) check_s2⟩

theorem schur3_ge_13 :
    ∃ c : Nat → Fin 3, ∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ 13 → ¬ (c x = c y ∧ c y = c (x + y)) :=
  ⟨colouring 3 wS3 13 (by decide), colouring_schur (by decide) check_s3⟩

theorem schur4_ge_44 :
    ∃ c : Nat → Fin 4, ∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ 44 → ¬ (c x = c y ∧ c y = c (x + y)) :=
  ⟨colouring 4 wS4 44 (by decide), colouring_schur (by decide) check_s4⟩

theorem schur5_ge_160 :
    ∃ c : Nat → Fin 5, ∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ 160 → ¬ (c x = c y ∧ c y = c (x + y)) :=
  ⟨colouring 5 wS5 160 (by decide), colouring_schur (by decide) check_s5⟩

theorem schur6_ge_537 :
    ∃ c : Nat → Fin 6, ∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ 537 → ¬ (c x = c y ∧ c y = c (x + y)) :=
  ⟨colouring 6 wS6_537 537 (by decide), colouring_schur (by decide) check_s6_537⟩

theorem schur6_ge_538 :
    ∃ c : Nat → Fin 6, ∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ 538 → ¬ (c x = c y ∧ c y = c (x + y)) :=
  ⟨colouring 6 wS6_538 538 (by decide), colouring_schur (by decide) check_s6_538⟩

end SchurCert.Milestones
