import SchurCore

/-!
# Palindromic Schur Number 6 (`PS(6) ≠ 539` and `PS(6) ≥ 538`)

1. `no_strict_palindrome_of_three_dvd_M`: Elementary proof that for any `k ≥ 1`,
   `M ≥ 3` with `3 ∣ M`, there is no strict palindromic Schur-free coloring on `[1, M - 1]`.
   Corollary `ps6_ne_539`: For `M = 540 = 3 * 180`, no 6-coloring of `[1, 539]` is both
   Schur-free and palindromic (`c x = c (540 - x)`).
2. `ps6_ge_538`: Pure kernel (`decide +kernel`, `0 sorry`, `0 native_decide`) certificate
   for the `M = 539` palindromic `[1, 538]` witness `ev0001` from
   `seeds/refs/Schur-Number-6/evolve538/evolved_words.txt.gz`.
-/

namespace SchurCert.Palindrome

/-- Analytical theorem: whenever `3 ∣ M` (`M ≥ 3`), `(M/3) + (M/3) = 2M/3 = M - M/3`
    forces a monochromatic Schur triple in any palindromic `k`-coloring of `[1, M - 1]`. -/
theorem no_strict_palindrome_of_three_dvd_M {k M : Nat} (hM : 3 ≤ M) (hdvd : 3 ∣ M)
    (c : Nat → Fin k)
    (hpal : ∀ x, 1 ≤ x → x < M → c x = c (M - x)) :
    ¬ (∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ M - 1 → ¬ (c x = c y ∧ c y = c (x + y))) := by
  intro hschur
  rcases hdvd with ⟨m, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmlt : m < 3 * m := by omega
  have hsum_le : m + m ≤ 3 * m - 1 := by omega
  have heq : c m = c (3 * m - m) := hpal m hm1 hmlt
  have h2m : 3 * m - m = m + m := by omega
  rw [h2m] at heq
  exact hschur m m hm1 hm1 hsum_le ⟨rfl, heq⟩

/-- Corollary for `k = 6, M = 540` (`N = 539`): `PS(6) ≠ 539` with strict axis `M = 540`. -/
theorem ps6_ne_539 :
    ¬ ∃ c : Nat → Fin 6,
        (∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ 539 → ¬ (c x = c y ∧ c y = c (x + y))) ∧
        (∀ x, 1 ≤ x → x ≤ 539 → c x = c (540 - x)) := by
  rintro ⟨c, hschur, hpal⟩
  refine no_strict_palindrome_of_three_dvd_M (k := 6) (M := 540) (by decide) ⟨180, rfl⟩ c ?_ hschur
  intro x hx1 hxlt
  exact hpal x hx1 (by omega)

/-- Word `ev0001` from `evolved_words.txt.gz` (digits shifted +1 from `0..5` to `1..6`). -/
def wordPal538 : Nat := 1223452141314344221312151225332141315354251412331221315154522414131512255321513244422515125342213321415245151314423352215125352214141354552131216132345214131434412131216562131216134631416161626666131516463641616166626666161626666666666666666666666656666666666666666666666666666666666666666566666666666666666666666261616666266616161463646151316666261616141364316121312656121312144341314125432316121312554531414122535215122533244131515425141233122435215152244423151235522151314142254515131221332141524535131412335221512131224434131412543221

theorem check_pal538 : checkSchur 6 wordPal538 538 = true := by
  decide +kernel

theorem pal_pal538 : isPalWord wordPal538 538 538 = true := by
  decide +kernel

/-- Verified `PS(6) ≥ 538` witness: Schur-free AND `M = 539` palindromic on `[1, 538]`. -/
theorem ps6_ge_538 :
    ∃ c : Nat → Fin 6,
      (∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ 538 → ¬ (c x = c y ∧ c y = c (x + y))) ∧
      (∀ x, 1 ≤ x → x ≤ 538 → c x = c (539 - x)) :=
  ⟨colouring 6 wordPal538 538 (by decide),
   colouring_schur (by decide) check_pal538,
   fun x hx1 hxn => colouring_pal (by decide) pal_pal538 x hx1 hxn⟩

end SchurCert.Palindrome
