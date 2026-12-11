/-!
# Shared Kernel Checker for k-Color Schur and Palindromic Schur Witnesses

Mathlib-free pure Lean 4 core formalization inspired by A. McKenna's `SchurSix538.lean`
template (`decide +kernel`, zero `sorry`, zero `native_decide`).
-/

namespace SchurCert

/-- Extract the 1-indexed decimal digit at position `x` of an `n`-digit base-10 word `W`. -/
def letterAt (W n x : Nat) : Nat := W / 10 ^ (n - x) % 10

/-- Bitmask of indices `1 ≤ i ≤ m` assigned color `c`. -/
def classMask (f : Nat → Nat) (c : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => classMask f c m ||| (bif f (m + 1) == c then 1 <<< (m + 1) else 0)

/-- Verify that mask `M` contains no `x, y, x + y` up to `m`. -/
def noSum (M : Nat) : Nat → Bool
  | 0 => true
  | m + 1 =>
    (!M.testBit (m + 1) || (M &&& (M <<< (m + 1))) == 0) && noSum M m

/-- Verify all color classes `1 .. c` satisfy `noSum` up to `n`. -/
def allColorsNoSum (f : Nat → Nat) (n : Nat) : Nat → Bool
  | 0 => true
  | c + 1 => noSum (classMask f (c + 1) n) n && allColorsNoSum f n c

/-- Verify `1 ≤ f x ≤ k` for all `1 ≤ x ≤ m`. -/
def lettersInRange (k : Nat) (f : Nat → Nat) : Nat → Bool
  | 0 => true
  | m + 1 => (Nat.ble 1 (f (m + 1)) && Nat.ble (f (m + 1)) k) && lettersInRange k f m

/-- Combined Bool checker for `k`-colorings on `[1, n]`. -/
def checkSchur (k W n : Nat) : Bool :=
  lettersInRange k (letterAt W n) n && allColorsNoSum (letterAt W n) n k

/-- Palindromic symmetry checker `f x = f (n + 1 - x)` for `1 ≤ x ≤ m`. -/
def isPalWord (W n : Nat) : Nat → Bool
  | 0 => true
  | m + 1 => (letterAt W n (m + 1) == letterAt W n (n + 1 - (m + 1))) && isPalWord W n m

theorem testBit_classMask {f : Nat → Nat} {c m i : Nat} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hc : f i = c) : (classMask f c m).testBit i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [classMask, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : i ≤ m
    · exact Or.inl (ih h)
    · have hi : i = m + 1 := by omega
      subst hi
      refine Or.inr ?_
      simp [hc, Nat.testBit_shiftLeft]

theorem noSum_spec {M m x : Nat} (h : noSum M m = true) (hx1 : 1 ≤ x) (hxm : x ≤ m)
    (hbit : M.testBit x = true) : (M &&& (M <<< x)) = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [noSum, Bool.and_eq_true] at h
    by_cases hx : x ≤ m
    · exact ih h.2 hx
    · have hx' : x = m + 1 := by omega
      subst hx'
      simpa [hbit] using h.1

theorem not_both_of_land_eq_zero {M x y : Nat} (h : (M &&& (M <<< x)) = 0)
    (hy : M.testBit y = true) (hxy : M.testBit (x + y) = true) : False := by
  have hb := congrArg (fun K => Nat.testBit K (x + y)) h
  simp [Nat.testBit_and, Nat.testBit_shiftLeft, hy, hxy] at hb

theorem lettersInRange_spec {k : Nat} {f : Nat → Nat} {m x : Nat}
    (h : lettersInRange k f m = true) (hx1 : 1 ≤ x) (hxm : x ≤ m) :
    1 ≤ f x ∧ f x ≤ k := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [lettersInRange, Bool.and_eq_true, Bool.and_eq_true] at h
    by_cases hx : x ≤ m
    · exact ih h.2 hx
    · have hx' : x = m + 1 := by omega
      subst hx'
      exact ⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2⟩

theorem allColorsNoSum_spec {f : Nat → Nat} {n k c : Nat}
    (h : allColorsNoSum f n k = true) (hc1 : 1 ≤ c) (hck : c ≤ k) :
    noSum (classMask f c n) n = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [allColorsNoSum, Bool.and_eq_true] at h
    by_cases hc : c ≤ k
    · exact ih h.2 hc
    · have hc' : c = k + 1 := by omega
      subst hc'
      exact h.1

theorem checkSchur_sound {k W n : Nat} (h : checkSchur k W n = true) :
    (∀ x, 1 ≤ x → x ≤ n → 1 ≤ letterAt W n x ∧ letterAt W n x ≤ k) ∧
    (∀ x y, 1 ≤ x → 1 ≤ y → x + y ≤ n →
      ¬ (letterAt W n x = letterAt W n y ∧ letterAt W n y = letterAt W n (x + y))) := by
  rw [checkSchur, Bool.and_eq_true] at h
  have hrange : ∀ x, 1 ≤ x → x ≤ n → 1 ≤ letterAt W n x ∧ letterAt W n x ≤ k :=
    fun x hx1 hxn => lettersInRange_spec h.1 hx1 hxn
  refine ⟨hrange, ?_⟩
  intro x y hx1 hy1 hxyn hmono
  have hxrng := hrange x hx1 (by omega)
  have hns := allColorsNoSum_spec h.2 hxrng.1 hxrng.2
  have hsum := noSum_spec hns hx1 (by omega) (testBit_classMask hx1 (by omega) rfl)
  exact not_both_of_land_eq_zero hsum
    (testBit_classMask hy1 (by omega) hmono.1.symm)
    (testBit_classMask (by omega) hxyn (hmono.1.trans hmono.2).symm)

theorem isPalWord_spec {W n m x : Nat} (h : isPalWord W n m = true)
    (hx1 : 1 ≤ x) (hxm : x ≤ m) :
    letterAt W n x = letterAt W n (n + 1 - x) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [isPalWord, Bool.and_eq_true] at h
    by_cases hx : x ≤ m
    · exact ih h.2 hx
    · have hx' : x = m + 1 := by omega
      subst hx'
      exact Nat.eq_of_beq_eq_true h.1

/-- `Fin k` coloring decoded from base-10 word `W` of length `n`. -/
def colouring (k W n : Nat) (hk : 0 < k) (x : Nat) : Fin k :=
  ⟨(letterAt W n x - 1) % k, Nat.mod_lt _ hk⟩

theorem colouring_val {k W n : Nat} (hk : 0 < k) (h : checkSchur k W n = true)
    (x : Nat) (hx1 : 1 ≤ x) (hxn : x ≤ n) :
    (colouring k W n hk x).val + 1 = letterAt W n x := by
  have hb := (checkSchur_sound h).1 x hx1 hxn
  change (letterAt W n x - 1) % k + 1 = letterAt W n x
  have hlt : letterAt W n x - 1 < k := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

theorem colouring_schur {k W n : Nat} (hk : 0 < k) (h : checkSchur k W n = true) :
    ∀ x y : Nat, 1 ≤ x → 1 ≤ y → x + y ≤ n →
      ¬ (colouring k W n hk x = colouring k W n hk y ∧
         colouring k W n hk y = colouring k W n hk (x + y)) := by
  intro x y hx hy hxy hmono
  have h1 := colouring_val hk h x hx (by omega)
  have h2 := colouring_val hk h y hy (by omega)
  have h3 := colouring_val hk h (x + y) (by omega) hxy
  have hv12 : (colouring k W n hk x).val = (colouring k W n hk y).val :=
    congrArg Fin.val hmono.1
  have hv23 : (colouring k W n hk y).val = (colouring k W n hk (x + y)).val :=
    congrArg Fin.val hmono.2
  have hl12 : letterAt W n x = letterAt W n y := by omega
  have hl23 : letterAt W n y = letterAt W n (x + y) := by omega
  exact (checkSchur_sound h).2 x y hx hy hxy ⟨hl12, hl23⟩

theorem colouring_pal {k W n : Nat} (hk : 0 < k)
    (hpal : isPalWord W n n = true) :
    ∀ x : Nat, 1 ≤ x → x ≤ n →
      colouring k W n hk x = colouring k W n hk (n + 1 - x) := by
  intro x hx1 hxn
  apply Fin.ext
  have heq := isPalWord_spec hpal hx1 hxn
  change (letterAt W n x - 1) % k = (letterAt W n (n + 1 - x) - 1) % k
  rw [heq]

end SchurCert
