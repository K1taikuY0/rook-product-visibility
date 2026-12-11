import Std

namespace RookVisibility

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem IsPrime.dvd_mul {p x y : Nat} (prime : IsPrime p) (h : p ∣ x * y) :
    p ∣ x ∨ p ∣ y := by
  by_cases hx : p ∣ x
  · exact Or.inl hx
  · have hg : Nat.gcd p x = 1 := by
      rcases prime.2 _ (Nat.gcd_dvd_left p x) with one | same
      · exact one
      · exact False.elim (hx (same ▸ Nat.gcd_dvd_right p x))
    have hy := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
    exact Or.inr (by simpa [hg] using hy)

private theorem IsPrime.int_dvd_mul {p : Nat} {x y : Int} (prime : IsPrime p)
    (h : (p : Int) ∣ x * y) : (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have hNat := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at hNat
  exact (prime.dvd_mul hNat).imp Int.ofNat_dvd_left.mpr Int.ofNat_dvd_left.mpr

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

private theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

private theorem dvd_factorial {d n : Nat} (hd : 1 ≤ d) (h : d ≤ n) : d ∣ factorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases equal : d = n + 1
    · subst d
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

private theorem prime_divisor (n : Nat) (hn : 2 ≤ n) :
    ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases prime : IsPrime n
    · exact ⟨n, prime, Nat.dvd_refl n⟩
    · classical
      have factor : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro noFactor
        apply prime
        refine ⟨hn, fun d hd => ?_⟩
        by_cases one : d = 1
        · exact Or.inl one
        · exact Or.inr (Classical.byContradiction fun proper => noFactor ⟨d, hd, one, proper⟩)
      obtain ⟨d, hd, notOne, notN⟩ := factor
      have hle := Nat.le_of_dvd (by omega : 0 < n) hd
      have nonzero : d ≠ 0 := by
        intro zero
        simp [zero] at hd
        omega
      obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

theorem exists_large_prime (n : Nat) : ∃ p, n < p ∧ IsPrime p := by
  have pos := factorial_pos n
  obtain ⟨p, hp, hpd⟩ := prime_divisor (factorial n + 1) (by omega)
  refine ⟨p, ?_, hp⟩
  apply Classical.byContradiction
  intro notLarge
  have divides := dvd_factorial (d := p) (by have := hp.1; omega) (by omega : p ≤ n)
  have one : p ∣ 1 := by
    have delta := Nat.dvd_sub hpd divides
    have difference : factorial n + 1 - factorial n = 1 := by omega
    exact difference ▸ delta
  have leOne := Nat.le_of_dvd (by decide : 0 < 1) one
  have := hp.1
  omega

private def upper (p : Nat) {n : Nat} (i : Fin n) : Int := (i.val / p : Nat)
private def lower (p : Nat) {n : Nat} (i : Fin n) : Int := (i.val % p : Nat)

private def expression (p : Nat) {n : Nat} (i j : Fin n) : Int :=
  lower p i + lower p j - upper p i * upper p j

/-- Color of the cell with row digits `(a,b)` and column digits `(c,d)`
is the residue of `b + d - a*c` modulo `p`. -/
def residue (p : Nat) {n : Nat} (i j : Fin n) : Int :=
  expression p i j % p

private theorem dvd_sub_of_same_residue {p x y : Int} (same : x % p = y % p) :
    p ∣ x - y := by
  have hx := Int.emod_add_ediv x p
  have hy := Int.emod_add_ediv y p
  refine ⟨x / p - y / p, ?_⟩
  rw [Int.mul_sub]
  omega

private theorem eq_of_small_dvd_diff {p : Nat} {x y : Int}
    (hx : 0 ≤ x ∧ x < p) (hy : 0 ≤ y ∧ y < p) (hd : (p : Int) ∣ x - y) : x = y := by
  have natDvd := Int.ofNat_dvd_left.mp hd
  by_cases equal : x = y
  · exact equal
  · have positive : 0 < (x - y).natAbs := by omega
    have tooLarge := Nat.le_of_dvd positive natDvd
    omega

private theorem upper_small {p n : Nat} (hp : 0 < p) (hn : n ≤ p * p) (i : Fin n) :
    0 ≤ upper p i ∧ upper p i < p := by
  have hi := (Nat.div_lt_iff_lt_mul hp).mpr (Nat.lt_of_lt_of_le i.isLt hn)
  exact ⟨Int.ofNat_nonneg _, Int.ofNat_lt.mpr hi⟩

private theorem lower_small {p n : Nat} (hp : 0 < p) (i : Fin n) :
    0 ≤ lower p i ∧ lower p i < p :=
  ⟨Int.ofNat_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt i.val hp)⟩

private theorem digits_injective {p n : Nat} {i k : Fin n}
    (hi : upper p i = upper p k) (lo : lower p i = lower p k) : i = k := by
  have highDigits : i.val / p = k.val / p := Int.ofNat.inj hi
  have lowDigits : i.val % p = k.val % p := Int.ofNat.inj lo
  apply Fin.ext
  calc
    i.val = i.val % p + p * (i.val / p) := (Nat.mod_add_div i.val p).symm
    _ = k.val := by rw [lowDigits, highDigits, Nat.mod_add_div]

theorem rectangle_free {p n : Nat} (prime : IsPrime p) (hn : n ≤ p * p)
    (i k j l : Fin n) (hi : i ≠ k) (hj : j ≠ l)
    (same : residue p i j = residue p k l) :
    residue p i l ≠ residue p i j ∨ residue p k j ≠ residue p i j := by
  classical
  apply Classical.byContradiction
  intro both
  have right : residue p i l = residue p i j :=
    Classical.byContradiction fun h => both (Or.inl h)
  have below : residue p k j = residue p i j :=
    Classical.byContradiction fun h => both (Or.inr h)
  have hd1 : (p : Int) ∣ expression p i j - expression p k j :=
    dvd_sub_of_same_residue below.symm
  have hd2 : (p : Int) ∣ expression p i l - expression p k l :=
    dvd_sub_of_same_residue (right.trans same)
  have cross : (expression p i l - expression p k l) -
      (expression p i j - expression p k j) =
      (upper p i - upper p k) * (upper p j - upper p l) := by
    simp only [expression, Int.sub_mul, Int.mul_sub]
    omega
  have multiply := cross ▸ Int.dvd_sub hd2 hd1
  have hp : 0 < p := by have := prime.1; omega
  rcases prime.int_dvd_mul multiply with row | column
  · have equal := eq_of_small_dvd_diff (upper_small hp hn i) (upper_small hp hn k) row
    have delta : expression p i j - expression p k j = lower p i - lower p k := by
      simp only [expression, equal]
      omega
    exact hi (digits_injective equal
      (eq_of_small_dvd_diff (lower_small hp i) (lower_small hp k) (delta ▸ hd1)))
  · have equal := eq_of_small_dvd_diff (upper_small hp hn j) (upper_small hp hn l) column
    have delta : expression p i j - expression p i l = lower p j - lower p l := by
      simp only [expression, equal]
      omega
    have hd : (p : Int) ∣ expression p i j - expression p i l :=
      dvd_sub_of_same_residue right.symm
    exact hj (digits_injective equal
      (eq_of_small_dvd_diff (lower_small hp j) (lower_small hp l) (delta ▸ hd)))

end RookVisibility
