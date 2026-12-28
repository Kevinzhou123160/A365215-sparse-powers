import Buckets

namespace SparsePowers.Certificate.Sieve
set_option maxHeartbeats 2000000

lemma bit_parity (x : ℕ) : x%2 = 0 ∨ x%2 = 1 := by omega

lemma mask_digit (x y n c : ℕ) (hc : c ≤ 1) (h : x+y+c = n) :
    (n ^^^ x ^^^ y)%2 = c := by
  have hh : (n ^^^ x ^^^ y)%2 = 1 ↔ c = 1 := by
    rw [Nat.xor_mod_two_eq_one, Nat.xor_mod_two_eq_one]
    omega
  omega

/-- Popcount loss equals the weight of the input carry mask. The doubled
term for an external carry accounts for bit zero of that mask. -/
theorem carry_weight (n x y c : ℕ) (hc : c ≤ 1) (h : x+y+c = n) :
    wt x + wt y + 2*c = wt n + wt (n ^^^ x ^^^ y) := by
  induction n using Nat.strong_induction_on generalizing x y c with
  | ind n ih =>
    by_cases hz : n = 0
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      have he : c = 0 := by omega
      simp [hx,hy,hz,he]
    let d := (x%2+y%2+c)/2
    have hd : d ≤ 1 := by unfold d; omega
    have hs : x/2 + y/2 + d = n/2 := by unfold d; omega
    have hu := ih (n/2) (by omega) (x/2) (y/2) d hd hs
    rw [step x, step y, step n, step (n ^^^ x ^^^ y), mask_digit x y n c hc h,
        Nat.xor_div_two, Nat.xor_div_two]
    unfold d at *
    omega

theorem erase_step (x : ℕ) (hx : x ≠ 0) : wt x = wt (erase x) + 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [step x, step (erase x), erase, Nat.and_div_two]
    have he : (x &&& (x-1)) % 2 = 0 := by
      have hh := @Nat.and_mod_two_eq_one x (x-1)
      omega
    rw [he, add_zero]
    rcases bit_parity x with h|h
    · have hh := ih (x/2) (by omega) (by omega)
      rwa [show (x-1)/2 = x/2-1 by omega, h, add_zero]
    · rw [show (x-1)/2 = x/2 by omega, Nat.and_self, h]

lemma clear_zero {c x : ℕ} (h : wt x ≤ c) : clear c x = 0 := by
  induction c generalizing x with
  | zero =>
    by_cases hx : x = 0
    · simp [clear, hx]
    · have := erase_step x hx
      omega
  | succ c ih =>
    rw [clear]
    apply ih
    by_cases hx : x = 0
    · simp [erase, hx]
    · have := erase_step x hx
      omega


theorem no_reject {R Z a b c : ℕ} (ha : wt a ≤ 50) (hc : c = 50 - wt a)
    (hr : R = 2^c * (a / 2^b)) (hz : Z ≤ R)
    (hw : wt Z + wt (R-Z) ≤ 50 - wt (a%2^b))
    (hp : Z ≠ 0) : reject R c Z = false := by
  have hh := carry_weight R Z (R-Z) 0 (by decide) (by omega)
  have ht : wt R = wt (a / 2^b) := by rw [hr, wt_shift]
  have hs := wt_split b a
  have hmask : wt (R ^^^ Z ^^^ (R-Z)) ≤ c := by omega
  simp [reject, Nat.not_lt_of_le hz, hp, clear_zero hmask]

#print axioms no_reject
end SparsePowers.Certificate.Sieve
