import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Repeated squaring with a kernel-checked link to ordinary Nat powers. -/
namespace SparsePowers

def powSteps : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, q => 1 % q
  | t+1, x, e, q =>
    let y := powSteps t (x*x % q) (e/2) q
    if e%2 = 0 then y else (x*y)%q

def binaryPow (x e q : ℕ) : ℕ := powSteps (e.log2 + 1) x e q

lemma powSteps_spec (t x e q : ℕ) (h : e < 2^t) :
    powSteps t x e q = x^e % q := by
  induction t generalizing x e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [powSteps, he]
  | succ t ih =>
    have hu : e/2 < 2^t := by rw [pow_succ] at h; omega
    simp only [powSteps, ih (x^2%q) _ hu, ← Nat.pow_mod, ← sq, ← pow_mul]
    split
    · rw [show 2*(e/2) = e by omega]
    · have hx : x^e = x * x^(2*(e/2)) := by
        rw [← pow_succ', show 2*(e/2)+1 = e by omega]
      rw [Nat.mul_mod_mod, ← hx]

theorem binaryPow_eq (x e q : ℕ) : binaryPow x e q = x^e % q :=
  powSteps_spec _ _ _ _ Nat.lt_log2_self

#print axioms binaryPow_eq
end SparsePowers
