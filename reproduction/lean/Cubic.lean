import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Sharp cubic bound for three equal blocks. No primality assumption on q. -/
namespace SparsePowers.Certificate

theorem cubic (q L R : ℕ) (hq : 1 < q) (hg : Nat.gcd (L-1) q = 1)
    (hl : 0 < L) (hroot : (L*L+L+1)%q = 0) (hr : R^2 < q)
    (x y : ℕ) (hs : x+y ≤ R) (hxy : x*L+y*L^2 ≡ x+y [MOD q]) :
    x = 0 ∧ y = 0 := by
  let a := x+y*(L+1)
  let n := x^2+x*y+y^2
  have ha : a ≡ 0 [MOD q] := by
    apply Nat.ModEq.cancel_left_of_coprime (show Nat.gcd q (L-1) = 1 by
      rw [Nat.gcd_comm, hg])
    apply Nat.ModEq.add_right_cancel' (x+y)
    rw [mul_zero, zero_add]
    have id : (L-1)*a + (x+y) = x*L + y*L^2 := by
      unfold a
      cases L with
      | zero => omega
      | succ t => rw [Nat.add_one_sub_one]; ring
    rwa [id]
  have hc : L*L+L+1 ≡ 0 [MOD q] := by simpa [Nat.ModEq] using hroot
  have hnorm : n ≡ 0 [MOD q] := by
    apply (ha.mul_right (y*L)).add_right_cancel
    rw [show n+a*(y*L) = a*x + y^2*(L*L+L+1) by unfold n a; ring]
    simpa only [zero_mul, mul_zero, zero_add] using (ha.mul_right x).add (hc.mul_left (y^2))
  have hn : n < q := by
    have hh : n + x*y = (x+y)^2 := by unfold n; ring
    exact lt_of_le_of_lt ((Nat.le_add_right n (x*y)).trans
      (hh.trans_le (Nat.pow_le_pow_left hs 2))) hr
  have hz := hnorm.eq_of_lt_of_lt hn (by omega)
  unfold n at hz
  have ex : x^2 = 0 := by omega
  have ey : y^2 = 0 := by omega
  exact ⟨by simpa using ex, by simpa using ey⟩

#print axioms cubic
end SparsePowers.Certificate
