import BackChain

/-! A finite orbit test for the third and fourth doublings.
No primality or discrete-order assertions are required. -/

namespace SparsePowers.Certificate.Orbit
open OMA.S_oeis_a365215
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def walk (q g step : ℕ) (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, j, x => P j x && walk q g step P k (j+step) (x*g%q)

lemma walk_spec {q g step n j x : ℕ} {P : ℕ → ℕ → Bool}
    (hx : x < q) (h : walk q g step P n j x = true)
    (l : ℕ) (hl : l < n) : P (j+step*l) (x*g^l%q) = true := by
  induction n generalizing x j l with
  | zero => omega
  | succ n ih =>
    simp only [walk, Bool.and_eq_true] at h
    cases l with
    | zero => simpa only [mul_zero, add_zero, pow_zero, mul_one, Nat.mod_eq_of_lt hx] using h.1
    | succ l =>
      have hh := ih (Nat.mod_lt _ (Nat.zero_lt_of_lt hx)) h.2 l (by omega)
      rw [Nat.mod_mul_mod, mul_assoc, ← pow_succ', Nat.add_assoc,
          Nat.add_comm step, ← Nat.mul_succ] at hh
      exact hh

def grid (q g rows cols x : ℕ) (P : ℕ → ℕ → Bool) : Bool :=
  walk q (binaryPow g cols q) cols (walk q g 1 P cols) rows 0 x

theorem grid_spec {q g rows cols x : ℕ} {P : ℕ → ℕ → Bool}
    (hx : x < q) (hc : 0 < cols) (h : grid q g rows cols x P = true)
    (j : ℕ) (hj : j < rows*cols) : P j (x*g^j%q) = true := by
  have h1 := walk_spec hx h (j/cols) ((Nat.div_lt_iff_lt_mul hc).mpr hj)
  have h2 := walk_spec (Nat.mod_lt _ (Nat.zero_lt_of_lt hx)) h1 (j%cols) (Nat.mod_lt _ hc)
  rw [zero_add, one_mul, add_comm, Nat.mod_add_div, binaryPow_eq,
      ← Nat.mul_mod_mod x _ q, ← Nat.pow_mod,
      Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_mul] at h2
  rw [mul_assoc, ← pow_add, add_comm (cols*_), Nat.mod_add_div] at h2
  exact h2

def factor (a b c q : ℕ) : ℕ := (2^c*a*binaryPow (q/2+1) (b+1) q)%q
def diff (q x y : ℕ) : ℕ := (x+q-y)%q

lemma diff_eq (a b c p q j : ℕ) (hq : 0 < q) :
    diff q (factor a b c q)
      (factor a b c q * (binaryPow 3 p q)^j % q) = Dyadic.target a b c p q j := by
  let x := factor a b c q
  let v := 3^(p*j)
  have he : x * (binaryPow 3 p q)^j % q = x * (v%q) % q := by
    rw [binaryPow_eq, ← Nat.mul_mod_mod x _ q, ← Nat.pow_mod, ← pow_mul]
  change diff q x (x * (binaryPow 3 p q)^j % q) = _
  rw [he]
  have hy : x*(v%q)%q < q := Nat.mod_lt _ hq
  have hx : v%q < q := Nat.mod_lt _ hq
  let z := x+q-x*(v%q)%q
  let u := q+1-v%q
  have hh : z ≡ x*u [MOD q] := by
    apply (Nat.mod_modEq (x*(v%q)) q).add_left_cancel
    rw [show x*(v%q)%q+z = x+q by unfold z; omega, ← mul_add,
        show v%q+u = q+1 by unfold u; omega, mul_add, mul_one, Nat.add_comm (x*q)]
    exact Nat.add_modEq_right.trans (Nat.left_modEq_add_iff.mpr (dvd_mul_left q _))
  have hm : x ≡ 2^c*a*(q/2+1)^(b+1) [MOD q] := by
    unfold x factor
    rw [binaryPow_eq, Nat.mul_mod_mod]
    exact Nat.mod_modEq _ _
  exact hh.trans ((hm.mul_right u).trans (by rw [mul_right_comm]))

/-- The first orbit computes the only possible Z, since R < q.
Whenever it falls inside the allowed interval the second orbit is consulted. -/
def pair (p b q m n u e i : ℕ) : Bool :=
  if table.getD i 0 > 50 then true else
  let a := 3^i
  let c := 50 - table.getD i 0
  let R := mass b i
  let x := factor a b c q
  let y := factor a b c u
  decide (R < q) && grid q (binaryPow 3 p q) m n x fun j s =>
    let z := diff q x s
    decide (R < z) ||
      walk u (binaryPow 3 p u) 1 (fun k t =>
        decide (z%u ≠ diff u y t ∨ (z = 0 ∧ j = 0 ∧ k = 0))) e 0 y

def params (r : Row) (q m n u e : ℕ) : Bool :=
  decide (r.d = 2 ∧ 540 ≤ r.T ∧ 1 < q ∧ 1 < u ∧ 0 < m ∧ 0 < n ∧ 0 < e ∧
    r.f = Nat.lcm (m*n) e ∧
    binaryPow 2 (lastIndex+1) q = 1 ∧ binaryPow 2 (lastIndex+1) u = 1 ∧
    binaryPow 2 r.T q + 1 = q ∧ binaryPow 2 r.T u + 1 = u ∧
    binaryPow 3 (startPeriod*gain) q = 1 ∧ binaryPow 3 (startPeriod*gain) u = 1 ∧
    binaryPow 3 (r.p*(m*n)) q = 1 ∧ binaryPow 3 (r.p*e) u = 1)

#print axioms grid_spec
#print axioms diff_eq
end SparsePowers.Certificate.Orbit
