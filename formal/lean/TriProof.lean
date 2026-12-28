import TriData

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve Certificate.Orbit
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

lemma count_eq {x n : ℕ} (hx : wt x ≤ n) : count n x = wt x := by
  induction n generalizing x with
  | zero => simp [count, Nat.eq_zero_of_le_zero hx]
  | succ n ih =>
    rw [count]
    by_cases hb : x = 0
    · simp [hb]
    · have h := erase_step x hb
      rw [ite_eq_right hb, ih (by omega)]
      omega

lemma heavy_impossible {u r c x y z : ℕ} (he : r = 2^c*z)
    (hc : c = 50 - wt u - wt z) (hb : Budget u r x y) :
    heavy r c x y = false := by
  have hi := hb.inside
  have hw := hb.weight
  have h1 := carry_weight r (x+y) (r-(x+y)) 0 (by decide) (by omega)
  have h2 := carry_weight (x+y) x y 0 (by decide) rfl
  have hr : wt r = wt z := by rw [he,wt_shift]
  have hw' := wt_add (r ^^^ (x+y) ^^^ (r-(x+y))) (2^180*((x+y) ^^^ x ^^^ y))
  rw [wt_shift] at hw'
  rw [Nat.sub_sub] at hw
  have hc' : wt ((r ^^^ (x+y) ^^^ (r-(x+y))) + 2^180*((x+y) ^^^ x ^^^ y)) ≤ c := by omega
  simp only [heavy, clear_zero hc', ne_eq, not_true_eq_false, decide_false]

lemma inside_bound {x y r : ℕ} (hb : x+y ≤ r) :
    D*x+C*y+(D-C)*y ≤ D*r := by
  rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le numeric.2.1, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ hb

lemma cell_pass {x y r c h y₀ n k : ℕ}
    (he : D*x+C*y = h) (hi : x+y ≤ r)
    (hy : y = y₀ + D*k) (hk : k < n)
    (hp : cells r c h n y₀ = true) : heavy r c x y = true := by
  induction n generalizing y₀ k with
  | zero => omega
  | succ n ih =>
    have hy' : y₀ ≤ y := hy ▸ Nat.le_add_right _ _
    have h1 : C*y₀ ≤ h := (Nat.mul_le_mul_left _ hy').trans (he ▸ Nat.le_add_left _ _)
    have h2 : h+(D-C)*y₀ ≤ D*r := by
      rw [← he]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hy') _).trans (inside_bound hi)
    simp only [cells, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hp
    have hh := hp.resolve_left (by omega)
    cases k with
    | zero =>
      rw [mul_zero,add_zero] at hy
      rw [← hy,← he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ numeric.1] at hh
      exact hh.1
    | succ k =>
      rw [Nat.mul_succ, add_comm (D*k), ← add_assoc] at hy
      exact ih hy (by omega) hh.2

lemma cell_spec {x y r c h : ℕ} (he : D*x+C*y = h) (hi : x+y ≤ r)
    (hp : cells r c h (r/D+1) (h*J%D) = true) : heavy r c x y = true := by
  have h1 : h*J ≡ y [MOD D] := by
    rw [← he,add_mul,mul_assoc, mul_right_comm C y J]
    exact (Nat.ModEq.add (dvd_mul_right D (x*J)).modEq_zero_nat
      (numeric.2.2.1.mul_right y)).trans (by rw [one_mul, zero_add])
  have h2 : y/D < r/D+1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have h3 : y = h*J%D+D*(y/D) := by rw [show h*J%D = y%D from h1, Nat.mod_add_div]
  exact cell_pass he hi h3 h2 hp

lemma row_pass {x y r c h n k : ℕ}
    (he : D*x+C*y = h+tri*k) (hi : x+y ≤ r) (hk : k < n)
    (hp : rows r c n h = true) : heavy r c x y = true := by
  induction n generalizing h k with
  | zero => omega
  | succ n ih =>
    have hle : h ≤ D*r := by
      have hb := inside_bound hi
      omega
    simp only [rows, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hp
    have hh := hp.resolve_left (Nat.not_lt_of_le hle)
    cases k with
    | zero =>
      rw [mul_zero,add_zero] at he
      exact cell_spec he hi hh.1
    | succ k =>
      rw [Nat.mul_succ, add_comm (tri*k), ← add_assoc] at he
      exact ih he (by omega) hh.2

theorem row_spec {x y r c δ : ℕ} (hxy : x+(B+1)*y ≡ δ [MOD tri]) (hi : x+y ≤ r)
    (hp : rows r c (D*r/tri+1) (D*δ%tri) = true) : heavy r c x y = true := by
  have hm : D*x+C*y ≡ D*δ [MOD tri] := by
    have hh := hxy.mul_left D
    rw [Nat.mul_add, ← Nat.mul_assoc] at hh
    exact ((numeric.2.2.2.1.symm.mul_right y).add_left _).trans hh
  have he : D*x+C*y = D*δ%tri+tri*((D*x+C*y)/tri) := by
    rw [← show (D*x+C*y)%tri = D*δ%tri from hm, Nat.mod_add_div]
  have hk : (D*x+C*y)/tri < D*r/tri+1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right ((Nat.le_add_right _ _).trans (inside_bound hi)))
  exact row_pass he hi hk hp

#print axioms heavy_impossible
#print axioms row_spec
end SparsePowers.FrontJoin.Triangle.Direct
