import TriLocation

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve Certificate.Orbit
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

private lemma product (a b c d q : ℕ) :
    a*(b*c*d%q)%q = d*(a*b*c%q)%q := by
  rw [Nat.mul_mod_mod,Nat.mul_mod_mod,mul_comm d,← mul_assoc,← mul_assoc]

lemma delta_scaled (i j v : ℕ) :
    ((3^(crt i j)%modBoth%tri + tri - 3^j) *
      multiplier (parts j v).1 (spare j v (parts j v).2)) % tri =
      D * δ i j v % tri := by
  unfold δ delta multiplier modBoth
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left tri n₁), binaryPow_eq]
  exact product _ _ _ _ _

private lemma test_rows {A v p r c t X d x y : ℕ}
    (hd : ¬ (v = 0 ∧ t = 0)) (hw : wt (X%n₁) ≤ 50)
    (he : (X%tri+tri-A)*p%tri = D*d%tri)
    (hp : test A v p r c t X = true)
    (hc : x+(B+1)*y ≡ d [MOD tri]) (hi : x+y ≤ r) :
    heavy r c x y = true := by
  have hm : D*x+C*y ≡ D*d [MOD tri] := by
    have hh := hc.mul_left D
    rw [Nat.mul_add, ← Nat.mul_assoc] at hh
    exact ((numeric.2.2.2.1.symm.mul_right y).add_left _).trans hh
  have hle : D*d%tri ≤ D*r := by
    rw [← show (D*x+C*y)%tri = D*d%tri from hm]
    exact (Nat.mod_le _ _).trans ((Nat.le_add_right _ _).trans (inside_bound hi))
  simp only [test, he, clear_zero hw, Bool.or_eq_true,
    decide_eq_true_eq, Bool.and_eq_true] at hp
  apply row_spec hc hi
  exact hp.resolve_left (fun hh => hh.elim
    (fun h => h.elim hd (Nat.not_lt_of_le hle)) (fun h => h.2 rfl))

private lemma impossible_hits {A v p r c t X d u z : ℕ}
    (hd : ¬ (v = 0 ∧ t = 0)) (hw : wt (X%n₁) ≤ 50)
    (he : (X%tri+tri-A)*p%tri = D*d%tri)
    (hr : r = 2^c*z) (hc : c = 50 - wt u - wt z)
    (hp : test A v p r c t X = true) :
    Lattice.hits u r d = [] := by
  cases hh : Lattice.hits u r d with
  | nil => rfl
  | cons a l =>
    have hm : (a.1,a.2) ∈ Lattice.hits u r d := by rw [hh]; simp
    obtain ⟨hb,hxy⟩ := Lattice.mem_hits.mp hm
    have hf := heavy_impossible hr hc hb
    have ht := test_rows hd hw he hp hxy hb.inside
    rw [hf] at ht
    contradiction

lemma test_pass {i j v t : ℕ} (h : Joined i j v) (hj : j ≤ 67)
    (hd : ¬ (v = 0 ∧ t = 0))
    (hp : test (3^j) v (multiplier (parts j v).1 (spare j v (parts j v).2))
      (R j v) (spare j v (parts j v).2) t (3^(crt i j)%modBoth) = true) :
    hits i j v = [] := by
  have hl : wt ((3^(crt i j)%modBoth)%n₁) ≤ 50 := by
    rw [first_projection h hj]
    exact h.first.light
  exact impossible_hits (u := low j v) (z := (parts j v).2)
    hd hl (delta_scaled i j v) rfl rfl hp

#print axioms test_pass
end SparsePowers.FrontJoin.Triangle.Direct
