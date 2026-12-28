import CarryBits
import Segment

namespace SparsePowers.Certificate.Sieve
open OMA.S_oeis_a365215 Orbit
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem bag_spec {B R c q A u t cap a : ℕ}
    (hm : member B t cap a = true)
    (hs : scanBag B R c q A u cap a = true)
    (hu : u ≤ t) : reject R c (A+q*(t-u)) = true := by
  induction cap generalizing a with
  | zero => simp [member] at hm
  | succ n ih =>
    simp only [member, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    simp only [scanBag, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hs
    rcases hm with h|⟨h,hd⟩
    · rw [h, Nat.add_one_sub_one] at hs
      exact (hs.resolve_left (by omega)).1.resolve_left (by omega)
    · have h0 : a%B ≠ 0 := by simpa using h
      exact ih hd (hs.resolve_left h0).2

lemma visited {p : MapData} {u H x b : ℕ} (h : visit p u H x = true)
    (hb : b*p.S < u) (h1 : (x-H)/p.S ≤ b) (h2 : b ≤ x/p.S) :
    member p.B (x-b*p.S) p.cap (bag p b) = true := by
  simp only [visit, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  have hh := h (b-(x-H)/p.S) (by omega)
  rw [Nat.add_sub_of_le h1] at hh
  exact hh.resolve_left (Nat.not_le_of_lt hb)

/-- If x = y+k with 0 ≤ k ≤ H, the bucket of y sees the offset x - floor(y/S) S.
Both x and x+u are checked, so the interval may wrap around the modulus. -/
lemma bucket_seen {p : MapData} {u H y k : ℕ} (hy : y < u)
    (hk : k ≤ H) (h : visit p u H (y+k) = true) :
    member p.B (y%p.S+k) p.cap (bag p (y/p.S)) = true := by
  have hb : y/p.S * p.S ≤ y := Nat.div_mul_le_self _ _
  have h1 : (y+k-H)/p.S ≤ y/p.S := Nat.div_le_div_right (by omega)
  have h2 : y/p.S ≤ (y+k)/p.S := Nat.div_le_div_right (by omega)
  have he := visited h (hb.trans_lt hy) h1 h2
  have hh : y%p.S + y/p.S*p.S = y := by rw [mul_comm]; exact Nat.mod_add_div _ _
  rwa [show y+k-y/p.S*p.S = y%p.S+k by omega] at he

lemma split_wrap {u x y k : ℕ} (hx : x < u) (hy : y < u) (hk : k < u)
    (h : y+k ≡ x [MOD u]) : y+k = x ∨ y+k = x+u := by
  by_cases hh : y+k < u
  · exact Or.inl (h.eq_of_lt_of_lt hh hx)
  · have ht := (Nat.sub_modulus_modEq_iff (Nat.le_of_not_lt hh)).mpr h
    have := ht.eq_of_lt_of_lt (by omega) hx
    exact Or.inr (by omega)

lemma key_eq {q u inv Z : ℕ} (hu : 1 < u) (hi : q*inv%u = 1) :
    (Z%q*inv%u) + Z/q ≡ Z%u*inv%u [MOD u] := by
  have hprod : q*inv ≡ 1 [MOD u] := hi.trans (Nat.mod_eq_of_lt hu).symm
  have hh := (Nat.mod_modEq (Z%q*inv) u).add (hprod.symm.mul_right (Z/q))
  rw [one_mul, mul_right_comm q inv (Z/q), ← add_mul, Nat.mod_add_div] at hh
  rw [Nat.mod_mul_mod]
  exact hh.trans (Nat.mod_modEq _ _).symm

theorem stage_spec {p : MapData} {q u inv R c Z : ℕ}
    (hu : 1 < u) (hi : q*inv%u = 1) (hr : R/q < u) (hz : Z ≤ R)
    (h : stage p q u inv R c (Z%q) = true)
    (hc : visit p u (R/q) (Z%u*inv%u) = true ∧ visit p u (R/q) (Z%u*inv%u+u) = true) :
    reject R c Z = true := by
  let y := Z%q*inv%u
  have hy : y < u := Nat.mod_lt _ (by omega)
  have hk : Z/q ≤ R/q := Nat.div_le_div_right hz
  have hh := split_wrap (Nat.mod_lt _ (by omega)) hy (hk.trans_lt hr) (key_eq hu hi)
  have hv : visit p u (R/q) (y+Z/q) = true := by
    rcases hh with h1|h1
    · rw [h1]; exact hc.1
    · rw [h1]; exact hc.2
  have hm := bucket_seen hy hk hv
  simp only [stage, Bool.or_eq_true, decide_eq_true_eq] at h
  have hs := h.resolve_left (Nat.not_lt_of_le ((Nat.mod_le _ _).trans hz))
  have result := bag_spec hm hs (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left, Nat.mod_add_div] at result
  exact result

#print axioms stage_spec

/-- A zero upper block is forced by simultaneous membership and weight.
The orbit periods used may be different at the two moduli. -/
def Exclusion (i q u d e : ℕ) : Prop :=
  let a := 3^i
  let c := 50-wt a
  let R := 2^c * (a/2^row.b)
  ∀ Z : ℕ, Z ≤ R → wt Z + wt (R-Z) ≤ 50 - wt (a%2^row.b) →
  ∀ j k : ℕ, j < d → k < e →
     Z%q = Dyadic.target a row.b c row.p q j →
     Z%u = Dyadic.target a row.b c row.p u k → Z = 0

end SparsePowers.Certificate.Sieve
