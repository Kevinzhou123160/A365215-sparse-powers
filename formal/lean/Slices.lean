import Segment

namespace SparsePowers.Certificate.Sieve
open OMA.S_oeis_a365215 Orbit
set_option maxHeartbeats 1000000

def slice (q g x rows cols : ℕ) (ok : ℕ → Bool) (h : ℕ) : Bool :=
  grid q g rows cols (x * binaryPow g (h*(rows*cols)) q % q)
    (fun _ s => ok (diff q x s))

def coverageAt (p : MapData) (q u inv i rows cols : ℕ) : ℕ → Bool :=
  slice u (binaryPow 3 row.p u) (factor (3^i) row.b (limit i) u)
    rows cols (fun z =>
      let x := z*inv%u
      let H := mass row.b i/q
      visit p u H x && visit p u H (x+u))

lemma slice_spec {q a b c P rows cols blocks j : ℕ} {ok : ℕ → Bool}
    (hq : 0 < q) (hr : 0 < rows) (hc : 0 < cols)
    (h : span (slice q (binaryPow 3 P q) (factor a b c q) rows cols ok) 0 blocks)
    (hj : j < blocks*(rows*cols)) :
    ok (Dyadic.target a b c P q j) = true := by
  let g := binaryPow 3 P q
  let x := factor a b c q
  let d := rows*cols
  have hd : 0 < d := Nat.mul_pos hr hc
  have hpart := h (j/d) ((Nat.div_lt_iff_lt_mul hd).mpr hj)
  rw [Nat.zero_add] at hpart
  have hg := grid_spec (x := x*binaryPow g (j/d*d) q%q) (Nat.mod_lt _ hq) hc hpart
    (j%d) (Nat.mod_lt _ hd)
  change ok (diff q x ((x*binaryPow g (j/d*d) q%q) * g^(j%d) % q)) = true at hg
  rw [binaryPow_eq, Nat.mul_mod_mod, Nat.mod_mul_mod,
    mul_assoc, ← pow_add, Nat.div_add_mod'] at hg
  rw [← diff_eq a b c P q j hq]
  exact hg

#print axioms slice_spec
end SparsePowers.Certificate.Sieve
