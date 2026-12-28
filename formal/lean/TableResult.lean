import TableProof
import Slices

namespace SparsePowers.Certificate.Sieve
open OMA.S_oeis_a365215 Orbit
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

def fit (q u inv i d e r c t v blocks pieces : ℕ) : Bool :=
  decide (1 < q ∧ 1 < u ∧ q*inv%u = 1 ∧ mass row.b i/q < u ∧ i ≤ 67 ∧
    table.getD i 0 ≤ 50 ∧ 0 < r ∧ 0 < c ∧ 0 < t ∧ 0 < v ∧
    d ≤ blocks*(r*c) ∧ e ≤ pieces*(t*v))

theorem assemble {p : MapData} {q u inv i d e r c t v blocks pieces : ℕ}
    (hs : span (sectionOK p q u inv i r c) 0 blocks)
    (hc : span (coverageAt p q u inv i t v) 0 pieces)
    (hf : fit q u inv i d e r c t v blocks pieces = true) : Exclusion i q u d e := by
  simp only [fit, decide_eq_true_eq] at hf
  obtain ⟨hq,hu,hinv,hsize,hi,hw,hr,hc',ht,hv,hd,he⟩ := hf
  intro Z hZ hwt j k hj hk hzq hzu
  have tab : table.getD i 0 = wt (3^i) := (small i (by omega)).symm
  have eqc : limit i = 50-wt (3^i) := by rw [limit,tab]
  have eqr : mass row.b i = 2^(limit i) * (3^i/2^row.b) := by
    rw [mass,limit,mul_comm]
  rw [← eqc] at hZ hwt hzq hzu
  rw [← eqr] at hZ hwt
  have h1 := slice_spec (ok := stage p q u inv (mass row.b i) (limit i))
    (a := 3^i) (b := row.b) (c := limit i) (P := row.p)
    (Nat.zero_lt_of_lt hq) hr hc' hs (lt_of_lt_of_le hj hd)
  rw [← hzq] at h1
  have h2 := slice_spec (ok := fun z => visit p u (mass row.b i/q) (z*inv%u) &&
    visit p u (mass row.b i/q) (z*inv%u+u))
    (a := 3^i) (b := row.b) (c := limit i) (P := row.p)
    (Nat.zero_lt_of_lt hu) ht hv hc (lt_of_lt_of_le hk he)
  rw [← hzu] at h2
  have hpass := stage_spec hu hinv hsize hZ h1 (Bool.and_eq_true_iff.mp h2)
  by_contra hpos
  have hfail := no_reject (tab.symm.trans_le hw) eqc eqr hZ hwt hpos
  simp [hfail] at hpass

#print axioms assemble
end SparsePowers.Certificate.Sieve
