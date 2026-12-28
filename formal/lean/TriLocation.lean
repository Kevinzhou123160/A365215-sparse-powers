import TriSlices
import TriProof

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve Certificate.Orbit
set_option maxHeartbeats 280000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

lemma first_window {x y : ℕ} (hx : 4 ≤ x) (hx' : x < 4+p₁) (hy : 4 ≤ y)
    (hy' : y < 4+p₁) (h : x ≡ y [MOD p₁]) : x = y :=
  Nat.le_antisymm (h.le_of_lt_add (by omega)) (h.symm.le_of_lt_add (by omega))

lemma location {i j v : ℕ} (h : Joined i j v) (hj : j ≤ 67) (hd : i ≠ j) :
    ∃ t, t < 969 ∧ crt i j = j + p₂*v + (p₂*32)*t ∧ ¬ (v = 0 ∧ t = 0) := by
  have hl := (mem_shortJ h hj).1
  obtain ⟨hb,hi,hj'⟩ := crt_spec h.first.upper (compatible h.matching)
  have hmod := Nat.mod_eq_of_modEq hj' (hj.trans_lt (by decide +kernel : 67 < p₂))
  have hle : j ≤ crt i j := hmod.symm.trans_le (Nat.mod_le _ _)
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_exists_eq_add hle).mp hj'.symm
  have h1 := ((Nat.mod_modEq n 32).symm.mul_left' p₂).add_left j
  rw [← hn] at h1
  have hk : key j v = key j (n%32) := by
    rw [← h.matching.2]
    exact (hi.symm.of_dvd (by decide +kernel : 34560 ∣ p₁)).trans
      (h1.of_dvd (by decide +kernel))
  have hv := key_injective h.matching.1 (Nat.mod_lt n (by decide : 0 < 32)) hk
  have he : crt i j = j + p₂*v + (p₂*32)*(n/32) := by
    rw [hn,hv,add_assoc,mul_assoc,← mul_add, Nat.mod_add_div]
  refine ⟨n/32,?_,he,?_⟩
  · rw [hn,numeric.2.2.2.2.2.2.1] at hb
    have lt : p₂*n < p₂*(32*969) := (Nat.le_add_left _ _).trans_lt hb
    have hne := Nat.lt_of_mul_lt_mul_left lt
    omega
  · rintro ⟨hv',ht⟩
    rw [hv',ht,mul_zero,mul_zero, add_zero, add_zero] at he
    apply hd
    rw [he] at hi
    exact first_window h.first.lower h.first.upper hl (hj.trans_lt (by decide)) hi.symm

lemma first_projection {i j v : ℕ} (h : Joined i j v) (hj : j ≤ 67) :
    (3^(crt i j) % modBoth)%n₁ = scan 107 10 i := by
  obtain ⟨_,hi,hj'⟩ := crt_spec h.first.upper (compatible h.matching)
  have hmod := Nat.mod_eq_of_modEq hj' (hj.trans_lt (by decide +kernel : 67 < p₂))
  have hle : j ≤ crt i j := hmod.symm.trans_le (Nat.mod_le _ _)
  obtain ⟨ha,hb,hc,hd⟩ := idx_spec 4 p₁ (crt i j) (by decide) ((mem_shortJ h hj).1.trans hle)
  have he := first_window ha hb h.first.lower h.first.upper (hd.symm.trans hi)
  have hm := power_eq p₁ 4 n₁ (idx 4 p₁ (crt i j)) ((crt i j-4)/p₁) ha period₁
  rw [← hc,he] at hm
  rw [modBoth,Nat.mod_mod_of_dvd _ (dvd_mul_right n₁ tri),scan,binaryPow_eq]
  exact hm

#print axioms location
#print axioms first_projection
end SparsePowers.FrontJoin.Triangle.Direct
