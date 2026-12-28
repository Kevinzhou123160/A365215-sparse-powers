import Orbit

namespace SparsePowers.Certificate.Orbit
open OMA.S_oeis_a365215
set_option maxHeartbeats 1600000

theorem pair_spec {p b q m n u e i Z j k : ℕ}
    (hq : 0 < q) (hu : 0 < u) (hn : 0 < n)
    (hi : i ≤ 67) (hw : wt (3^i) ≤ 50)
    (hc : pair p b q m n u e i = true)
    (hZ : Z ≤ 2^(50-wt (3^i)) * (3^i / 2^b))
    (hj : j < m*n) (hk : k < e)
    (hz : Z%q = Dyadic.target (3^i) b (50-wt (3^i)) p q j)
    (hz' : Z%u = Dyadic.target (3^i) b (50-wt (3^i)) p u k) :
    Z = 0 ∧ j = 0 ∧ k = 0 := by
  have htab : table.getD i 0 = wt (3^i) := (small i (by omega)).symm
  have he : mass b i = 2^(50-wt (3^i))*(3^i/2^b) := by rw [mass, htab, mul_comm]
  simp only [pair, htab, ite_eq_right (Nat.not_lt.mpr hw), Bool.and_eq_true,
      decide_eq_true_eq] at hc
  rw [← he] at hZ
  have h1 := grid_spec (x := factor (3^i) b (50-wt (3^i)) q) (Nat.mod_lt _ hq) hn hc.2 j hj
  rw [Nat.mod_eq_of_lt (hZ.trans_lt hc.1)] at hz
  rw [diff_eq _ _ _ _ _ _ hq, ← hz] at h1
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  have h2 := h1.resolve_left (Nat.not_lt_of_le hZ)
  have h3 := walk_spec (x := factor (3^i) b (50-wt (3^i)) u) (Nat.mod_lt _ hu) h2 k hk
  rw [zero_add, one_mul, diff_eq _ _ _ _ _ _ hu, ← hz'] at h3
  exact (of_decide_eq_true h3).resolve_left (not_not.mpr rfl)

private lemma plus {T q : ℕ} (h : binaryPow 2 T q + 1 = q) : q ∣ 2^T+1 := by
  rw [binaryPow_eq] at h
  have hh := (Nat.mod_modEq (2^T) q).symm.add_right 1
  rw [h] at hh
  exact Nat.modEq_zero_iff_dvd.mp (hh.trans Nat.modulus_modEq_zero)


theorem orbit_advances {r : Row} {q m n u e : ℕ}
    (hg : good r = true) (hp : params r q m n u e = true)
    (hall : (List.range 68).all (pair r.p r.b q m n u e) = true) :
    advances r := by
  intro i v D hi hw hD hT htest
  simp only [params, decide_eq_true_eq] at hp
  obtain ⟨hd, ht, hq, hu, hm, hn, he, hf, hqM, huM, hqL, huL,
    hqP, huP, hqd, hue⟩ := hp
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨_, _, hb, hb', _, _, hdiv, hlow, _⟩, _⟩, _⟩ := hg
  have hpow : 3^r.p ≡ 1 [MOD 2^r.b] :=
    pow_of_binary (Nat.one_lt_two_pow (Nat.ne_of_gt hb)) hlow
  have hper : r.p ∣ startPeriod * gain := (dvd_mul_right _ _).trans hdiv
  obtain ⟨Z, hZ, _, _, htarget, hz⟩ := double_lift_back ht hi rfl rfl hper hb' hpow htest hT hD
  have hzq := htarget q (m*n) (modulus_of_binary hq hqM) (plus hqL)
    (pow_of_binary hq hqP) (pow_of_binary hq hqd)
  have hzu := htarget u e (modulus_of_binary hu huM) (plus huL)
    (pow_of_binary hu huP) (pow_of_binary hu hue)
  have hc := List.all_eq_true.mp hall i (List.mem_range.mpr (by omega))
  obtain ⟨h0, h1, h2⟩ := pair_spec (Nat.zero_lt_of_lt hq) (Nat.zero_lt_of_lt hu)
    hn hi hw hc hZ (Nat.mod_lt v (Nat.mul_pos hm hn)) (Nat.mod_lt _ he) hzq hzu
  right
  rw [hd, mul_comm r.T, hf]
  exact ⟨hz h0, Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)⟩

#print axioms pair_spec
#print axioms orbit_advances
end SparsePowers.Certificate.Orbit
