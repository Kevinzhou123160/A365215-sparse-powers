import ThreeModuli

namespace SparsePowers.Certificate.Orbit
open OMA.S_oeis_a365215
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The MSB filter and the reconstruction of the quotient are two directions
of the same modular equation. -/
theorem recover {q u inv Z bound : ℕ}
    (hq : 0 < q) (hu : 1 < u) (hb : bound ≤ u)
    (hi : q*inv%u = 1) (hz : Z < bound*q) :
    Z / q < bound ∧
    backshift u inv (Z%u) (Z/q) = Z%q*inv%u ∧
    Z%q + q * offset u inv (Z%q) (Z%u) = Z := by
  have hqot := (Nat.div_lt_iff_lt_mul hq).mpr hz
  have hu' : 0 < u := by omega
  let x := Z%q*inv%u
  let y := Z%u*inv%u
  let k := Z/q
  have hx : x < u := Nat.mod_lt _ hu'
  have hy : y < u := Nat.mod_lt _ hu'
  have hk : k < u := hqot.trans_le hb
  have hprod : q*inv ≡ 1 [MOD u] := hi.trans (Nat.mod_eq_of_lt hu).symm
  have h : x+k ≡ y [MOD u] := by
    have h1 := (Nat.mod_modEq (Z%q*inv) u).add (hprod.symm.mul_right k)
    rw [one_mul, mul_right_comm q inv k, ← add_mul, Nat.mod_add_div] at h1
    unfold y
    rw [Nat.mod_mul_mod]
    exact h1.trans (Nat.mod_modEq _ _).symm
  have hx' : (y + u - k) % u = x := by
    have ho : y + u - k ≡ x [MOD u] := by
      apply Nat.ModEq.add_right_cancel' k
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.add_modEq_right.trans h.symm
    exact Eq.trans ho (Nat.mod_eq_of_lt hx)
  have hk' : (y + u - x) % u = k := by
    have ho : y + u - x ≡ k [MOD u] := by
      apply Nat.ModEq.add_right_cancel' x
      rw [Nat.sub_add_cancel (by omega), Nat.add_comm k x]
      exact Nat.add_modEq_right.trans h.symm
    exact Eq.trans ho (Nat.mod_eq_of_lt hk)
  refine ⟨hqot, hx', ?_⟩
  change Z%q + q * ((y + u - x)%u) = Z
  rw [hk']
  exact Nat.mod_add_div _ _

lemma allowed {u inv e bound y g mask k l : ℕ} (hy : y < u)
    (h : gate u inv e bound y g mask = true) (hk : k < bound) (hl : l < e) :
    bucket mask (backshift u inv (diff u y (y*g^l % u)) k) = true := by
  simp only [gate, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact by simp [bucket]
  · exact List.all_eq_true.mp (walk_spec hy h l hl) k (List.mem_range.mpr hk)

theorem triple_spec {p b q m n u e w f inv bound mask i Z j k l : ℕ}
    (hq : 0 < q) (hu : 1 < u) (hw : 0 < w) (hn : 0 < n)
    (hb : bound ≤ u) (hinv : q*inv%u = 1)
    (hi : i ≤ 67) (hwt : wt (3^i) ≤ 50)
    (hc : triple p b q m n u e w f inv bound mask i = true)
    (hZ : Z ≤ 2^(50-wt (3^i)) * (3^i / 2^b))
    (hj : j < m*n) (hk : k < e) (hl : l < f)
    (hzq : Z%q = Dyadic.target (3^i) b (50-wt (3^i)) p q j)
    (hzu : Z%u = Dyadic.target (3^i) b (50-wt (3^i)) p u k)
    (hzw : Z%w = Dyadic.target (3^i) b (50-wt (3^i)) p w l) :
    Z = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 := by
  have htab : table.getD i 0 = wt (3^i) := (small i (by omega)).symm
  have he : mass b i = 2^(50-wt (3^i))*(3^i/2^b) := by rw [mass, htab, mul_comm]
  simp only [triple, htab, ite_eq_right (Nat.not_lt.mpr hwt), Bool.and_eq_true,
      decide_eq_true_eq] at hc
  rw [← he] at hZ
  have hu' := Nat.zero_lt_of_lt hu
  obtain ⟨hb', hback, hre⟩ := recover hq hu hb hinv (hZ.trans_lt hc.1.1)
  have ht := allowed (y := factor (3^i) b (50-wt (3^i)) u)
    (Nat.mod_lt _ hu') hc.1.2 hb' hk
  rw [diff_eq _ _ _ _ _ _ hu', ← hzu, hback] at ht
  have h1 := grid_spec (x := factor (3^i) b (50-wt (3^i)) q)
    (Nat.mod_lt _ hq) hn hc.2 j hj
  rw [diff_eq _ _ _ _ _ _ hq, ← hzq, ht] at h1
  have hle := (Nat.mod_le Z q).trans hZ
  simp only [Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at h1
  have h2 := h1.resolve_left (Nat.not_lt_of_le hle)
  have h3 := walk_spec (x := factor (3^i) b (50-wt (3^i)) u)
    (Nat.mod_lt _ hu') h2 k hk
  rw [zero_add, one_mul, diff_eq _ _ _ _ _ _ hu', ← hzu, hre] at h3
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
  have h4 := h3.resolve_left (Nat.not_lt_of_le hZ)
  have h5 := walk_spec (x := factor (3^i) b (50-wt (3^i)) w)
    (Nat.mod_lt _ hw) h4 l hl
  rw [zero_add, one_mul, diff_eq _ _ _ _ _ _ hw, ← hzw] at h5
  exact (of_decide_eq_true h5).resolve_left (not_not.mpr rfl)
#print axioms triple_spec

private lemma plus {T q : ℕ} (h : binaryPow 2 T q + 1 = q) : q ∣ 2^T+1 := by
  rw [binaryPow_eq] at h
  have hh := (Nat.mod_modEq (2^T) q).symm.add_right 1
  rw [h] at hh
  exact Nat.modEq_zero_iff_dvd.mp (hh.trans Nat.modulus_modEq_zero)


theorem triple_advances {r : Row} {q m n u e w f inv bound : ℕ}
    (hg : good r = true) (hp : tripleParams r q m n u e w f inv bound = true)
    (hall : ∀ i : ℕ, i ≤ 67 → ∃ mask, triple r.p r.b q m n u e w f inv bound mask i = true) :
    advances r := by
  intro i v D hi hw hD hT htest
  simp only [tripleParams, decide_eq_true_eq] at hp
  obtain ⟨hd, ht, hq, hu, hw', hm, hn, he, hf', hbnd, hinv, hf,
    hqM, huM, hwM, hqL, huL, hwL, hqP, huP, hwP, hqd, hue, hwf⟩ := hp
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
  have hzw := htarget w f (modulus_of_binary hw' hwM) (plus hwL)
    (pow_of_binary hw' hwP) (pow_of_binary hw' hwf)
  obtain ⟨_, hc⟩ := hall i hi
  obtain ⟨h0, h1, h2, h3⟩ := triple_spec (Nat.zero_lt_of_lt hq) hu (Nat.zero_lt_of_lt hw')
    hn hbnd hinv hi hw hc hZ (Nat.mod_lt v (Nat.mul_pos hm hn)) (Nat.mod_lt _ he)
    (Nat.mod_lt _ hf') hzq hzu hzw
  right
  rw [hd, mul_comm r.T, hf]
  exact ⟨hz h0, Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero h1)
    (Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero h2) (Nat.dvd_of_mod_eq_zero h3))⟩

#print axioms triple_advances
end SparsePowers.Certificate.Orbit
