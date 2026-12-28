import Parameters
import a365.tail.CubicStatement
import a365.tail.OddBlocks

/-!
Apply the checked parameters to every row with d ≠ 2. The single cubic
row uses its sharper estimate. The four other rows use the cyclotomic
resultant bound.
-/

namespace SparsePowers.Certificate

open OMA.S_oeis_a365215 Finset OddLift

private theorem residue_pow (x n q : ℕ) : binaryPow x n q ≡ x^n [MOD q] := by
  rw [binaryPow_eq]
  exact Nat.mod_modEq _ _

private theorem power_one {x n q : ℕ} (h : binaryPow x n q = 1) :
    x^n ≡ 1 [MOD q] := by
  have e := (residue_pow x n q).symm
  rwa [h] at e

/-- Replacing either the base or any term by its checked residue leaves
the sum unchanged modulo q. -/
lemma geometric_check {T d q : ℕ}
    (h : ((List.range d).map (fun j => binaryPow (binaryPow 2 T q) j q)).sum % q = 0) :
    q ∣ ∑ i ∈ range d, (2^T)^i := by
  have aux (n : ℕ) :
      ((List.range n).map (fun j => binaryPow (binaryPow 2 T q) j q)).sum ≡
        (∑ i ∈ range n, (2^T)^i) [MOD q] := by
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [List.sum_range_succ, Finset.sum_range_succ]
      exact ih.add ((residue_pow _ _ _).trans ((residue_pow 2 T q).pow n))
  apply Nat.modEq_zero_iff_dvd.mp
  exact (aux d).symm.trans (by simpa [Nat.ModEq] using h)

/-- Extract the two upper digits in the three-block case. -/
lemma collapse_cubic (hc : cubic_statement) {q T R M : ℕ}
    (hq : 1 < q) (hR : R ≤ M)
    (hg : Nat.gcd (binaryPow 2 T q - 1) q = 1)
    (hp : 0 < binaryPow 2 T q)
    (he : (binaryPow 2 T q * binaryPow 2 T q + binaryPow 2 T q + 1)%q = 0)
    (hs : M^2 < q) : Collapse T 3 R q := by
  intro a ha hw
  have hu : a 0 + a 1 + a 2 = R := by
    simpa only [sum_range_succ, sum_range_zero, zero_add] using ha
  have hv : a 0 + a 1 * 2^T + a 2 * (2^T)^2 ≡ R [MOD q] := by
    simpa only [sum_range_succ, sum_range_zero, pow_zero, pow_one, mul_one, zero_add] using hw
  have hx : a 1 * 2^T + a 2 * (2^T)^2 ≡ a 1 + a 2 [MOD q] := by
    rw [← hu, add_assoc, add_assoc] at hv
    exact Nat.ModEq.add_left_cancel' _ hv
  have hb := residue_pow 2 T q
  have hz := ((hb.mul_left (a 1)).add ((hb.pow 2).mul_left (a 2))).trans hx
  obtain ⟨hx0, hy0⟩ := hc q _ M hq hg hp he hs (a 1) (a 2) (by omega) hz
  simpa only [sum_range_succ, sum_range_zero, pow_zero, pow_one, mul_one,
    zero_add, hx0, hy0, zero_mul, add_zero] using hu

private lemma listed_prime {d : ℕ} (h : d ∈ [7, 11, 17, 19]) : d.Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

private lemma final_divides {t q : ℕ} (h : binaryPow 2 (t+1) q = 1) :
    q ∣ modulus t := (power_one h).symm.dvd'

/-- Decode both non-doubling branches of highOK. -/
private lemma odd_collapse (hc : cubic_statement) (r : Row) (q R : ℕ)
    (hd : r.d ≠ 2) (hR : R ≤ r.R) (hh : highOK r q = true) :
    r.f = 1 ∧ q ∣ 2^(r.d*r.T)-1 ∧ q ∣ modulus lastIndex ∧
    binaryPow 3 r.p q = 1 ∧ Collapse r.T r.d R q := by
  simp only [highOK, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, hd, ite_false] at hh
  obtain ⟨⟨hq, _, hlast, _, htd, hpow⟩, hrest⟩ := hh
  have hqnew : q ∣ 2^(r.d*r.T)-1 := by
    rw [Nat.mul_comm r.d r.T]
    exact (power_one htd).symm.dvd'
  have hqfinal : q ∣ modulus lastIndex := final_divides hlast
  by_cases h3 : r.d = 3
  · rw [ite_eq_left h3, decide_eq_true_eq] at hrest
    obtain ⟨hf, hg, hp, he, hs⟩ := hrest
    rw [hf, mul_one] at hpow
    refine ⟨hf, hqnew, hqfinal, hpow, ?_⟩
    rw [h3]
    exact collapse_cubic hc hq hR hg hp he hs
  · rw [ite_eq_right h3, decide_eq_true_eq] at hrest
    obtain ⟨hf, hl, hs, he⟩ := hrest
    rw [hf, mul_one] at hpow
    refine ⟨hf, hqnew, hqfinal, hpow, ?_⟩
    apply collapse_of_norm (listed_prime hl) (geometric_check he)
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hR) _) hs

/-- Transport a test at an exponent period to all nonnegative multiples. -/
private lemma odd_test_at {D t i p v P q : ℕ}
    (htest : tests D (modPair t 111) (i+p*v) P 0)
    (hp : p ∣ P) (hq : q ∣ modPair t 111) (hpow : binaryPow 3 p q = 1) :
    D ≡ 3^i [MOD q] := by
  have hn : 0 < modPair t 111 := Nat.mul_pos (by positivity) (mod_pos t)
  have h3 := power_one hpow
  have hP : 3^(0+P) ≡ 3^0 [MOD q] := by
    obtain ⟨m, hm⟩ := hp
    rw [zero_add, hm, pow_mul, pow_zero]
    simpa only [one_pow] using h3.pow m
  apply (htest q (Nat.le_of_dvd hn hq) hq hP).trans
  rw [pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (h3.pow v).mul_left (3^i)

private lemma odd_tests {D t i p v P b q : ℕ}
    (htest : tests D (modPair t 111) (i+p*v) P 0)
    (hp : p ∣ P) (hb : b ≤ 111) (hq : q ∣ modulus t)
    (hpow2 : binaryPow 3 p (2^b) = 1) (hpowq : binaryPow 3 p q = 1) :
    D ≡ 3^i [MOD 2^b] ∧ D ≡ 3^i [MOD q] :=
  ⟨odd_test_at htest hp (dvd_mul_of_dvd_left (pow_dvd_pow 2 hb) _) hpow2,
   odd_test_at htest hp (dvd_mul_of_dvd_right hq _) hpowq⟩

/-- A non-doubling row of the certificate. The checked multiplier f=1
also supplies the divisibility needed for the exponent invariant. -/
theorem odd_row (hc : cubic_statement) (r : Row) (h : good r = true)
    (ht : 540 ≤ r.T) (hd : r.d ≠ 2) (i v D : ℕ)
    (hi : i ≤ 67) (hw : wt (3^i) ≤ 50) (hD : wt D ≤ 50)
    (hT : D ≡ 3^i [MOD 2^r.T - 1])
    (htest : tests D (modPair lastIndex 111) (i+r.p*v) (startPeriod*gain) 0) :
    D ≡ 3^i [MOD 2^(r.T*r.d) - 1] ∧ r.f ∣ v := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, hd2, _, hb, hR180, _, hper, hpow, hqs⟩, hhigh⟩, hmass⟩ := h
  have hi68 : i < 68 := Nat.lt_succ_of_le hi
  have heq : wt (3^i) = table.getD i 0 := small i hi68
  have hle : table.getD i 0 ≤ 50 := heq ▸ hw
  have hm := List.all_eq_true.mp hmass i (List.mem_range.mpr hi68)
  rw [ite_eq_right (not_lt_of_ge hle), Bool.and_eq_true, decide_eq_true_eq] at hm
  have hmass' : 2^(50-wt (3^i))*(3^i / 2^r.b) ≤ r.R := by
    rw [heq, mul_comm]
    exact hm.1
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil r.qs hqs
  have hu := List.all_eq_true.mp hhigh q hq
  obtain ⟨hf, hnew, hfinal, h3, hcoll⟩ := odd_collapse hc r q _ hd hmass' hu
  rw [hf, mul_one] at hper
  obtain ⟨hlo, hmod⟩ := odd_tests htest hper hb hfinal hpow h3
  have hbound : 2^180-1 ≤ 2^r.T-1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) _
  have ha : 3^i < 2^r.T-1 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hi)
      (lt_of_lt_of_le (by decide : (3:ℕ)^67 < 2^180-1) hbound)
  have hr := lt_of_le_of_lt hmass' (lt_of_lt_of_le hR180 hbound)
  refine ⟨?_, by rw [hf]; exact one_dvd _⟩
  rw [Nat.mul_comm r.T r.d]
  exact lift_of_collapse (by omega) (by omega) ha hlo hT (by omega)
    (by omega) hr hnew hmod hcoll

end SparsePowers.Certificate

#print axioms SparsePowers.Certificate.geometric_check
#print axioms SparsePowers.Certificate.collapse_cubic
#print axioms SparsePowers.Certificate.odd_row

