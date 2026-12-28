import TableResult

namespace SparsePowers.Certificate.Sieve
open Orbit
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def valid (r : Row) (q d : ℕ) : Bool :=
  decide (1 < q ∧ 0 < d ∧ binaryPow 2 (lastIndex+1) q = 1 ∧
    binaryPow 2 r.T q + 1 = q ∧ binaryPow 3 (startPeriod*gain) q = 1 ∧
    binaryPow 3 (r.p*d) q = 1)

def exactOrder (r : Row) (q d m n : ℕ) : Bool :=
  valid r q d && decide (0 < n ∧ d ≤ m*n) &&
    grid q (binaryPow 3 r.p q) m n 1
      (fun j v => decide (v = 1 → j < d → j = 0))

private theorem period_forces {p q d m n : ℕ}
    (hq : 1 < q) (hd : 0 < d) (hn : 0 < n) (hdm : d ≤ m*n)
    (hpd : 3^(p*d) ≡ 1 [MOD q])
    (hg : grid q (binaryPow 3 p q) m n 1
      (fun j v => decide (v = 1 → j < d → j = 0)) = true)
    (v : ℕ) (hv : 3^(p*v) ≡ 1 [MOD q]) : d ∣ v := by
  have hr := (Dyadic.reduce_power (v := v) hpd).symm.trans hv
  have hj := Nat.mod_lt v hd
  have ht := grid_spec hq hn hg (v%d) (hj.trans_le hdm)
  rw [one_mul, binaryPow_eq, ← Nat.pow_mod, ← pow_mul] at ht
  exact Nat.dvd_of_mod_eq_zero ((of_decide_eq_true ht)
    (Eq.trans hr (Nat.mod_eq_of_lt hq)) hj)

private lemma cancel_three {q a z F : ℕ} (hz : 0 < F) (hp : 3^F ≡ 1 [MOD q])
    (h : 3^a ≡ 3^(a+z) [MOD q]) : 3^z ≡ 1 [MOD q] := by
  have h1 : 3*3^(F-1) ≡ 1 [MOD q] := by
    rwa [← pow_succ', Nat.sub_add_cancel hz]
  have hc := (Nat.coprime_of_mul_modEq_one _ h1).symm.pow_right a
  rw [pow_add] at h
  exact Nat.ModEq.cancel_left_of_coprime hc (by simpa only [mul_one] using h.symm)

private lemma divisor_plus {T q : ℕ} (h : binaryPow 2 T q + 1 = q) : q ∣ 2^T+1 := by
  rw [binaryPow_eq] at h
  have hh := (Nat.mod_modEq (2^T) q).symm.add_right 1
  rw [h] at hh
  exact Nat.modEq_zero_iff_dvd.mp (hh.trans Nat.modulus_modEq_zero)


private lemma length_dvd {q T : ℕ} (h : q ∣ 2^T+1) : q ∣ 2^(2*T)-1 := by
  have hz := h.modEq_zero_nat.mul_left (2^T)
  rw [mul_add, mul_one, mul_zero, ← pow_two] at hz
  have h1 : 0 ≡ 1+2^T [MOD q] := by rw [add_comm]; exact h.zero_modEq_nat
  rw [Nat.mul_comm 2 T, pow_mul]
  exact (Nat.ModEq.add_right_cancel' (2^T) (hz.trans h1)).symm.dvd'

private lemma get_final {t P q D K : ℕ}
    (hq : 1 < q) (hlast : binaryPow 2 (t+1) q = 1)
    (hgain : binaryPow 3 P q = 1)
    (htest : tests D (modPair t 111) K P 0) : D ≡ 3^K [MOD q] := by
  have hm : q ∣ modPair t 111 := dvd_mul_of_dvd_right (modulus_of_binary hq hlast) _
  exact Dyadic.read_test htest (Nat.mul_pos (by decide) (mod_pos _)) hm (pow_of_binary hq hgain)

lemma extract_order {r : Row} {q d m n i v D : ℕ} (h : exactOrder r q d m n = true)
    (hnew : D ≡ 3^i [MOD 2^(2*r.T)-1])
    (htest : tests D (modPair lastIndex 111) (i+r.p*v) (startPeriod*gain) 0) :
    d ∣ v := by
  simp only [exactOrder, valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq, hd, hlast, hplus, hgain, hp⟩, hn, hdm⟩, hg⟩ := h
  have hfull := pow_of_binary hq hgain
  have he := get_final hq hlast hgain htest
  have hh := (hnew.of_dvd (length_dvd (divisor_plus hplus))).symm.trans he
  exact period_forces hq hd hn hdm (pow_of_binary hq hp) hg v (cancel_three (by decide) hfull hh)

def shortQ : ℕ := 60805653094361729
def shortU : ℕ := 8369281
def longQ : ℕ := 508899597135232825646849
def longU : ℕ := 4278255361

theorem parameters :
    valid row shortQ 727 = true ∧ valid row shortU 1453 = true ∧
    valid row longQ 1056331 = true ∧ valid row longU 65537 = true ∧
    row.d = 2 ∧ 540 ≤ row.T ∧ row.f = Nat.lcm 727 (Nat.lcm 1453 65537) := by
  decide +kernel

theorem orders :
    exactOrder row 6281281 727 3 256 = true ∧
    exactOrder row 8369281 1453 6 256 = true ∧
    exactOrder row 4278255361 65537 257 256 = true := by
  decide +kernel

#print axioms extract_order
#print axioms parameters
#print axioms orders
end SparsePowers.Certificate.Sieve
