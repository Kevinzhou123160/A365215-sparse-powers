import Parameters
import a365.lattice.DoubleLift

/-! Link between the checked tail parameters and the arithmetic doubling lemma. -/

namespace SparsePowers.Certificate
open OMA.S_oeis_a365215

private lemma binary_one {x e q : ℕ} (h : binaryPow x e q = 1) :
    x^e ≡ 1 [MOD q] := by
  rw [binaryPow_eq] at h
  have hh := (Nat.mod_modEq (x^e) q).symm
  rw [h] at hh
  exact hh

private lemma table_wt {i : ℕ} (hi : i ≤ 67) : table.getD i 0 = wt (3^i) :=
  (small i (by omega)).symm

private lemma mass_eq (b i : ℕ) (hi : i ≤ 67) :
    mass b i = 2^(50-wt (3^i)) * (3^i / 2^b) := by
  rw [mass, table_wt hi, Nat.mul_comm]

/-- Compute the same residue as equation (11), using the expression checked
by classOK. The subtraction has no truncation because the subtrahend is < q. -/
private lemma checked_residue {q T : ℕ} (ht : 0 < T) (hq : q ∣ 2^T+1)
    (hodd : q%2 = 1) (a b c p j : ℕ) :
    let v := a * 2^c * binaryPow ((q+1)/2) (b+1) q % q
    let step := binaryPow 3 p q
    (v+q - (v*binaryPow step j q)%q)%q = Dyadic.target a b c p q j := by
  let v := a * 2^c * binaryPow ((q+1)/2) (b+1) q % q
  let u := (v*binaryPow (binaryPow 3 p q) j q)%q
  let z := v+q-u
  let x := 3^(p*j)
  have hpos : 0 < q := Nat.pos_of_dvd_of_pos hq (Nat.succ_pos _)
  have hu : u < q := Nat.mod_lt _ hpos
  have hu' : v*x ≡ u [MOD q] := by
    unfold u x
    rw [binaryPow_eq, binaryPow_eq, ← Nat.pow_mod, pow_mul, Nat.mul_mod_mod]
    exact (Nat.mod_modEq _ _).symm
  have hv : 2^(b+1)*v ≡ 2^c*a [MOD q] := by
    have hpow : binaryPow ((q+1)/2) (b+1) q ≡ (q/2+1)^(b+1) [MOD q] := by
      rw [show (q+1)/2 = q/2+1 by omega, binaryPow_eq]
      exact Nat.mod_modEq _ _
    have h1 := (Nat.mod_modEq _ q).trans (hpow.mul_left (a * 2^c))
    have h2 := h1.mul_left (2^(b+1))
    have hi := (Dyadic.inverse_two ht hq).pow (b+1)
    rw [mul_pow, one_pow] at hi
    rw [mul_left_comm (2^(b+1))] at h2
    exact h2.trans (by simpa only [mul_one, Nat.mul_comm a (2^c)] using hi.mul_left (a * 2^c))
  have hs : v*x + z ≡ v [MOD q] := by
    have h := hu'.add_right z
    rw [show u+z = v+q by unfold z; omega] at h
    exact h.trans Nat.add_modEq_right
  have hh := (hs.mul_left (2^(b+1))).trans hv
  rw [mul_add, ← mul_assoc] at hh
  have hx := (hv.symm.mul_right x).add_right (2^(b+1)*z)
  rw [mul_assoc (2^c)] at hx
  exact Dyadic.target_eq ht hq (hx.trans hh)

private lemma row_modulus {t q : ℕ} (h : binaryPow 2 (t+1) q = 1) :
    q ∣ modulus t := (binary_one h).symm.dvd'

private theorem row_aux (r : Row) (t P q : ℕ) (ht : 25920 ≤ r.T) (hd : r.d = 2)
    (i v D : ℕ) (hi : i ≤ 67) (hw : wt (3^i) ≤ 50) (hD : wt D ≤ 50)
    (hT : D ≡ 3^i [MOD 2^r.T - 1])
    (htest : tests D (modPair t 111) (i+r.p*v) (P) 0)
    (hf : 1 ≤ r.f) (hb : r.b ≤ 111) (hdp : r.p*r.f ∣ P)
    (hbin : binaryPow 3 r.p (2^r.b) = 1) (hqm : q ∈ r.qs)
    (hodd : q%2 = 1) (hqM : binaryPow 2 (t+1) q = 1) (hP : binaryPow 3 P q = 1)
    (hpf : binaryPow 3 (r.p*r.f) q = 1)
    (hsum : binaryPow 2 r.T q + 1 = q) (hR : r.T < 25920 ∨ r.R < q)
    (hall : ∀ x ∈ List.range 68,
      (if table.getD x 0 > 50 then true
       else decide (mass r.b x ≤ r.R) &&
         if r.T ≥ 25920 ∧ r.d = 2 ∧ r.f > 1 ∧ mass r.b x > 0 then
           r.qs.all (fun q => classOK r q x) else true) = true) :
    (D = 3^i) ∨ (D ≡ 3^i [MOD 2^(r.T*r.d) - 1] ∧ r.f ∣ v) := by
  have hp : r.p ∣ P := (dvd_mul_right r.p r.f).trans hdp
  have hper := binary_one hbin
  by_cases ha : 3^i < 2^r.b
  · -- The high word is empty, so this representative has already terminated.
    left
    have hn : 0 < modPair t 111 := Nat.mul_pos (by positivity) (mod_pos _)
    have hbits : 2^r.b ∣ modPair t 111 :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 hb) _
    have hlo := Dyadic.get_low_bits (i := i) (v := v) htest hn rfl rfl hp hbits hper
    have he : D % 2^r.b = 3^i := Eq.trans hlo (Nat.mod_eq_of_lt ha)
    apply finish (r.T-1) r.b D (3^i) (by omega) he _ (by omega)
    rwa [modulus, Nat.sub_add_cancel (by omega : 1 ≤ r.T)]
  right
  have hq : q ∣ 2^r.T + 1 := by
    rw [binaryPow_eq] at hsum
    have h := (Nat.mod_modEq (2^r.T) q).symm.add_right 1
    rw [hsum] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans Nat.modulus_modEq_zero)
  have htq : q ∣ modulus t := row_modulus hqM
  specialize hall i (List.mem_range.mpr (by omega))
  have htab : table.getD i 0 ≤ 50 := (table_wt hi).trans_le hw
  rw [ite_eq_right (Nat.not_lt.mpr htab)] at hall
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨hbound,hclasses⟩ := hall
  have hmq : mass r.b i < q := hbound.trans_lt (hR.resolve_left (by omega))
  rw [mass_eq r.b i hi] at hmq
  rw [hd, Nat.mul_comm r.T 2]
  refine double_lift_tail (p := r.p) (b := r.b) (i := i) (v := v)
    (by omega) hi rfl rfl hp hb hper htest hT hD htq hq (binary_one hP) hf
    (binary_one hpf) hmq ?_
  intro j hj hjf
  have hmass : 0 < mass r.b i := by
    rw [mass_eq r.b i hi]
    exact Nat.mul_pos (by positivity) (Nat.div_pos (Nat.le_of_not_gt ha) (by positivity))
  have hactive : r.T ≥ 25920 ∧ r.d = 2 ∧ r.f > 1 ∧ mass r.b i > 0 :=
    ⟨ht,hd,by omega,hmass⟩
  rw [ite_eq_left hactive] at hclasses
  have hclass := List.all_eq_true.mp hclasses q hqm
  simp only [classOK, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hclass
  have hc := hclass (j-1) (by omega)
  rw [Nat.sub_add_cancel hj, checked_residue (by omega : 0 < r.T) hq hodd,
    mass_eq r.b i hi, table_wt hi] at hc
  exact hc


/-- A checked tail doubling either closes the small representative or
advances both the digit modulus and the exponent period. -/
theorem double_row (r : Row) (h : good r = true) (ht : 25920 ≤ r.T) (hd : r.d = 2)
    (i v D : ℕ) (hi : i ≤ 67) (hw : wt (3^i) ≤ 50) (hD : wt D ≤ 50)
    (hT : D ≡ 3^i [MOD 2^r.T - 1])
    (htest : tests D (modPair lastIndex 111) (i+r.p*v) (startPeriod*gain) 0) :
    (D = 3^i) ∨ (D ≡ 3^i [MOD 2^(r.T*r.d) - 1] ∧ r.f ∣ v) := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hf,_,_,hb,_,_,hdp,hbin,hqs⟩,hhigh⟩,hall⟩ := h
  obtain ⟨q,hqm⟩ := List.exists_mem_of_ne_nil _ hqs
  specialize hhigh q hqm
  simp only [highOK, hd, beq_self_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hhigh
  obtain ⟨⟨_,hodd,hqM,hP,_,hpf⟩,hsum,hR⟩ := hhigh
  exact row_aux r lastIndex (startPeriod*gain) q ht hd i v D hi hw hD hT htest
    hf hb hdp hbin hqm hodd hqM hP hpf hsum hR hall

#print axioms double_row
end SparsePowers.Certificate

