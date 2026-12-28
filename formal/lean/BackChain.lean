import Parameters
import a365.lattice.DoubleLift

/-!
The finite residual condition for the first four rows uses only
representatives i, the single upper block Z and one residue j < f.
All tests apply simultaneously to that one block.
-/
namespace SparsePowers.Certificate
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

def intervalCheck (r : Row) : Prop :=
  ∀ (i : ℕ), i ≤ 67 → wt (3^i) ≤ 50 →
  let a := 3^i
  let c := 50 - wt a
  let R := 2^c * (a / 2^r.b)
  ∀ j : ℕ, j < r.f → ∀ Z : ℕ, Z ≤ R →
    wt Z + wt (R-Z) ≤ 50 - wt (a % 2^r.b) →
    (∀ q ∈ r.qs, Z % q = Dyadic.target a r.b c r.p q j) → Z = 0 ∧ j = 0

def FourChecks : Prop := ∀ r ∈ steps.take 4, intervalCheck r

def advances (r : Row) : Prop :=
  ∀ (i v D : ℕ), i ≤ 67 → wt (3^i) ≤ 50 → wt D ≤ 50 →
    D ≡ 3^i [MOD 2^r.T - 1] →
    tests D (modPair lastIndex 111) (i+r.p*v) (startPeriod*gain) 0 →
    D = 3^i ∨ (D ≡ 3^i [MOD 2^(r.T*r.d) - 1] ∧ r.f ∣ v)

/-- Extract a checked ordinary congruence from the repeated-squaring task. -/
lemma pow_of_binary {x n q : ℕ} (hq : 1 < q)
    (h : binaryPow x n q = 1) : x^n ≡ 1 [MOD q] := by
  rw [binaryPow_eq] at h
  exact h.trans (Nat.mod_eq_of_lt hq).symm

lemma modulus_of_binary {t q : ℕ} (hq : 1 < q)
    (h : binaryPow 2 (t+1) q = 1) : q ∣ modulus t :=
  (pow_of_binary hq h).symm.dvd'

theorem from_interval {r : Row} (h : good r = true) (ht : 540 ≤ r.T)
    (hd : r.d = 2) (hcrt : intervalCheck r) : advances r := by
  intro i v D hi hw hD hT htest
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf, _, hb, hb', _, _, hp, hlow, _⟩, hqs⟩, _⟩ := h
  have hpow : 3^r.p ≡ 1 [MOD 2^r.b] :=
    pow_of_binary (Nat.one_lt_two_pow (Nat.ne_of_gt hb)) hlow
  have hper : r.p ∣ startPeriod * gain := (dvd_mul_right _ _).trans hp
  obtain ⟨Z, hZ, hwt, _, htarget, hz⟩ := double_lift_back ht hi rfl rfl hper hb' hpow htest hT hD
  have hresult := hcrt i hi hw (v%r.f) (Nat.mod_lt _ hf) Z hZ hwt
  suffices Z = 0 ∧ v % r.f = 0 by
    right
    rw [hd, mul_comm r.T]
    exact ⟨hz this.1, Nat.dvd_of_mod_eq_zero this.2⟩
  apply hresult
  intro q hq
  have hg := List.all_eq_true.mp hqs q hq
  simp only [highOK, hd, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hg
  obtain ⟨⟨hq1, _, hlast, hP, _, hpf⟩, hL, _⟩ := hg
  have hm : q ∣ modulus lastIndex := modulus_of_binary hq1 hlast
  have hplus : q ∣ 2^r.T+1 := by
    rw [binaryPow_eq] at hL
    have hh := (Nat.mod_modEq (2^r.T) q).symm.add_right 1
    rw [hL] at hh
    exact Nat.modEq_zero_iff_dvd.mp (hh.trans Nat.modulus_modEq_zero)
  exact htarget q r.f hm hplus (pow_of_binary hq1 hP) (pow_of_binary hq1 hpf)

/-- The low 111 bits and the final fold together determine the value. -/
lemma conclude {t p i v D : ℕ} (ht : 111 ≤ t+1) (hi : i ≤ 67) (hw : wt D ≤ 50)
    (h : D ≡ 3^i [MOD 2^(t+1)-1])
    (htest : tests D (modPair t 111) (i+p*v) p 0)
    (hp : binaryPow 3 p (2^111) = 1) : D = 3^i := by
  have hlo : D ≡ 3^i [MOD 2^111] := Dyadic.get_low_bits htest
    (Nat.mul_pos (by decide) (mod_pos t)) rfl rfl (dvd_refl p)
    (dvd_mul_right (2^111) _) (pow_of_binary (by decide) hp)
  have ha : (3:ℕ)^i < 2^111 := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) hi) (by decide)
  exact finish t 111 D (3^i) ht (Eq.trans hlo (Nat.mod_eq_of_lt ha)) h (by omega)

/-- Every change in the exponent period is justified by an actual divisibility
proof, without truncating the quotient throughout the chain. -/
theorem induct_steps {rs : List Row} {T p i v D : ℕ} (hi : i ≤ 67)
    (hw : wt (3^i) ≤ 50) (hD : wt D ≤ 50) (hc : chain T p rs = true)
    (hall : ∀ r ∈ rs, advances r) (hT : D ≡ 3^i [MOD 2^T - 1])
    (htest : tests D (modPair lastIndex 111) (i+p*v) (startPeriod*gain) 0) :
    D = 3^i := by
  induction rs generalizing T p v with
  | nil =>
    simp only [chain, decide_eq_true_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact conclude (by decide) hi hD hT htest checked.2.2.2
  | cons r rs ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, hrest⟩ := hc
    rcases hall r (List.mem_cons_self) i v D hi hw hD hT htest with h | ⟨hu, w, he⟩
    · exact h
    rw [he, ← mul_assoc] at htest
    exact ih hrest (fun s hs => hall s (List.mem_cons_of_mem _ hs)) hu htest

theorem shapes :
    (steps.take 4).all (fun r => decide (540 ≤ r.T ∧ r.d = 2)) = true ∧
    (steps.drop 4).all (fun r => decide (540 ≤ r.T ∧ (r.d = 2 → 25920 ≤ r.T))) = true := by
  decide +kernel

theorem back_of_rows (hcrt : FourChecks)
    (tail : ∀ r ∈ steps.drop 4, good r = true → 540 ≤ r.T →
        (r.d = 2 → 25920 ≤ r.T) → advances r) :
    Back startPeriod gain lastIndex := by
  have hall : ∀ r ∈ steps, advances r := by
    intro r hr
    have hg := every r hr
    rw [← List.take_append_drop 4 steps] at hr
    rcases List.mem_append.mp hr with hs|hs
    · have hh := of_decide_eq_true (List.all_eq_true.mp shapes.1 r hs)
      exact from_interval hg hh.1 hh.2 (hcrt r hs)
    · have hh := of_decide_eq_true (List.all_eq_true.mp shapes.2 r hs)
      exact tail r hs hg hh.1 hh.2
  intro i _ hi hw j _ D _ hD hproj htest
  exact induct_steps hi hw hD checked.2.1 hall (hproj.of_mul_left _) htest

#print axioms from_interval
#print axioms induct_steps
#print axioms back_of_rows
end SparsePowers.Certificate
