import A365215

/-!
The doubling argument of Section 6 for A365215.

For the full modulus 2^(2*T)-1 we keep the correction term (2^T+1)*Z.
Reducing to any divisor of 2^T+1 then gives the same Z in all tests.
Equation (11) is stated after multiplying through by 2^(b+1).
-/

namespace SparsePowers
namespace Dyadic

/-- A shift can be cancelled modulo a positive-length Mersenne modulus.
The inverse of 2 is supplied by the base congruence. -/
theorem cancel_shift {T c x y : ℕ} (hT : 0 < T)
    (h : 2^c*x ≡ 2^c*y [MOD 2^T-1]) : x ≡ y [MOD 2^T-1] := by
  cases T with
  | zero => omega
  | succ t =>
    have inv := base_eq t
    rw [pow_succ'] at inv
    exact h.cancel_left_of_coprime ((Nat.coprime_of_mul_modEq_one _ inv).symm.pow_right c)

/-- Common low bits and a common fold imply equality of the folded high words. -/
theorem high_residue {D a b T : ℕ} (hT : 0 < T) (ha : a < 2^T-1)
    (hlo : D ≡ a [MOD 2^b]) (hhi : D ≡ a [MOD 2^T-1]) :
    (D / 2^b) % (2^T-1) = a / 2^b := by
  have low : D % 2^b = a % 2^b := hlo
  have h : 2^b * (D / 2^b) ≡ 2^b * (a / 2^b) [MOD 2^T-1] := by
    apply Nat.ModEq.add_left_cancel' (a % 2^b)
    rw [Nat.mod_add_div a, ← low, Nat.mod_add_div D]
    exact hhi
  exact Eq.trans (cancel_shift hT h) (Nat.mod_eq_of_lt ((Nat.div_le_self a _).trans_lt ha))

/-- The two blocks of the rotated high part have ordinary sum R.
Here Z is the upper block. The congruence retains the exact correction at
the doubled length, including the case when the upper block vanishes. -/
theorem rotated_pair (t c H y : ℕ) (hy : 0 < y)
    (hr : 2^c*y < modulus t) (he : H % modulus t = y)
    (hw : wt H ≤ wt y + c) :
    ∃ Z : ℕ, Z ≤ 2^c*y ∧ wt Z + wt (2^c*y-Z) ≤ wt y + c ∧
      2^c*H + 2*Z ≡ 2^c*y + (2^(t+1)+1)*Z [MOD (2^(t+1))^2-1] := by
  let L := 2^(t+1)
  let N := L^2-1
  let M := (2^c*H) % N
  let Z := M/L
  have hL : 1 < L := by
    have := mod_pos t
    unfold modulus at this
    unfold L
    omega
  have hN : 0 < N := by
    unfold N
    have : 1 < L^2 := by
      rw [pow_two]
      exact lt_of_lt_of_le hL (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hm : M < L^2 := by
    have h : M < N := Nat.mod_lt _ hN
    unfold N at h
    omega
  have hZ : Z < L := (Nat.div_lt_iff_lt_mul (by omega : 0 < L)).2 (by
    rw [← pow_two]
    exact hm)
  obtain ⟨hs, hc⟩ := rotated_sum t 2 c H y (by decide) hy hr he hw
  change M % L + (Z % L + 0) = 2^c*y at hs
  change wt (M % L) + (wt (Z % L) + 0) ≤ wt y + c at hc
  rw [Nat.mod_eq_of_lt hZ, add_zero] at hs hc
  have hsub : 2^c*y-Z = M%L := by omega
  refine ⟨Z, by omega, ?_, ?_⟩
  · rwa [hsub, add_comm]
  · have hM : M + 2*Z = 2^c*y + (L+1)*Z := by
      have hd : M % L + L*Z = M := Nat.mod_add_div M L
      rw [add_mul, one_mul]
      omega
    exact ((Nat.mod_modEq (2^c*H) N).symm.add_right (2*Z)).trans
      (show M+2*Z ≡ 2^c*y+(L+1)*Z [MOD N] from hM ▸ Nat.ModEq.rfl)

/-- Split the low b bits from the scaled expression. -/
private theorem regroup (b c x z : ℕ) :
    2^c * (x % 2^b) + 2^b * (2^c * (x / 2^b) + z) = 2^c*x + 2^b*z := by
  rw [mul_add, ← add_assoc, mul_left_comm (2^b) (2^c), ← mul_add, Nat.mod_add_div]

/-- Embed the high-word congruence into the original scale. -/
theorem restore {b c D a T Z : ℕ} (hlo : D ≡ a [MOD 2^b])
    (h : 2^c*(D / 2^b) + 2*Z ≡ 2^c*(a / 2^b) + (2^T+1)*Z [MOD (2^T)^2-1]) :
    2^c*D + 2^(b+1)*Z ≡ 2^c*a + 2^b*((2^T+1)*Z) [MOD 2^(2*T)-1] := by
  have e : D % 2^b = a % 2^b := hlo
  have g := (h.mul_left (2^b)).add_left (2^c * (D % 2^b))
  rw [regroup, e, regroup, ← mul_assoc (2^b) 2 Z, ← pow_succ] at g
  rw [Nat.mul_comm 2 T, pow_mul]
  exact g

/-- The congruence at the doubled length specializes to every divisor of L+1. -/
theorem project {b c D a T Z q : ℕ} (hq : q ∣ 2^T+1)
    (h : 2^c*D + 2^(b+1)*Z ≡ 2^c*a + 2^b*((2^T+1)*Z) [MOD 2^(2*T)-1]) :
    2^c*D + 2^(b+1)*Z ≡ 2^c*a [MOD q] := by
  have hd : q ∣ 2^(2*T)-1 := by
    have hz := hq.modEq_zero_nat.mul_left (2^T)
    rw [mul_add, mul_one, mul_zero, ← pow_two] at hz
    have h1 : 0 ≡ 1+2^T [MOD q] := by rw [add_comm]; exact hq.zero_modEq_nat
    rw [Nat.mul_comm 2 T, pow_mul]
    exact (Nat.ModEq.add_right_cancel' (2^T) (hz.trans h1)).symm.dvd'
  exact (h.of_dvd hd).trans (Nat.add_modEq_left_iff.mpr
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq Z) (2^b)))

end Dyadic

/-- The binary doubling step. The existential quantifier is outside all the
tests, hence the same integer Z works at every modulus. No assumptions about
powers of three are needed at this stage. This also covers a/2^b = 0. -/
theorem double_lift {D a b T W : ℕ} (hT : W < T)
    (ha : a < 2^T-1) (hlo : D ≡ a [MOD 2^b]) (hhi : D ≡ a [MOD 2^T-1])
    (hw : wt D ≤ W) (hr : 2^(W-wt a)*(a / 2^b) < 2^T-1) :
    let c := W-wt a
    let R := 2^c*(a / 2^b)
    ∃ Z : ℕ, Z ≤ R ∧ wt Z + wt (R-Z) ≤ W - wt (a % 2^b) ∧
      (∀ q : ℕ, q ∣ 2^T+1 → 2^c*D + 2^(b+1)*Z ≡ 2^c*a [MOD q]) ∧
      (Z = 0 → D ≡ a [MOD 2^(2*T)-1]) := by
  cases T with
  | zero => omega
  | succ t =>
    let H := D / 2^b
    let y := a / 2^b
    let c := W-wt a
    have he : H % modulus t = y := Dyadic.high_residue (Nat.succ_pos t) ha hlo hhi
    have hs : wt D = wt (a%2^b) + wt H := by
      rw [wt_split b D, show D%2^b = a%2^b from hlo]
    have hs' : wt a = wt (a%2^b) + wt y := wt_split b a
    have hle : wt y ≤ wt H := by rw [← he]; exact fold_weight t H
    have hc : wt H ≤ wt y + c := by unfold c; omega
    have hp : ∃ Z : ℕ, Z ≤ 2^c*y ∧ wt Z + wt (2^c*y-Z) ≤ wt y + c ∧
        2^c*H + 2*Z ≡ 2^c*y + (2^(t+1)+1)*Z [MOD (2^(t+1))^2-1] := by
      by_cases hy : y = 0
      · have hH : H = 0 := by
          by_contra h
          exact fold_nonzero t H (Nat.pos_of_ne_zero h) (by omega) (he.trans hy)
        exact ⟨0, by simp [hy, hH, Nat.ModEq]⟩
      · exact Dyadic.rotated_pair t c H y (Nat.pos_of_ne_zero hy) hr he hc
    obtain ⟨Z, hZ, hwt, hlift⟩ := hp
    have hcap : wt y + c ≤ W - wt (a % 2^b) := by unfold c; omega
    have hscaled := Dyadic.restore hlo hlift
    refine ⟨Z, hZ, hwt.trans hcap, fun _ hq => Dyadic.project hq hscaled, ?_⟩
    intro hz
    simp only [hz, mul_zero, add_zero] at hscaled
    exact Dyadic.cancel_shift (Nat.mul_pos (by decide) (Nat.succ_pos t)) hscaled

namespace Dyadic

lemma extend_period {p P q : ℕ} (hd : p ∣ P) (h : 3^p ≡ 1 [MOD q]) :
    3^P ≡ 1 [MOD q] := by
  obtain ⟨m, rfl⟩ := hd
  rw [pow_mul]
  simpa only [one_pow] using h.pow m

lemma read_test {D n k P q : ℕ} (htest : tests D n k P 0) (hn : 0 < n)
    (hq : q ∣ n) (hx : 3^P ≡ 1 [MOD q]) : D ≡ 3^k [MOD q] := by
  apply htest q (Nat.le_of_dvd hn hq) hq
  simpa only [zero_add, pow_zero] using hx

lemma get_low_bits {D n k P i a p v b : ℕ} (htest : tests D n k P 0) (hn : 0 < n)
    (ha : a = 3^i) (hk : k = i+p*v) (hp : p ∣ P)
    (hb : 2^b ∣ n) (hper : 3^p ≡ 1 [MOD 2^b]) : D ≡ a [MOD 2^b] := by
  have h := read_test htest hn hb (extend_period hp hper)
  rw [hk, pow_add, ← ha] at h
  have hv := (extend_period (dvd_mul_right p v) hper).mul_left a
  rw [mul_one] at hv
  exact h.trans hv

/-- Uniform bounds cover every row and every small representative in Section 6. -/
lemma bounds50 {a b T : ℕ} (ha : a ≤ 3^67) (ht : 157 ≤ T) :
    a < 2^T-1 ∧ 2^(50-wt a)*(a / 2^b) < 2^T-1 := by
  have ht' : (2:ℕ)^157 ≤ 2^T := Nat.pow_le_pow_right (by decide) ht
  have hs : (3:ℕ)^67 < 2^157-1 := by decide +kernel
  have hu : (2:ℕ)^50*3^67 < 2^157-1 := by decide +kernel
  refine ⟨lt_of_le_of_lt ha (hs.trans_le (Nat.sub_le_sub_right ht' 1)), ?_⟩
  exact lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le 50 (wt a)))
      ((Nat.div_le_self a _).trans ha)) (hu.trans_le (Nat.sub_le_sub_right ht' 1))

end Dyadic

/-- The manuscript's equation (11), cleared of divisions in the natural numbers.
The projection tests supply both the low bits and the residual power at each q.
For q dividing 2^T+1, the multiplier 2^(b+1) is invertible modulo q. -/
theorem double_lift_tests {D a b T W n P i k p v : ℕ}
    (hT : W < T) (ha : a = 3^i) (hk : k = i+p*v)
    (hn : 0 < n) (hp : p ∣ P) (hb : 2^b ∣ n) (hper : 3^p ≡ 1 [MOD 2^b])
    (htest : tests D n k P 0) (hhi : D ≡ a [MOD 2^T-1])
    (hw : wt D ≤ W) (has : a < 2^T-1)
    (hr : 2^(W-wt a)*(a / 2^b) < 2^T-1) :
    let c := W-wt a
    let R := 2^c*(a / 2^b)
    ∃ Z : ℕ, Z ≤ R ∧ wt Z + wt (R-Z) ≤ W - wt (a % 2^b) ∧
      (∀ q : ℕ, q ∣ n → q ∣ 2^T+1 → 3^P ≡ 1 [MOD q] →
        2^c*(a*3^(p*v)) + 2^(b+1)*Z ≡ 2^c*a [MOD q]) ∧
      (Z = 0 → D ≡ a [MOD 2^(2*T)-1]) := by
  have hlo := Dyadic.get_low_bits htest hn ha hk hp hb hper
  obtain ⟨Z,hZ,hwt,he,hzero⟩ := double_lift hT has hlo hhi hw hr
  refine ⟨Z, hZ, hwt, ?_, hzero⟩
  intro q hqn hq hP
  have h := Dyadic.read_test htest hn hqn hP
  rw [hk, pow_add, ← ha] at h
  exact ((h.symm.mul_left (2^(W-wt a))).add_right (2^(b+1)*Z)).trans (he q hq)

/-- Direct form for W=50. The initial bounds a < M_T and R < M_T follow from
the index and length bounds, without constructing any large Mersenne number. -/
theorem double_lift50 {D a b T n P i k p v : ℕ}
    (hT : 540 ≤ T) (hi : i ≤ 67) (ha : a = 3^i) (hk : k = i+p*v)
    (hn : 0 < n) (hp : p ∣ P) (hb : 2^b ∣ n) (hper : 3^p ≡ 1 [MOD 2^b])
    (htest : tests D n k P 0) (hhi : D ≡ a [MOD 2^T-1]) (hw : wt D ≤ 50) :
    let c := 50-wt a
    let R := 2^c*(a / 2^b)
    ∃ Z : ℕ, Z ≤ R ∧ wt Z + wt (R-Z) ≤ 50 - wt (a % 2^b) ∧
      (∀ q : ℕ, q ∣ n → q ∣ 2^T+1 → 3^P ≡ 1 [MOD q] →
        2^c*(a*3^(p*v)) + 2^(b+1)*Z ≡ 2^c*a [MOD q]) ∧
      (Z = 0 → D ≡ a [MOD 2^(2*T)-1]) := by
  have ha' : a ≤ 3^67 := by rw [ha]; exact Nat.pow_le_pow_right (by decide) hi
  obtain ⟨has, hr⟩ := Dyadic.bounds50 (T := T) (b := b) ha' (by omega)
  exact double_lift_tests (by omega) ha hk hn hp hb hper htest hhi hw has hr

namespace Dyadic

/-- The natural number q/2+1 is an inverse of 2 at every test modulus. -/
lemma inverse_two {q T : ℕ} (ht : 0 < T) (hq : q ∣ 2^T+1) :
    2 * (q/2+1) ≡ 1 [MOD q] := by
  have hp : 2 ∣ 2^T := dvd_pow_self 2 (Nat.ne_of_gt ht)
  have odd : q % 2 = 1 := by
    by_contra hx
    have he : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    have h1 := Nat.mod_eq_zero_of_dvd (he.trans hq)
    have h0 := Nat.mod_eq_zero_of_dvd hp
    omega
  rw [show 2 * (q/2+1) = q+1 by omega]
  exact Nat.add_modEq_left

/-- Residue form of equation (11). The expression q+1-x%q represents 1-x
without truncating a negative value. -/
def target (a b c p q j : ℕ) : ℕ :=
  (2^c*a * (q+1 - 3^(p*j)%q) * (q/2+1)^(b+1)) % q

lemma target_eq {T a b c p q j Z : ℕ} (ht : 0 < T) (hq : q ∣ 2^T+1)
    (heq : 2^c*(a*3^(p*j)) + 2^(b+1)*Z ≡ 2^c*a [MOD q]) :
    Z % q = target a b c p q j := by
  let x := 3^(p*j)
  let l := 2^c*a
  let n := q+1 - x%q
  have hpos : 0 < q := Nat.pos_of_dvd_of_pos hq (Nat.succ_pos _)
  have hx : x + n ≡ 1 [MOD q] := by
    have h := (Nat.mod_modEq x q).symm.add_right n
    have hn : x%q + n = q+1 := by unfold n; have := Nat.mod_lt x hpos; omega
    rw [hn] at h
    exact h.trans Nat.add_modEq_left
  have hz : 2^(b+1)*Z ≡ l*n [MOD q] := by
    apply Nat.ModEq.add_left_cancel' (l*x)
    have h := hx.mul_left l
    rw [mul_add, mul_one] at h
    rw [← mul_assoc] at heq
    exact heq.trans h.symm
  have hinv := (inverse_two ht hq).pow (b+1)
  rw [mul_pow, one_pow] at hinv
  have hm := hz.mul_right ((q/2+1)^(b+1))
  rw [mul_right_comm] at hm
  have hh := hinv.mul_right Z
  rw [one_mul] at hh
  exact hh.symm.trans hm

/-- It suffices to test the exponent v modulo any known period f. -/
lemma reduce_power {p q v f : ℕ} (hf : 3^(p*f) ≡ 1 [MOD q]) :
    3^(p*v) ≡ 3^(p*(v%f)) [MOD q] := by
  have h := power_eq (p*f) 0 q (p*(v%f)) (v/f) (Nat.zero_le _)
    (by simpa only [zero_add, pow_zero] using hf)
  rw [Nat.mul_assoc p f, ← Nat.mul_add, Nat.mod_add_div] at h
  exact h

/-- A fixed modulus with 3^p = 1 divides the upper block Z. -/
lemma fixed_dvd {T a b c p q v Z : ℕ} (ht : 0 < T) (hq : q ∣ 2^T+1)
    (hper : 3^p ≡ 1 [MOD q])
    (heq : 2^c*(a*3^(p*v)) + 2^(b+1)*Z ≡ 2^c*a [MOD q]) : q ∣ Z := by
  have hh := ((extend_period (dvd_mul_right p v) hper).mul_left a).mul_left (2^c)
  rw [mul_one] at hh
  have hz : 2^(b+1)*Z ≡ 2^(b+1)*0 [MOD q] := by
    apply hh.add_left_cancel
    rw [mul_zero, add_zero]
    exact heq
  have hcop := (Nat.coprime_of_mul_modEq_one _ (inverse_two ht hq)).symm
  exact Nat.modEq_zero_iff_dvd.mp (hz.cancel_left_of_coprime (hcop.pow_right (b+1)))

lemma target_zero {T q : ℕ} (a b c p : ℕ) (ht : 0 < T) (hq : q ∣ 2^T+1) :
    target a b c p q 0 = 0 := by
  have e : 0 % q = target a b c p q 0 := target_eq ht hq (by simp [Nat.ModEq])
  exact e.symm.trans (Nat.zero_mod _)

end Dyadic

/-- Specialization to the projection in Back. For all fixed moduli q₀ we have
q₀ ∣ Z. For every test with period f we obtain the standard residue at v % f,
with no numeric or primality assumptions about f. -/
theorem double_lift_back {D a b T t P i k p v : ℕ}
    (hT : 540 ≤ T) (hi : i ≤ 67) (ha : a = 3^i) (hk : k = i+p*v)
    (hp : p ∣ P) (hb : b ≤ 111) (hper : 3^p ≡ 1 [MOD 2^b])
    (htest : tests D (modPair t 111) k P 0)
    (hhi : D ≡ a [MOD 2^T-1]) (hw : wt D ≤ 50) :
    let c := 50-wt a
    let R := 2^c*(a / 2^b)
    ∃ Z : ℕ, Z ≤ R ∧ wt Z + wt (R-Z) ≤ 50 - wt (a % 2^b) ∧
      (∀ q : ℕ, q ∣ modulus t → q ∣ 2^T+1 → 3^p ≡ 1 [MOD q] → q ∣ Z) ∧
      (∀ q f : ℕ, q ∣ modulus t → q ∣ 2^T+1 → 3^P ≡ 1 [MOD q] →
        3^(p*f) ≡ 1 [MOD q] → Z % q = Dyadic.target a b c p q (v%f)) ∧
      (Z = 0 → D ≡ a [MOD 2^(2*T)-1]) := by
  have hn : 0 < modPair t 111 := Nat.mul_pos (by positivity) (mod_pos t)
  have hd : 2^b ∣ modPair t 111 := dvd_mul_of_dvd_left (pow_dvd_pow 2 hb) _
  have hm : ∀ q : ℕ, q ∣ modulus t → q ∣ modPair t 111 :=
    fun _ hq => dvd_mul_of_dvd_right hq _
  obtain ⟨Z,hZ,hwt,he,hzero⟩ := double_lift50 hT hi ha hk hn hp hd hper htest hhi hw
  refine ⟨Z, hZ, hwt, ?_, ?_, hzero⟩
  · intro q hqm hq hpf
    exact Dyadic.fixed_dvd (by omega) hq hpf
      (he q (hm q hqm) hq (Dyadic.extend_period hp hpf))
  · intro q f hqm hq hP hf
    have hu := (Dyadic.reduce_power (v := v) hf).symm.mul_left a
    apply Dyadic.target_eq (by omega : 0 < T) hq
    exact ((hu.mul_left (2^(50-wt a))).add_right (2^(b+1)*Z)).trans
      (he q (hm q hqm) hq hP)

/-- Analytic implication used by each of the final doubling rows. The only
enumeration in the last hypothesis ranges over the nonzero classes modulo f. -/
theorem double_lift_tail {D a b T t P i k p v q f : ℕ}
    (hT : 540 ≤ T) (hi : i ≤ 67) (ha : a = 3^i) (hk : k = i+p*v)
    (hp : p ∣ P) (hb : b ≤ 111) (hper : 3^p ≡ 1 [MOD 2^b])
    (htest : tests D (modPair t 111) k P 0)
    (hhi : D ≡ a [MOD 2^T-1]) (hw : wt D ≤ 50)
    (hqm : q ∣ modulus t) (hq : q ∣ 2^T+1) (hP : 3^P ≡ 1 [MOD q])
    (hf : 0 < f) (hpf : 3^(p*f) ≡ 1 [MOD q])
    (hbound : 2^(50-wt a)*(a / 2^b) < q)
    (hcheck : ∀ j : ℕ, 0 < j → j < f →
      2^(50-wt a)*(a / 2^b) < Dyadic.target a b (50-wt a) p q j) :
    D ≡ a [MOD 2^(2*T)-1] ∧ f ∣ v := by
  obtain ⟨Z,hZ,_,_,htarget,hzero⟩ := double_lift_back hT hi ha hk hp hb hper htest hhi hw
  have hz := htarget q f hqm hq hP hpf
  rw [Nat.mod_eq_of_lt (hZ.trans_lt hbound)] at hz
  have hv : v%f = 0 := by
    by_contra h
    have bad := hcheck (v%f) (Nat.pos_of_ne_zero h) (Nat.mod_lt _ hf)
    rw [← hz] at bad
    exact (not_lt_of_ge hZ) bad
  rw [hv, Dyadic.target_zero _ _ _ _ (by omega : 0 < T) hq] at hz
  exact ⟨hzero hz, Nat.dvd_of_mod_eq_zero hv⟩

namespace Dyadic

/-- The first CRT list uses q = q₁ and other = q₂. The second interchanges them.
The multiplier e represents the inverse of q₀ * other modulo q. -/
def entry (q other e z : ℕ) : ℕ := (z*e % q)*other

lemma entry_lt {q other : ℕ} (e z : ℕ) (hq : 0 < q) (ho : 0 < other) :
    entry q other e z < q * other :=
  Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hq) ho

lemma entry_mod {q other q₀ e Z z : ℕ} (h₀ : q₀ ∣ Z) (hz : Z % q = z)
    (he : q₀*other*e ≡ 1 [MOD q]) :
    Z / q₀ ≡ entry q other e z [MOD q] := by
  have h := he.symm.mul_right (Z / q₀)
  have hm : q₀*other*e*(Z / q₀) = q₀*(Z / q₀)*e*other := by ac_rfl
  rw [one_mul, hm, Nat.mul_div_cancel' h₀] at h
  have hs : Z ≡ z [MOD q] := by rw [← hz]; exact (Nat.mod_modEq _ _).symm
  exact h.trans (((hs.mul_right e).trans (Nat.mod_modEq _ _).symm).mul_right other)

/-- Every feasible quotient Z/q₀ gives a hit in the shifted second list.
This includes either endpoint of the closed interval. -/
theorem crt_interval {R Z q₀ q₁ q₂ e₁ e₂ z₁ z₂ : ℕ}
    (h₀ : q₀ ∣ Z) (h₁ : Z % q₁ = z₁) (h₂ : Z % q₂ = z₂)
    (hp₀ : 0 < q₀) (hp₁ : 0 < q₁) (hp₂ : 0 < q₂)
    (he₁ : q₀*q₂*e₁ ≡ 1 [MOD q₁]) (he₂ : q₀*q₁*e₂ ≡ 1 [MOD q₂])
    (hcop : q₁.Coprime q₂) (hZ : Z ≤ R) (hR : R < q₀*(q₁*q₂)) :
    let N := q₁*q₂
    let u := entry q₁ q₂ e₁ z₁
    let w := entry q₂ q₁ e₂ z₂
    let y := (N-u)%N
    ∃ w' : ℕ, (w' = w ∨ w' = w + N) ∧ y ≤ w' ∧ w' ≤ y + R/q₀ ∧
      Z = q₀*(w'-y) := by
  let N := q₁*q₂
  let u := entry q₁ q₂ e₁ z₁
  let w := entry q₂ q₁ e₂ z₂
  let y := (N-u)%N
  let H := Z/q₀
  have hu : u < N := entry_lt e₁ z₁ hp₁ hp₂
  have hw : w < N := by
    unfold N
    rw [mul_comm]
    exact entry_lt e₂ z₂ hp₂ hp₁
  have hy : y < N := Nat.mod_lt _ (Nat.mul_pos hp₁ hp₂)
  have hH : H < N := (Nat.div_lt_iff_lt_mul hp₀).2
    (by rw [mul_comm]; exact hZ.trans_lt hR)
  have hc : H ≡ u+w [MOD N] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    exact ⟨(entry_mod h₀ h₁ he₁).trans (Nat.left_modEq_add_iff.mpr (dvd_mul_left q₁ _)),
      (entry_mod h₀ h₂ he₂).trans (Nat.right_modEq_add_iff.mpr (dvd_mul_left q₂ _))⟩
  have hn := (Nat.mod_modEq (N-u) N).add_right u
  rw [Nat.sub_add_cancel hu.le] at hn
  have hs : y + H ≡ w [MOD N] := by
    have h := hc.add_left y
    rw [← add_assoc] at h
    have hz : y+u ≡ 0 [MOD N] := hn.trans Nat.modulus_modEq_zero
    exact h.trans (by simpa only [zero_add] using hz.add_right w)
  refine ⟨y+H, ?_, Nat.le_add_right _ _, Nat.add_le_add_left (Nat.div_le_div_right hZ) _, ?_⟩
  · by_cases h : y+H < N
    · exact Or.inl (hs.eq_of_lt_of_lt h hw)
    · have hs' := (Nat.sub_modulus_modEq_iff (Nat.le_of_not_lt h)).mpr hs
      have := hs'.eq_of_lt_of_lt (by omega) hw
      exact Or.inr (by omega)
  · rw [Nat.add_sub_cancel_left]
    exact (Nat.mul_div_cancel' h₀).symm

end Dyadic

#print axioms double_lift
#print axioms double_lift_tests
#print axioms double_lift50
#print axioms double_lift_back
#print axioms double_lift_tail
#print axioms Dyadic.crt_interval
end SparsePowers

