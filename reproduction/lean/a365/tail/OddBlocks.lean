import A365215
import a365.tail.OddLift

/-!
Apply the prime lift to the rotated binary blocks in A365215.
The final theorem works directly with natural-number congruences
on the original word D and its small representative a.
-/

namespace SparsePowers.OddLift

open Finset

/-- The same base L digits give the ordinary block sum and the weighted
sum that reconstructs x. -/
lemma block_expansion (t d x : ℕ) (hx : x < (2^(t+1))^d) :
    ∃ v : ℕ → ℕ, (∑ i ∈ range d, v i) = (blocks t d x).sum ∧
      (∑ i ∈ range d, v i * (2^(t+1))^i) = x := by
  induction d generalizing x with
  | zero =>
    have he : x = 0 := by simpa using hx
    exact ⟨fun _ ↦ 0, by simp [blocks], by simp [he]⟩
  | succ d ih =>
    let L := 2^(t+1)
    have hL : 0 < L := by unfold L; positivity
    have hdiv : x / L < L^d := (Nat.div_lt_iff_lt_mul hL).mpr (by
      rw [pow_succ] at hx
      exact hx)
    obtain ⟨s, hs, hw⟩ := ih _ hdiv
    let v : ℕ → ℕ := fun | 0 => x % L | n+1 => s n
    have h0 : v 0 = x % L := rfl
    have hsucc (i : ℕ) : v (i+1) = s i := rfl
    refine ⟨v, ?_, ?_⟩
    · rw [sum_range_succ', blocks, List.sum_cons, h0]
      simp only [hsucc, hs]
      exact add_comm _ _
    · rw [sum_range_succ']
      simp only [hsucc, h0, pow_succ (2^(t+1)), ← mul_assoc, ← Finset.sum_mul,
        hw, pow_zero, mul_one]
      rw [add_comm, mul_comm]
      exact Nat.mod_add_div x L

/-- The geometric-sum test implies divisibility by the full lifted modulus. -/
lemma dvd_lift_modulus {T d q : ℕ} (hL : q ∣ ∑ i ∈ range d, (2^T)^i) :
    q ∣ 2^(d*T)-1 := by
  rw [Nat.mul_comm d T, pow_mul, ← geom_sum_mul_of_one_le (Nat.succ_le_of_lt (by positivity : 0 < 2^T))]
  exact dvd_mul_of_dvd_left hL _

private lemma cancel_shift {T m c u v : ℕ} (hT : 0 < T) (hm : m ∣ 2^T-1)
    (h : 2^c*u ≡ 2^c*v [MOD m]) : u ≡ v [MOD m] := by
  cases T with
  | zero => omega
  | succ t =>
    have inv := (base_eq t).of_dvd hm
    rw [pow_succ'] at inv
    exact h.cancel_left_of_coprime ((Nat.coprime_of_mul_modEq_one _ inv).symm.pow_right c)

/-- A weighted word whose ordinary digit sum is R collapses whenever
its weighted value is congruent to R modulo q. -/
def Collapse (T d R q : ℕ) : Prop :=
  ∀ v : ℕ → ℕ, (∑ i ∈ range d, v i) = R →
    (∑ i ∈ range d, v i * (2^T)^i) ≡ R [MOD q] →
    (∑ i ∈ range d, v i * (2^T)^i) = R

lemma collapse_of_norm {T d R q : ℕ} (hd : d.Prime)
    (hL : q ∣ ∑ i ∈ range d, (2^T)^i) (hsize : (2*R)^(d-1) < q) :
    Collapse T d R q :=
  fun v hs hF ↦ odd_lift_eq v hd hs hsize hL hF

/-- In the high part, a block collapse upgrades the congruence at the new length. -/
theorem lift_high_of_collapse {t d c H y q : ℕ} (hd : 0 < d) (hy : 0 < y)
    (hr : 2^c*y < modulus t) (he : H % modulus t = y) (hw : wt H ≤ wt y + c)
    (hq : q ∣ 2^(d*(t+1))-1) (hQ : H ≡ y [MOD q])
    (hc : Collapse (t+1) d (2^c*y) q) :
    H ≡ y [MOD 2^(d*(t+1))-1] := by
  let N := 2^(d*(t+1))-1
  let M := (2^c*H) % N
  have hN : N = (2^(t+1))^d-1 := by
    unfold N
    rw [Nat.mul_comm d (t+1), pow_mul]
  have hT := Nat.mul_pos hd (Nat.succ_pos t)
  have hNp : 0 < N := by
    have := mod_pos (d*(t+1)-1)
    unfold modulus at this
    rw [Nat.sub_add_cancel hT] at this
    exact this
  have hm : M < (2^(t+1))^d := by
    have hp : M < N := Nat.mod_lt _ hNp
    rw [hN] at hp
    omega
  obtain ⟨v, hs, hv⟩ := block_expansion t d M hm
  have heq : (blocks t d M).sum = 2^c*y := by
    unfold M
    rw [hN]
    exact (rotated_sum t d c H y hd hy hr he hw).1
  have hmQ : M ≡ 2^c*y [MOD q] :=
    ((Nat.mod_modEq (2^c*H) N).of_dvd hq).trans (hQ.mul_left _)
  have hcollapse : M = 2^c*y := by
    apply hv.symm.trans
    exact hc v (hs.trans heq) (by rw [hv]; exact hmQ)
  apply cancel_shift (c := c) hT (dvd_refl _)
  rw [← hcollapse]
  exact (Nat.mod_modEq _ _).symm

private lemma high_modEq {T m D a b : ℕ} (hT : 0 < T) (hm : m ∣ 2^T-1)
    (hlo : D ≡ a [MOD 2^b]) (h : D ≡ a [MOD m]) :
    D / 2^b ≡ a / 2^b [MOD m] := by
  apply cancel_shift (c := b) hT hm
  apply Nat.ModEq.add_left_cancel' (a % 2^b)
  have e : D % 2^b = a % 2^b := hlo
  rw [Nat.mod_add_div a, ← e, Nat.mod_add_div D]
  exact h

/-- Transport a block collapse from the high part to the original word. -/
theorem lift_of_collapse {T d c b D a q : ℕ} (hT : 0 < T) (hd : 0 < d)
    (ha : a < 2^T-1) (hlo : D ≡ a [MOD 2^b]) (hhi : D ≡ a [MOD 2^T-1])
    (hwt : wt D < T) (hw : wt D ≤ wt a + c)
    (hr : 2^c*(a / 2^b) < 2^T-1)
    (hq : q ∣ 2^(d*T)-1) (hQ : D ≡ a [MOD q])
    (hc : Collapse T d (2^c*(a / 2^b)) q) :
    D ≡ a [MOD 2^(d*T)-1] := by
  cases T with
  | zero => omega
  | succ t =>
    have e : D % 2^b = a % 2^b := hlo
    have he : (D / 2^b) % modulus t = a / 2^b :=
      Eq.trans (high_modEq hT (dvd_refl _) hlo hhi)
        (Nat.mod_eq_of_lt ((Nat.div_le_self a _).trans_lt ha))
    rw [wt_split b D, wt_split b a, e] at hw
    rw [wt_split b D] at hwt
    have H : D / 2^b ≡ a / 2^b [MOD 2^(d*(t+1))-1] := by
      rcases Nat.eq_zero_or_pos (a / 2^b) with h0 | hy
      · have hempty : D / 2^b = 0 := by
          by_contra hn
          exact fold_nonzero t _ (Nat.pos_of_ne_zero hn) (by omega) (he.trans h0)
        rw [hempty, h0]
      · have hH : D / 2^b ≡ a / 2^b [MOD q] :=
          high_modEq (Nat.mul_pos hd hT) hq hlo hQ
        exact lift_high_of_collapse hd hy hr he (by omega) hq hH hc
    have hh := (H.mul_left (2^b)).add_left (D % 2^b)
    rw [Nat.mod_add_div D, e, Nat.mod_add_div a] at hh
    exact hh

/-- In the high part, the block sum bound and the two congruences already
force the new congruence at the prime multiple of the length. -/
theorem lift_high {t d c H y q : ℕ} (hd : d.Prime) (hy : 0 < y)
    (hr : 2^c*y < modulus t) (he : H % modulus t = y) (hw : wt H ≤ wt y + c)
    (hL : q ∣ ∑ i ∈ range d, (2^(t+1))^i) (hQ : H ≡ y [MOD q])
    (hsize : (2*(2^c*y))^(d-1) < q) :
    H ≡ y [MOD 2^(d*(t+1))-1] :=
  lift_high_of_collapse hd.pos hy hr he hw (dvd_lift_modulus hL) hQ
    (collapse_of_norm hd hL hsize)

/-- One complete prime lift. Common low bits, the old fold and the
geometric-sum divisor of the new fold suffice for the original words. -/
theorem prime_lift {T d c b D a q : ℕ} (hT : 0 < T) (hd : d.Prime)
    (ha : a < 2^T-1) (hlo : D ≡ a [MOD 2^b]) (hhi : D ≡ a [MOD 2^T-1])
    (hwt : wt D < T) (hw : wt D ≤ wt a + c)
    (hr : 2^c*(a / 2^b) < 2^T-1)
    (hL : q ∣ ∑ i ∈ range d, (2^T)^i) (hQ : D ≡ a [MOD q])
    (hsize : (2*(2^c*(a / 2^b)))^(d-1) < q) :
    D ≡ a [MOD 2^(d*T)-1] :=
  lift_of_collapse hT hd.pos ha hlo hhi hwt hw hr (dvd_lift_modulus hL) hQ
    (collapse_of_norm hd hL hsize)

end SparsePowers.OddLift

#print axioms SparsePowers.OddLift.lift_of_collapse
#print axioms SparsePowers.OddLift.lift_high
#print axioms SparsePowers.OddLift.prime_lift

