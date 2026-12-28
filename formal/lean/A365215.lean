import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Set.Card

/-!
Binary folding and the no-wrap lemma for sparse powers.

For block length t+1 the cost function counts every bit below position t
with its ordinary weight one, and every unit of size 2^t with weight one.
A block costs exactly its Hamming weight. Adding 2^(t+1)-1 increases cost.
-/

namespace SparsePowers

def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

@[simp] lemma wt_zero : wt 0 = 0 := by simp [wt]

lemma step (x : ℕ) : wt x = wt (x / 2) + x % 2 := by
  by_cases hx : x = 0
  · simp [hx]
  unfold wt
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hx]
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hh | hh <;> simp [hh]

@[simp] lemma wt_one : wt 1 = 1 := by rw [step]; simp

lemma succ_le (x : ℕ) : wt (x+1) ≤ wt x + 1 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hx : x = 0
    · simp [hx]
    have lt := ih (x / 2) (by omega)
    rw [step (x+1), step x]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with he | ho
    · rw [show (x+1) / 2 = x / 2 by omega]; omega
    · rw [show (x+1) / 2 = x / 2 + 1 by omega]; omega

theorem wt_add (x y : ℕ) : wt (x+y) ≤ wt x + wt y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · simp [hx]
    have lt := ih (x / 2) (by omega) (y / 2)
    rw [step (x+y), step x, step y]
    by_cases ss : x % 2 + y % 2 < 2
    · rw [show (x+y)/2 = x/2 + y/2 by omega]; omega
    · have := succ_le (x/2 + y/2)
      rw [show (x+y)/2 = x/2 + y/2 + 1 by omega]; omega

theorem wt_concat (p l x : ℕ) (hl : l < 2^p) : wt (l+2^p*x) = wt l + wt x := by
  induction p generalizing l with
  | zero =>
    have : l = 0 := by simpa using hl
    simp [this]
  | succ p ih =>
    rw [pow_succ'] at hl ⊢
    rw [step (l+2*2^p*x), step l, mul_assoc,
      show (l + 2 * (2^p*x)) / 2 = l / 2 + 2^p * x by omega,
      show (l + 2 * (2^p*x)) % 2 = l % 2 by omega, ih _ (by omega)]
    omega

theorem wt_split (p x : ℕ) : wt x = wt (x % 2^p) + wt (x / 2^p) := by
  simpa only [Nat.mod_add_div] using wt_concat p (x % 2^p) (x / 2^p) (Nat.mod_lt _ (by positivity))

@[simp] theorem wt_shift (p x : ℕ) : wt (2^p*x) = wt x := by
  simpa using wt_concat p 0 x (by positivity)

@[simp] theorem wt_max (p : ℕ) : wt (2^p-1) = p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have h : 0 < 2^p := by positivity
    rw [pow_succ', step, show (2*2^p - 1)/2 = 2^p-1 by omega, ih]
    omega

lemma wt_pred (c y : ℕ) (hy : 0 < y) : wt (2^c*y-1) = c + wt (y-1) := by
  have hp : 0 < 2^c := by positivity
  have hr : 2^c*y-1 = 2^c-1 + 2^c*(y-1) := by
    rw [Nat.mul_sub, mul_one]
    have := Nat.mul_le_mul_left (2^c) hy
    omega
  rw [hr, wt_concat c _ _ (by omega), wt_max]

def cost (t x : ℕ) : ℕ := wt (x % 2^t) + x / 2^t

lemma cost_small (t x : ℕ) (hx : x < 2^(t+1)) : cost t x = wt x := by
  have hv : x / 2^t < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by
    simpa [pow_succ'] using hx)
  unfold cost
  rw [wt_split t x]
  generalize x / 2^t = r at *
  rcases (show r = 0 ∨ r = 1 by omega) with h | h <;> simp [h]

lemma cost_concat (t x y : ℕ) : cost t (x + 2^t*y) = cost t x + y := by
  unfold cost
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity), add_assoc]

lemma cost_step (t x : ℕ) : cost t (x + 2^(t+1)) = cost t x + 2 := by
  rw [pow_succ]
  exact cost_concat t x 2

theorem cost_add (t x y : ℕ) : cost t (x+y) ≤ cost t x + cost t y := by
  have hp : 0 < 2^t := by positivity
  have hx := Nat.mod_lt x hp
  have hy := Nat.mod_lt y hp
  have h : x+y = x%2^t + y%2^t + 2^t*(x/2^t + y/2^t) := by
    rw [mul_add]
    have ha := Nat.mod_add_div x (2^t)
    have hb := Nat.mod_add_div y (2^t)
    omega
  rw [h, cost_concat, cost_small t (x%2^t + y%2^t) (by rw [pow_succ']; omega)]
  have := wt_add (x%2^t) (y%2^t)
  unfold cost
  omega

def modulus (t : ℕ) := 2^(t+1)-1

lemma mod_pos (t : ℕ) : 0 < modulus t := by
  have : 0 < 2^t := by positivity
  unfold modulus
  rw [pow_succ']
  omega

lemma inc (t x : ℕ) : cost t x + 1 ≤ cost t (x + modulus t) := by
  have hp := mod_pos t
  have hu : cost t 1 = 1 := by
    rw [cost_small, wt_one]
    unfold modulus at hp
    omega
  have hs := cost_add t (x + modulus t) 1
  have he : x + modulus t + 1 = x + 2^(t+1) := by
    unfold modulus at *
    omega
  rw [he, cost_step, hu] at hs
  omega

lemma inc_many (t x n : ℕ) : cost t x + n ≤ cost t (x + modulus t * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := inc t (x + modulus t*n)
    rw [Nat.mul_succ, ← add_assoc x]
    omega

lemma shift_first (t c y : ℕ) (hy : 0 < y) (hr : 2^c*y < modulus t) :
    wt y + c < cost t (2^c*y + modulus t) := by
  have hp : 0 < 2^c * y := by positivity
  have hu := succ_le (y - 1)
  rw [Nat.sub_add_cancel hy] at hu
  have he : 2^c*y + modulus t = 2^c*y-1 + 2^(t+1) := by
    unfold modulus at *
    omega
  rw [he, cost_step, cost_small t (2^c*y-1) (by unfold modulus at hr; omega),
      wt_pred c y hy]
  omega

/-- If a list of (t+1)-bit words has bounded total cost, its sum cannot
overshoot a small shifted target by a positive multiple of 2^(t+1)-1. -/
theorem no_wrap (t c y S : ℕ) (hy : 0 < y) (hr : 2^c*y < modulus t)
    (hs : S % modulus t = 2^c*y) (hc : cost t S ≤ wt y + c) : S = 2^c*y := by
  have h := Nat.mod_add_div S (modulus t)
  rw [hs] at h
  cases he : S / modulus t with
  | zero => simpa [he] using h.symm
  | succ r =>
    rw [he, Nat.mul_succ, add_comm (modulus t * r), ← add_assoc] at h
    have hl := inc_many t (2^c*y + modulus t) r
    rw [h] at hl
    have := shift_first t c y hy hr
    omega

lemma cost_of_mult (t S : ℕ) (hs : S % modulus t = 0) (hp : 0 < S) :
    t+1 ≤ cost t S := by
  have h := Nat.mod_add_div S (modulus t)
  rw [hs, zero_add] at h
  cases he : S / modulus t with
  | zero => simp [he] at h; omega
  | succ r =>
    rw [he, Nat.mul_succ, add_comm] at h
    have hl := inc_many t (modulus t) r
    rw [h, cost_small t (modulus t) (Nat.sub_lt (by positivity) (by decide))] at hl
    unfold modulus at hl
    rw [wt_max] at hl
    omega

def blocks (t : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | h+1, x => (x % 2^(t+1)) :: blocks t h (x / 2^(t+1))

theorem base_eq (t : ℕ) : 2^(t+1) ≡ 1 [MOD modulus t] := by
  have hp : 0 < 2^(t+1) := by positivity
  have he : 2^(t+1) = modulus t + 1 := by unfold modulus; omega
  rw [he, Nat.modulus_add_modEq_iff]

theorem blocks_spec (t h x : ℕ) (hx : x < (2^(t+1))^h) :
    (blocks t h x).sum ≡ x [MOD modulus t] ∧
    cost t (blocks t h x).sum ≤ wt x ∧
    (0 < x → 0 < (blocks t h x).sum) ∧
    ((blocks t h x).map wt).sum = wt x := by
  induction h generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, blocks, cost, Nat.ModEq]
  | succ h ih =>
    let B := 2^(t+1)
    have hp : 0 < B := by unfold B; positivity
    have hs : x / B < B^h := (Nat.div_lt_iff_lt_mul hp).2 (by rw [pow_succ] at hx; exact hx)
    obtain ⟨hu, hv, hw, hz⟩ := ih _ hs
    have hq := Nat.mod_add_div x B
    have hsmall := Nat.mod_lt x hp
    have hbits := wt_split (t+1) x
    simp only [blocks, List.sum_cons, List.map_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hh := (base_eq t).mul_right (x/B)
      rw [one_mul] at hh
      have := (hu.trans hh.symm).add_left (x%B)
      rwa [hq] at this
    · apply (cost_add t _ _).trans
      rw [cost_small t _ hsmall, hbits]
      exact Nat.add_le_add_left hv _
    · intro hxpos
      change 0 < x%B + (blocks t h (x/B)).sum
      by_cases he : x / B = 0
      · rw [he, mul_zero, add_zero] at hq
        omega
      · have := hw (Nat.pos_of_ne_zero he)
        omega
    · rw [hz, ← hbits]

lemma exists_blocks (t x : ℕ) : ∃ h, x < (2^(t+1))^h := by
  refine ⟨x, lt_of_lt_of_le (Nat.lt_two_pow_self) ?_⟩
  apply Nat.pow_le_pow_left
  have h : 0 < 2^t := by positivity
  rw [pow_succ']
  omega

theorem fold_weight (t x : ℕ) : wt (x % modulus t) ≤ wt x := by
  obtain ⟨h, hh⟩ := exists_blocks t x
  obtain ⟨hu, hv, _, _⟩ := blocks_spec t h x hh
  let S := (blocks t h x).sum
  have a := inc_many t (S % modulus t) (S / modulus t)
  rw [Nat.mod_add_div] at a
  have hsmall : S % modulus t < 2^(t+1) := by
    have := Nat.mod_lt S (mod_pos t)
    unfold modulus at *
    omega
  rw [cost_small t _ hsmall] at a
  change S % modulus t = _ at hu
  rw [← hu]
  exact le_trans (le_trans (Nat.le_add_right _ _) a) hv

theorem fold_nonzero (t x : ℕ) (hx : 0 < x) (hw : wt x < t+1) :
    x % modulus t ≠ 0 := by
  obtain ⟨h, hh⟩ := exists_blocks t x
  obtain ⟨hu, hv, hm, _⟩ := blocks_spec t h x hh
  intro he
  have := cost_of_mult t _ (Eq.trans hu he) (hm hx)
  omega

lemma multiple_dvd (t h : ℕ) : modulus t ∣ (2^(t+1))^h - 1 := by
  have hh := (base_eq t).pow h
  rw [one_pow] at hh
  have hp : 0 < (2^(t+1))^h := by positivity
  exact (Nat.modEq_iff_dvd' hp).mp hh.symm

/-- Folding a word to h blocks after multiplying by 2^c. Only the
smaller folded residue and the weight budget are assumed. -/
theorem rotated_sum (t h c H y : ℕ) (hh : 0 < h) (hy : 0 < y)
    (hr : 2^c*y < modulus t) (he : H % modulus t = y)
    (hw : wt H ≤ wt y + c) :
    let D := (2^c * H) % ((2^(t+1))^h - 1)
    (blocks t h D).sum = 2^c*y ∧ ((blocks t h D).map wt).sum ≤ wt y + c := by
  let N := (2^(t+1))^h - 1
  let u := (t+1)*h - 1
  have hu : u + 1 = (t+1)*h := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hh)
  have hN : modulus u = N := by
    unfold modulus N
    rw [hu, pow_mul]
  have hp : 0 < N := hN ▸ mod_pos u
  let D := (2^c * H) % N
  have hd : D < (2^(t+1))^h := by
    have hm : D < N := Nat.mod_lt _ hp
    unfold N at hm
    omega
  obtain ⟨hs, hc, _, hz⟩ := blocks_spec t h D hd
  have hwd : wt D ≤ wt y + c := by
    have hf := fold_weight u (2^c * H)
    rw [hN, wt_shift] at hf
    exact hf.trans hw
  have heq : D % modulus t = 2^c*y := by
    unfold D N
    rw [Nat.mod_mod_of_dvd _ (multiple_dvd t h), Nat.mul_mod, he, Nat.mod_mul_mod, Nat.mod_eq_of_lt hr]
  exact ⟨no_wrap t c y _ hy hr (Eq.trans hs heq) (hc.trans hwd), hz.le.trans hwd⟩

/-- When the high word is zero after folding, the original high part
must be empty as well. -/
theorem finish (t b A a : ℕ) (hb : b ≤ t+1)
    (lo : A % 2^b = a) (hi : A ≡ a [MOD modulus t])
    (hw : wt A < t+1) : A = a := by
  have hu := Nat.mod_add_div A (2^b)
  rw [lo] at hu
  have hh : 2^b * (A/2^b) ≡ 0 [MOD modulus t] := by
    apply Nat.ModEq.add_left_cancel' a
    rw [hu, add_zero]
    exact hi
  have hv := hh.mul_left (2^(t+1-b))
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb, mul_zero] at hv
  have hm := (base_eq t).mul_right (A/2^b)
  rw [one_mul] at hm
  have hz : (A/2^b) % modulus t = 0 := by
    simpa [Nat.ModEq] using hm.symm.trans hv
  have hx : A/2^b = 0 := by
    by_contra hn
    apply fold_nonzero t _ (Nat.pos_of_ne_zero hn) _ hz
    rw [wt_split b A] at hw
    omega
  rw [hx, mul_zero, add_zero] at hu
  exact hu.symm

#print axioms fold_weight
#print axioms fold_nonzero
#print axioms rotated_sum
#print axioms finish
end SparsePowers

/-!
Local formal companion for A365215. The definitions and final conclusion match
OMA.S_oeis_a365215, https://lefttosolve.com/p/oeis-a365215.
OEIS A365215 and A364650 by Pontus von Brömssen, https://oeis.org/A365215.
Formal statement credit in the OMA repository: Sudharsan Rajendiran.
OEIS text and data: OEIS Foundation, CC BY-SA 4.0.
The unbounded cutoff is an explicit hypothesis.
-/

namespace OMA.S_oeis_a365215
def ones (k : ℕ) : ℕ := (Nat.digits 2 (3 ^ k)).count 1

/-- The conjectured values `a(23), ..., a(50)`. -/
def L : List ℤ :=
  [-1, 26, 30, 32, 36, 40, 34, 27, -1, 39, 49, 45, 53, 38, -1, 47, 56, 57, 50, 58, -1, -1, 66, 51,
    67, 59, 62, -1]

def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2 + pop n (x / 2)

lemma pop_correct (n x : ℕ) (h : x < 2^n) :
    pop n x = (Nat.digits 2 x).count 1 := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero] at h
    have hx : x = 0 := by omega
    simp [hx, pop]
  | succ n ih =>
    have ht : x / 2 < 2 ^ n := by rw [pow_succ] at h; omega
    rw [pop, ih _ ht]
    by_cases hx : x = 0
    · simp [hx]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hx]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hh | hh <;>
      simp [hh, add_comm]

def table : List ℕ :=
  [1, 2, 2, 4, 3, 6, 6, 5, 6, 8, 9, 13, 10, 11, 14, 15, 11, 14, 14, 17, 17, 20, 19, 22, 16, 18,
   24, 30, 25, 25, 25, 26, 26, 34, 29, 32, 27, 34, 36, 32, 28, 39, 38, 39, 34, 34, 45, 38, 41,
   33, 41, 46, 42, 35, 39, 42, 39, 40, 42, 48, 56, 56, 49, 57, 56, 51, 45, 47]

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem calc_small : ∀ k : Fin 68,
    3 ^ k.val < (2 : ℕ)^107 ∧ pop 107 (3 ^ k.val) = table.getD k.val 0 := by
  decide +kernel

theorem small (k : ℕ) (hk : k < 68) : ones k = table.getD k 0 := by
  obtain ⟨h, he⟩ := calc_small ⟨k, hk⟩
  exact (pop_correct 107 (3 ^ k) h).symm.trans he

private theorem check_table : ∀ i : Fin 28,
    (L.getD i.val 0 = -1 → ∀ k : Fin 68, table.getD k.val 0 ≠ 23 + i.val) ∧
    (0 ≤ L.getD i.val 0 →
      (L.getD i.val 0).toNat < 68 ∧
      table.getD (L.getD i.val 0).toNat 0 = 23 + i.val ∧
      ∀ k : Fin 68, table.getD k.val 0 = 23 + i.val → k.val ≤ (L.getD i.val 0).toNat) := by
  decide +kernel

theorem main_of_cutoff (cutoff : ∀ k : ℕ, 68 ≤ k → 51 ≤ ones k) :
    ∀ i : ℕ, i < 28 →
    (L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i) ∧
    (0 ≤ L.getD i 0 → IsGreatest {k : ℕ | ones k = 23 + i} (L.getD i 0).toNat) := by
  intro i hi
  have bound : ∀ k, ones k = 23 + i → k < 68 := by
    intro k hk
    by_contra! hn
    have := cutoff k hn
    omega
  obtain ⟨empty, greatest⟩ := check_table ⟨i, hi⟩
  constructor
  · intro neg k hk
    have h := bound k hk
    exact empty neg ⟨k, h⟩ ((small k h).symm.trans hk)
  · intro nonneg
    obtain ⟨h, eq, mx⟩ := greatest nonneg
    constructor
    · exact (small _ h).trans eq
    · intro k hk
      change ones k = 23 + i at hk
      have hv := bound k hk
      exact mx ⟨k, hv⟩ ((small k hv).symm.trans hk)

#print axioms main_of_cutoff
end OMA.S_oeis_a365215

/-!
Exact reduction to two bounded predicates. The external programs and the
mathematical argument check Front and Back. They are NOT discharged by Lean.
All quantities below are natural numbers. No computation of 2^T for the
last T is required by the kernel.
-/
namespace SparsePowers

def modPair (t b : ℕ) := 2^b * modulus t

def folded (t b A : ℕ) := A % 2^b + 2^b * ((A / 2^b) % modulus t)

theorem folded_props (t b A : ℕ) :
    folded t b A < modPair t b ∧
    folded t b A ≡ A [MOD modPair t b] ∧
    wt (folded t b A) ≤ wt A ∧
    (2^b ≤ A → wt A < t+1 → 2^b ≤ folded t b A) := by
  have hp : 0 < 2^b := by positivity
  have hm := Nat.mod_lt A hp
  have hn := Nat.mod_lt (A/2^b) (mod_pos t)
  unfold folded modPair
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hl := Nat.mul_le_mul_left (2^b) hn
    rw [Nat.mul_succ] at hl
    omega
  · have hh := ((Nat.mod_modEq (A/2^b) (modulus t)).mul_left' (2^b)).add_left (A%2^b)
    rwa [Nat.mod_add_div] at hh
  · rw [wt_concat b _ _ hm, wt_split b A]
    exact Nat.add_le_add_left (fold_weight t _) _
  · intro ha hw
    have hq : 0 < A / 2^b := Nat.div_pos ha hp
    have hi := fold_nonzero t _ hq (by rw [wt_split b A] at hw; omega)
    have hl := Nat.le_mul_of_pos_right (2^b) (Nat.pos_of_ne_zero hi)
    omega

/-- Only divisors q of the projection modulus are used. -/
def tests (D n e p start : ℕ) : Prop :=
  ∀ q : ℕ, q ≤ n → q ∣ n →
    3^(start + p) ≡ 3^start [MOD q] → D ≡ 3^e [MOD q]

lemma power_eq (p start q e j : ℕ) (he : start ≤ e)
    (hp : 3^(start+p) ≡ 3^start [MOD q]) :
    3^(e+p*j) ≡ 3^e [MOD q] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    have h := hp.mul_right (3^(e+p*j-start))
    rw [← pow_add, ← pow_add,
        show start+p+(e+p*j-start) = e+p*(j+1) by rw [Nat.mul_succ]; omega,
        show start+(e+p*j-start) = e+p*j by omega] at h
    exact h.trans ih

lemma supply (D n e p start j A : ℕ) (he : start ≤ e)
    (ha : A = 3^(e+p*j)) (hd : D ≡ A [MOD n]) : tests D n e p start := by
  intro q _ hq hc
  rw [ha] at hd
  exact (hd.of_dvd hq).trans (power_eq p start q e j he hc)

def Front (p : ℕ) : Prop :=
  ∀ i : ℕ, 7 ≤ i → i < 7+p →
    ∀ D : ℕ, D < modPair 539 10 → 2^10 ≤ D → wt D ≤ 50 →
      tests D (modPair 539 10) i p 7 → i ≤ 67 ∧ D = 3^i

/-- The last folding length is t+1, and the last exponent period p*g. -/
def Back (p g t : ℕ) : Prop :=
  ∀ i : ℕ, 7 ≤ i → i ≤ 67 → wt (3^i) ≤ 50 →
    ∀ j : ℕ, j < g →
    ∀ D : ℕ, D < modPair t 111 → wt D ≤ 50 →
      D ≡ 3^i [MOD modPair 539 10] →
      tests D (modPair t 111) (i+p*j) (p*g) 0 → D = 3^i
theorem cutoff_from_bounded (p g t : ℕ) (hp : p > 0) (hg : g > 0)
    (ht : 111 ≤ t+1) (hdvd : modPair 539 10 ∣ modPair t 111)
    (front : Front p) (back : Back p g t) (k : ℕ) (hk : 68 ≤ k) :
    51 ≤ OMA.S_oeis_a365215.ones k := by
  change 51 ≤ wt (3^k)
  by_contra! hex
  let A := 3^k
  have hw : wt A ≤ 50 := Nat.le_of_lt_succ hex
  have ha : 2^10 ≤ A := le_trans (by decide : 2^10 ≤ (3:ℕ)^7)
    (Nat.pow_le_pow_right (by decide) (show 7 ≤ k by omega))
  let i := 7 + (k-7) % p
  let v := (k-7) / p
  have hi : 7 ≤ i := Nat.le_add_right _ _
  have hj : i < 7 + p := Nat.add_lt_add_left (Nat.mod_lt (k-7) hp) _
  have hrep : k = i + p*v := by
    unfold i v
    have := Nat.mod_add_div (k-7) p
    rw [add_assoc, this]
    omega
  let D := folded 539 10 A
  obtain ⟨hs, hu, hwD, hne⟩ := folded_props 539 10 A
  have htest := supply D (modPair 539 10) i p 7 v A hi (congrArg (fun z => 3^z) hrep) hu
  obtain ⟨hi', hD⟩ := front i hi hj D hs (hne ha (by omega)) (hwD.trans hw) htest
  change D ≡ A [MOD _] at hu
  change wt D ≤ wt A at hwD
  rw [hD] at hu hwD
  let S := folded t 111 A
  obtain ⟨hsS, hv, hwS, _⟩ := folded_props t 111 A
  have hf := (hv.of_dvd hdvd).trans hu.symm
  have hform : k = i + p*(v%g) + (p*g)*(v/g) := by
    rw [mul_assoc p g, add_assoc, ← mul_add, Nat.mod_add_div]
    exact hrep
  have htest' := supply S (modPair t 111) (i+p*(v%g)) (p*g) 0 (v/g) A
    (Nat.zero_le _) (congrArg (fun z => 3^z) hform) hv
  have hS := back i hi hi' (hwD.trans hw) (v%g) (Nat.mod_lt _ hg) S hsS (hwS.trans hw) hf htest'
  change S ≡ A [MOD 2^111 * modulus t] at hv
  rw [hS] at hv
  have hm : 3^i < (2:ℕ)^111 := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) hi') (by decide)
  have hlo : A % 2^111 = 3^i :=
    Eq.trans (hv.symm.of_dvd (dvd_mul_right _ _)) (Nat.mod_eq_of_lt hm)
  have hfinish := finish t 111 A (3^i) ht hlo (hv.symm.of_mul_left _) (by omega)
  have hgt : (3:ℕ)^i < 3^k := Nat.pow_lt_pow_right (by decide) (by omega)
  exact (ne_of_lt hgt) hfinish.symm

def startPeriod : ℕ := 8914077901913184000
def gain : ℕ := 8911343150678936602451075599747331734674541900332007424
def scale : ℕ := 94583214234828880333873516262719488
def lastIndex : ℕ := 540 * scale - 1

theorem last_divides_aux (m : ℕ) (hm : 1 ≤ m) :
    modPair 539 10 ∣ modPair (540*m - 1) 111 := by
  apply Nat.mul_dvd_mul
  · exact pow_dvd_pow 2 (by decide)
  · have he : 540*m - 1+1 = (539+1)*m := by omega
    have ht := multiple_dvd 539 m
    unfold modulus
    rw [he, pow_mul]
    exact ht

theorem verified_reduction
    (front : Front startPeriod) (back : Back startPeriod gain lastIndex) :
    ∀ k : ℕ, 68 ≤ k → 51 ≤ OMA.S_oeis_a365215.ones k :=
  cutoff_from_bounded startPeriod gain lastIndex (by decide) (by decide)
    (by decide) (last_divides_aux scale (by decide)) front back

open OMA.S_oeis_a365215

theorem answer_from_two_finite_checks
    (front : Front startPeriod) (back : Back startPeriod gain lastIndex) :
    ∀ i : ℕ, i < 28 →
    (L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i) ∧
    (0 ≤ L.getD i 0 → IsGreatest {k : ℕ | ones k = 23 + i} (L.getD i 0).toNat) :=
  main_of_cutoff (verified_reduction front back)

#print axioms answer_from_two_finite_checks
end SparsePowers

namespace SparsePowers
open OMA.S_oeis_a365215

private theorem small_cases : ∀ k : Fin 68, table.getD k.val 0 ≤ 50 ↔
    k.val ∉ [60, 61, 63, 64, 65] := by
  decide +kernel

theorem sharp (front : Front startPeriod) (back : Back startPeriod gain lastIndex)
    (k : ℕ) : ones k ≤ 50 ↔ k < 68 ∧ k ∉ [60, 61, 63, 64, 65] := by
  by_cases h : k < 68
  · rw [small k h, and_iff_right h]
    exact small_cases ⟨k, h⟩
  · have := verified_reduction front back k (by omega)
    omega

/-- Index zero is included here. From index one onward this is A364650. -/
def counts : List ℕ :=
  [0, 1, 2, 1, 1, 1, 3, 0, 1, 1, 1, 2, 0, 1, 3, 1, 1, 2, 1, 1, 1, 0, 1, 0, 1, 3,
   2, 1, 1, 1, 1, 0, 2, 1, 4, 1, 1, 0, 2, 4, 1, 2, 3, 0, 0, 2, 1, 1, 1, 1, 0]

def preimages (n : ℕ) : List ℕ :=
  (List.range 68).filter fun k => table.getD k 0 == n

private theorem small_counts : ∀ n : Fin 51,
    (preimages n.val).length = counts.getD n.val 0 := by
  decide +kernel

theorem all_counts (front : Front startPeriod) (back : Back startPeriod gain lastIndex)
    (n : ℕ) (hn : n ≤ 50) :
    {k : ℕ | ones k = n}.ncard = counts.getD n 0 := by
  have he : {k : ℕ | ones k = n} = ((preimages n).toFinset : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, preimages,
      List.mem_filter, List.mem_range, beq_iff_eq]
    constructor
    · intro hk
      have hb := ((sharp front back k).mp (hk.trans_le hn)).1
      exact ⟨hb, (small k hb).symm.trans hk⟩
    · rintro ⟨hb, hk⟩
      exact (small k hb).trans hk
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup]
  · exact small_counts ⟨n, by omega⟩
  · exact List.nodup_range.filter _

#print axioms sharp
#print axioms all_counts
end SparsePowers

namespace SparsePowers
theorem bits_length (x : ℕ) : x.bitIndices.length = wt x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hx : x = 0
    · simp [hx]
    have hi := ih (x / 2) (by omega)
    rw [step x]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with he | ho
    · conv => lhs; rw [show x = 2*(x/2) by omega, Nat.bitIndices_two_mul]
      simp [hi, he]
    · conv => lhs; rw [show x = 2*(x/2)+1 by omega, Nat.bitIndices_two_mul_add_one]
      simp [hi, ho]

def powerSum (l : List ℕ) := (l.map fun r => 2^r).sum

theorem weight_sum (l : List ℕ) : wt (powerSum l) ≤ l.length := by
  induction l with
  | nil => simp [powerSum]
  | cons q l ih =>
    have hu : wt (2^q) = 1 := by
      rw [← bits_length, Nat.bitIndices_two_pow]
      rfl
    change wt (2^q + powerSum l) ≤ l.length + 1
    have := wt_add (2^q) (powerSum l)
    omega

/-- Distinct and repeated powers of two have the same minimum term count. -/
theorem represent (x W : ℕ) : wt x ≤ W ↔
    ∃ l : List ℕ, powerSum l = x ∧ l.length ≤ W := by
  constructor
  · intro h
    exact ⟨x.bitIndices, Nat.sum_map_two_pow_bitIndices x, (bits_length x).trans_le h⟩
  · rintro ⟨l, rfl, h⟩
    exact (weight_sum l).trans h

theorem power_sum_classification
    (front : Front startPeriod) (back : Back startPeriod gain lastIndex)
    (k : ℕ) : (∃ l : List ℕ, powerSum l = 3^k ∧ l.length ≤ 50) ↔
    k < 68 ∧ k ∉ [60,61,63,64,65] :=
  (represent (3^k) 50).symm.trans (sharp front back k)

#print axioms represent
#print axioms power_sum_classification
end SparsePowers

