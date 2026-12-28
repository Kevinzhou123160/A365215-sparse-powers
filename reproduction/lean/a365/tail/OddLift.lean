import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

open Finset Polynomial
open scoped BigOperators

/-!
A modulus bound for prime length lifts in A365215.

Use the integer resultant of the cyclotomic polynomial and
F(X) = ∑ᵢ aᵢ (1 - Xⁱ). A common root modulo q forces q to divide this
integer, even for a composite modulus. Over ℂ the resultant is the product
of the values of F at the primitive roots of unity.
-/

namespace SparsePowers.OddLift

noncomputable section

/-- A single root suffices, including over rings with zero divisors. -/
lemma resultant_eq_zero_of_common_root {A : Type*} [CommRing A] [Nontrivial A]
    {f g : A[X]} {x : A} {n : ℕ} (hf : f ≠ 0) (hn : g.natDegree ≤ n)
    (hx : eval x f = 0) (hy : eval x g = 0) :
    resultant f g f.natDegree n = 0 := by
  obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hx)
  have hu0 : u ≠ 0 := fun e ↦ hf (by rw [hu, e, mul_zero])
  have hdeg : ((X - C x) * u).natDegree = (X - C x).natDegree + u.natDegree :=
    natDegree_mul' (by rw [(monic_X_sub_C x).leadingCoeff, one_mul]
                       exact leadingCoeff_ne_zero.mpr hu0)
  rw [hu, hdeg, resultant_mul_left _ _ _ n hn, natDegree_X_sub_C,
    resultant_X_sub_C_left _ _ _ hn, hy, zero_mul]

/-- The divisor step for the cyclotomic resultant. -/
lemma dvd_resultant {d q : ℕ} [Fact d.Prime] (L : ZMod q) (g : ℤ[X])
    (hL : ∑ j ∈ range d, L^j = 0)
    (hg : eval L (g.map (Int.castRingHom (ZMod q))) = 0) :
    (q : ℤ) ∣ resultant (cyclotomic d ℤ) g := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  by_cases hq : q = 1
  · subst q
    exact Subsingleton.elim _ _
  let _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq
  let φ := Int.castRingHom (ZMod q)
  change φ (resultant (cyclotomic d ℤ) g) = 0
  rw [← resultant_map_map, ← (cyclotomic.monic d ℤ).natDegree_map φ]
  refine resultant_eq_zero_of_common_root
    ((cyclotomic.monic d ℤ).map φ).ne_zero natDegree_map_le ?_ hg
  dsimp only [φ]
  rw [map_cyclotomic_int, cyclotomic_prime, eval_finsetSum]
  simpa only [eval_pow, eval_X] using hL

/-- The product formula for precisely the same integer. -/
lemma resultant_complex (d : ℕ) (g : ℤ[X]) :
    ((resultant (cyclotomic d ℤ) g : ℤ) : ℂ) =
      ∏ z ∈ primitiveRoots d ℂ, eval z (g.map (Int.castRingHom ℂ)) := by
  let φ := Int.castRingHom ℂ
  change φ (resultant (cyclotomic d ℤ) g) = _
  rw [← resultant_map_map, ← (cyclotomic.monic d ℤ).natDegree_map φ]
  dsimp only [φ]
  rw [(int_cyclotomic_spec d).1, cyclotomic']
  have hlead : ∏ z ∈ primitiveRoots d ℂ, (X - C z).leadingCoeff ≠ 0 :=
    prod_ne_zero_iff.mpr fun z _ ↦ leadingCoeff_ne_zero.mpr (monic_X_sub_C z).ne_zero
  rw [resultant_prod_left _ _ _ _ hlead natDegree_map_le]
  apply prod_congr rfl
  intro z _
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ natDegree_map_le]

/-- The constant term i=0 contributes zero. -/
def blockPoly (d : ℕ) (a : ℕ → ℕ) : ℤ[X] :=
  ∑ i ∈ range d, C (a i : ℤ) * (1 - X^i)

lemma eval_blockPoly {A : Type*} [CommRing A] (d : ℕ) (a : ℕ → ℕ) (x : A) :
    eval x ((blockPoly d a).map (Int.castRingHom A)) =
      ∑ i ∈ range d, (a i : A) * (1 - x^i) := by
  simp [blockPoly, Polynomial.map_sum, eval_finsetSum]

/-- On the unit circle only 1 has real part 1. -/
lemma re_lt_of_ne_one {z : ℂ} (hn : ‖z‖ = 1) (hne : z ≠ 1) : z.re < 1 := by
  refine lt_of_le_of_ne ((Complex.re_le_norm z).trans hn.le) ?_
  intro he
  apply hne
  have him : z.im = 0 := Complex.abs_re_eq_norm.mp (by rw [he, hn, abs_one])
  exact Complex.ext (by simpa using he) (by simpa using him)

lemma blockPoly_ne_zero {d r : ℕ} {a : ℕ → ℕ} {z : ℂ}
    (hd : d ≠ 0) (hz : IsPrimitiveRoot z d)
    (hr : r ≠ 0) (hrd : r < d) (ha : a r ≠ 0) :
    eval z ((blockPoly d a).map (Int.castRingHom ℂ)) ≠ 0 := by
  rw [eval_blockPoly]
  have hzn (i : ℕ) : ‖z^i‖ = 1 := by rw [norm_pow, hz.norm'_eq_one hd, one_pow]
  have hpos : 0 < (∑ i ∈ range d, (a i : ℂ) * (1 - z^i)).re := by
    rw [Complex.re_sum]
    apply sum_pos'
    · intro i _
      have hle := (Complex.re_le_norm (z^i)).trans (hzn i).le
      simpa [Complex.mul_re] using mul_nonneg (Nat.cast_nonneg (α := ℝ) (a i))
        (sub_nonneg.mpr hle)
    · refine ⟨r, mem_range.mpr hrd, ?_⟩
      have hlt := re_lt_of_ne_one (hzn r) (hz.pow_ne_one_of_pos_of_lt hr hrd)
      have hpos : (0 : ℝ) < a r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
      simpa [Complex.mul_re] using mul_pos hpos (sub_pos.mpr hlt)
  intro h
  simp [h] at hpos

lemma blockPoly_norm_le {d R : ℕ} {a : ℕ → ℕ} {z : ℂ}
    (hd : d ≠ 0) (hz : IsPrimitiveRoot z d) (hs : ∑ i ∈ range d, a i ≤ R) :
    ‖eval z ((blockPoly d a).map (Int.castRingHom ℂ))‖ ≤ 2 * (R : ℝ) := by
  rw [eval_blockPoly]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range d, (a i : ℝ) * 2 := by
      apply sum_le_sum
      intro i _
      rw [norm_mul, norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        ‖(1 : ℂ) - z^i‖ ≤ ‖(1 : ℂ)‖ + ‖z^i‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_pow, hz.norm'_eq_one hd, one_pow, one_add_one_eq_two]
    _ ≤ 2 * (R : ℝ) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by norm_num)

/-- The integer norm has the desired absolute bound. -/
lemma resultant_bound {d R : ℕ} {a : ℕ → ℕ}
    (hd : d.Prime) (hs : ∑ i ∈ range d, a i ≤ R) :
    (resultant (cyclotomic d ℤ) (blockPoly d a)).natAbs ≤ (2 * R)^(d-1) := by
  have hcard : #(primitiveRoots d ℂ) = d-1 := by
    rw [(Complex.isPrimitiveRoot_exp d hd.ne_zero).card_primitiveRoots, Nat.totient_prime hd]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, resultant_complex, norm_prod]
  calc
    _ ≤ ∏ _z ∈ primitiveRoots d ℂ, 2 * (R : ℝ) := by
      apply prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      intro z hz
      exact blockPoly_norm_le hd.ne_zero ((mem_primitiveRoots hd.pos).mp hz) hs
    _ = _ := by rw [prod_const, hcard, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]

/-- The prime lift criterion, given as two equalities in an arbitrary
residue ring. No primality or oddness assumption on q is required. -/
theorem odd_lift {d q R : ℕ} (a : ℕ → ℕ) (L : ZMod q) (hd : d.Prime)
    (hs : ∑ i ∈ range d, a i ≤ R) (hsize : (2 * R)^(d-1) < q)
    (hL : ∑ j ∈ range d, L^j = 0)
    (hF : ∑ i ∈ range d, (a i : ZMod q) * (1 - L^i) = 0) :
    ∀ r : ℕ, 0 < r → r < d → a r = 0 := by
  intro r hr hrd
  by_contra ha
  let _ : Fact d.Prime := ⟨hd⟩
  let g := blockPoly d a
  let N := resultant (cyclotomic d ℤ) g
  have hdvd : (q : ℤ) ∣ N := dvd_resultant L g hL (by
    dsimp only [g]
    rw [eval_blockPoly]
    exact hF)
  have hN : N ≠ 0 := by
    intro he
    have hp : ∏ z ∈ primitiveRoots d ℂ, eval z (g.map (Int.castRingHom ℂ)) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro z hz
      exact blockPoly_ne_zero hd.ne_zero ((mem_primitiveRoots hd.pos).mp hz)
        hr.ne' hrd ha
    apply hp
    rw [← resultant_complex]
    exact_mod_cast he
  have hle : q ≤ N.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hN) (Int.natAbs_dvd_natAbs.mpr hdvd)
  exact (not_lt_of_ge hle) ((resultant_bound hd hs).trans_lt hsize)

/-- Natural-number version. The weighted and ordinary sums of the blocks
are congruent, so every block except the first must vanish. -/
theorem odd_lift_nat {d q R L : ℕ} (a : ℕ → ℕ) (hd : d.Prime)
    (hs : ∑ i ∈ range d, a i = R) (hsize : (2 * R)^(d-1) < q)
    (hL : q ∣ ∑ j ∈ range d, L^j)
    (hF : (∑ i ∈ range d, a i * L^i) ≡ R [MOD q]) :
    ∀ r : ℕ, 0 < r → r < d → a r = 0 := by
  apply odd_lift a (L : ZMod q) hd hs.le hsize
  · have e := (ZMod.natCast_eq_zero_iff _ _).mpr hL
    simpa only [Nat.cast_sum, Nat.cast_pow] using e
  · have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hF
    rw [← hs, Nat.cast_sum, Nat.cast_sum] at e
    simp only [Nat.cast_mul, Nat.cast_pow] at e
    simp only [mul_sub, mul_one, sum_sub_distrib, e, sub_self]

/-- The exact weighted sum therefore equals R, with no modular reduction. -/
theorem odd_lift_eq {d q R L : ℕ} (a : ℕ → ℕ) (hd : d.Prime)
    (hs : ∑ i ∈ range d, a i = R) (hsize : (2 * R)^(d-1) < q)
    (hL : q ∣ ∑ j ∈ range d, L^j)
    (hF : (∑ i ∈ range d, a i * L^i) ≡ R [MOD q]) :
    ∑ i ∈ range d, a i * L^i = R := by
  have hz := odd_lift_nat a hd hs hsize hL hF
  refine Eq.trans ?_ hs
  apply sum_congr rfl
  intro i hi
  rcases Nat.eq_zero_or_pos i with e | e
  · simp [e]
  · rw [hz i e (mem_range.mp hi), zero_mul]

end

end SparsePowers.OddLift

#print axioms SparsePowers.OddLift.odd_lift
#print axioms SparsePowers.OddLift.odd_lift_nat
#print axioms SparsePowers.OddLift.odd_lift_eq

