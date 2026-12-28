import BackChain
import Cubic
import a365.lattice.DoubleRow
import a365.tail.OddRow

namespace SparsePowers.Certificate
open OMA.S_oeis_a365215

/-- The final 101 lifts and their composition are verified, with only the
four simultaneous CRT interval exclusions left in the second finite claim. -/
theorem back_of_four (h : FourChecks) : Back startPeriod gain lastIndex := by
  apply back_of_rows h
  intro r _ hg ht hd i v D hi hw hD hT htest
  by_cases h2 : r.d = 2
  · exact double_row r hg (hd h2) h2 i v D hi hw hD hT htest
  · exact Or.inr (odd_row cubic r hg ht h2 i v D hi hw hD hT htest)

theorem classification (front : Front startPeriod) (crt : FourChecks)
    (k : ℕ) : ones k ≤ 50 ↔ k < 68 ∧ k ∉ [60,61,63,64,65] :=
  sharp front (back_of_four crt) k

theorem answer (front : Front startPeriod) (crt : FourChecks) :
    ∀ i : ℕ, i < 28 →
    (L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i) ∧
    (0 ≤ L.getD i 0 → IsGreatest {k : ℕ | ones k = 23 + i} (L.getD i 0).toNat) :=
  answer_from_two_finite_checks front (back_of_four crt)

#print axioms back_of_four
#print axioms classification
#print axioms answer
end SparsePowers.Certificate
