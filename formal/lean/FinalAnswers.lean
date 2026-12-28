import FinalChecks
import TriEnd

/-! All lifting implications, including the second doubling, are now unconditional.
The initial filter on exponents is kept explicit at the two entry points. -/
namespace SparsePowers.Verified
open OMA.S_oeis_a365215 FrontJoin.Triangle Certificate.Sieve
set_option maxRecDepth 4096

theorem all_lifts : Back startPeriod gain lastIndex := final_back

theorem answer (front : FrontJoin.FilterCheck) :
    ∀ i : ℕ, i < 28 →
    (L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i) ∧
    (0 ≤ L.getD i 0 → IsGreatest {k : ℕ | ones k = 23 + i} (L.getD i 0).toNat) :=
  FrontJoin.answer_of_filter front all_lifts

theorem by_graph (graph : OtherExclusions) (unique : OtherUnique) :
    ∀ i : ℕ, i < 28 →
    (L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i) ∧
    (0 ≤ L.getD i 0 → IsGreatest {k : ℕ | ones k = 23 + i} (L.getD i 0).toNat) :=
  answer_from_two_finite_checks (Direct.front_from_graph graph unique) all_lifts

theorem cutoff50 (front : FrontJoin.FilterCheck) (k : ℕ) :
    ones k ≤ 50 ↔ k < 68 ∧ k ∉ [60,61,63,64,65] :=
  sharp (FrontJoin.front_iff_filter.mpr front) all_lifts k

theorem counts50 (front : FrontJoin.FilterCheck) (n : ℕ) (hn : n ≤ 50) :
    {k : ℕ | ones k = n}.ncard = counts.getD n 0 :=
  all_counts (FrontJoin.front_iff_filter.mpr front) all_lifts n hn

theorem sums50 (front : FrontJoin.FilterCheck) (k : ℕ) :
    (∃ l : List ℕ, powerSum l = 3^k ∧ l.length ≤ 50) ↔
    k < 68 ∧ k ∉ [60,61,63,64,65] :=
  power_sum_classification (FrontJoin.front_iff_filter.mpr front) all_lifts k

#print axioms all_lifts
#print axioms answer
#print axioms by_graph
#print axioms cutoff50
#print axioms counts50
#print axioms sums50
end SparsePowers.Verified
