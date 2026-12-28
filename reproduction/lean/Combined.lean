import OneLeft
import a365.prefix.Triangle

namespace SparsePowers.Certificate
open OMA.S_oeis_a365215
open FrontJoin.Triangle

/-- A second entry point separating three parts of the initial exclusion. -/
theorem answer_by_branches (short : BucketCheck) (graph : OtherExclusions)
    (unique : OtherUnique) (mid : Check1080) :
    ∀ i : ℕ, i < 28 →
    (L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i) ∧
    (0 ≤ L.getD i 0 → IsGreatest {k : ℕ | ones k = 23 + i} (L.getD i 0).toNat) :=
  answer_from_two_finite_checks (front_of_buckets short graph unique) (back_of_1080 mid)

#print axioms answer_by_branches
end SparsePowers.Certificate
