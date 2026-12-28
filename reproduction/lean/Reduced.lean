import Conclusion
import OrbitProof
import OrbitNumbers
import a365.prefix.FrontJoin

namespace SparsePowers.Certificate
open OMA.S_oeis_a365215
open Orbit
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

/-- Only T=540 and T=1080 still call for external CRT checks. -/
def TwoChecks : Prop := ∀ r ∈ steps.take 2, intervalCheck r

theorem later_two : advances row3 ∧ advances row4 :=
  ⟨orbit_advances (every row3 (List.getElem_mem _)) checked3.1 checked3.2,
   orbit_advances (every row4 (List.getElem_mem _)) checked4.1 checked4.2⟩

theorem back_of_two (h : TwoChecks) : Back startPeriod gain lastIndex := by
  have hall : ∀ r ∈ steps, advances r := by
    intro r hr
    have hg := every r hr
    rw [← List.take_append_drop 4 steps] at hr
    rcases List.mem_append.mp hr with hs|hs
    · have hs' := hs
      rw [show steps.take 4 = (steps.take 2) ++ [row3,row4] by rfl] at hs
      rcases List.mem_append.mp hs with ha|ha
      · have hh := of_decide_eq_true (List.all_eq_true.mp shapes.1 r hs')
        exact from_interval hg hh.1 hh.2 (h r ha)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl|rfl
        · exact later_two.1
        · exact later_two.2
    · have hh := of_decide_eq_true (List.all_eq_true.mp shapes.2 r hs)
      intro i v D hi hw hD hT htest
      by_cases h2 : r.d = 2
      · exact double_row r hg (hh.2 h2) h2 i v D hi hw hD hT htest
      · exact Or.inr (odd_row cubic r hg hh.1 h2 i v D hi hw hD hT htest)
  intro i _ hi hw j _ D _ hD hproj htest
  exact induct_steps hi hw hD checked.2.1 hall (hproj.of_mul_left _) htest

theorem classification_of_filter (front : FrontJoin.FilterCheck) (two : TwoChecks)
    (k : ℕ) : ones k ≤ 50 ↔ k < 68 ∧ k ∉ [60,61,63,64,65] :=
  sharp (FrontJoin.front_iff_filter.mpr front) (back_of_two two) k

theorem counts_of_filter (front : FrontJoin.FilterCheck) (two : TwoChecks)
    (n : ℕ) (hn : n ≤ 50) :
    {k : ℕ | ones k = n}.ncard = counts.getD n 0 :=
  all_counts (FrontJoin.front_iff_filter.mpr front) (back_of_two two) n hn

theorem answer_of_two (front : FrontJoin.FilterCheck) (two : TwoChecks) :
    ∀ i : ℕ, i < 28 →
    (L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i) ∧
    (0 ≤ L.getD i 0 → IsGreatest {k : ℕ | ones k = 23 + i} (L.getD i 0).toNat) :=
  FrontJoin.answer_of_filter front (back_of_two two)

#print axioms later_two
#print axioms back_of_two
#print axioms classification_of_filter
#print axioms counts_of_filter
#print axioms answer_of_two
end SparsePowers.Certificate
