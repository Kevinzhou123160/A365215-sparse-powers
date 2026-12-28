import Reduced
import ThreeProof
import FirstCases

namespace SparsePowers.Certificate
open OMA.S_oeis_a365215
open Orbit
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

/-- The only CRT exclusion still used as a hypothesis. -/
def secondRow := steps[1]'(by decide)
def Check1080 : Prop := intervalCheck secondRow

theorem first_lift : advances firstRow :=
  triple_advances (every firstRow (List.getElem_mem _)) first_params first_cases

theorem back_of_1080 (h : Check1080) : Back startPeriod gain lastIndex := by
  have hall : ∀ r ∈ steps, advances r := by
    intro r hr
    have hg := every r hr
    rw [← List.take_append_drop 4 steps] at hr
    rcases List.mem_append.mp hr with hs|hs
    · have hs' := hs
      rw [show steps.take 4 = [firstRow,secondRow,row3,row4] by rfl] at hs
      have hh := of_decide_eq_true (List.all_eq_true.mp shapes.1 r hs')
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl
      · exact first_lift
      · exact from_interval hg hh.1 hh.2 h
      · exact later_two.1
      · exact later_two.2
    · have hh := of_decide_eq_true (List.all_eq_true.mp shapes.2 r hs)
      intro i v D hi hw hD hT htest
      by_cases h2 : r.d = 2
      · exact double_row r hg (hh.2 h2) h2 i v D hi hw hD hT htest
      · exact Or.inr (odd_row cubic r hg hh.1 h2 i v D hi hw hD hT htest)
  intro i _ hi hw j _ D _ hD hproj htest
  exact induct_steps hi hw hD checked.2.1 hall (hproj.of_mul_left _) htest

theorem cutoff50 (front : FrontJoin.FilterCheck) (mid : Check1080)
    (k : ℕ) : ones k ≤ 50 ↔ k < 68 ∧ k ∉ [60,61,63,64,65] :=
  sharp (FrontJoin.front_iff_filter.mpr front) (back_of_1080 mid) k

theorem counts50 (front : FrontJoin.FilterCheck) (mid : Check1080)
    (n : ℕ) (hn : n ≤ 50) :
    {k : ℕ | ones k = n}.ncard = counts.getD n 0 :=
  all_counts (FrontJoin.front_iff_filter.mpr front) (back_of_1080 mid) n hn

theorem last28 (front : FrontJoin.FilterCheck) (mid : Check1080) :
    ∀ i : ℕ, i < 28 →
    (L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i) ∧
    (0 ≤ L.getD i 0 → IsGreatest {k : ℕ | ones k = 23 + i} (L.getD i 0).toNat) :=
  FrontJoin.answer_of_filter front (back_of_1080 mid)

#print axioms first_lift
#print axioms back_of_1080
#print axioms cutoff50
#print axioms counts50
#print axioms last28
end SparsePowers.Certificate
