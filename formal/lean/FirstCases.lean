import Mathlib.Tactic.IntervalCases
import FirstBlock0
import FirstBlock1
import FirstBlock2
import FirstBlock3

namespace SparsePowers.Certificate.Orbit
set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

theorem first_cases : ∀ i : ℕ, i ≤ 67 → ∃ mask, first mask i = true := by
  intro i hi
  interval_cases i
  · exact ⟨mask0, pt0⟩
  · exact ⟨mask1, pt1⟩
  · exact ⟨mask2, pt2⟩
  · exact ⟨mask3, pt3⟩
  · exact ⟨mask4, pt4⟩
  · exact ⟨mask5, pt5⟩
  · exact ⟨mask6, pt6⟩
  · exact ⟨mask7, pt7⟩
  · exact ⟨mask8, pt8⟩
  · exact ⟨mask9, pt9⟩
  · exact ⟨mask10, pt10⟩
  · exact ⟨mask11, pt11⟩
  · exact ⟨mask12, pt12⟩
  · exact ⟨mask13, pt13⟩
  · exact ⟨mask14, pt14⟩
  · exact ⟨mask15, pt15⟩
  · exact ⟨mask16, pt16⟩
  · exact ⟨mask17, pt17⟩
  · exact ⟨mask18, pt18⟩
  · exact ⟨mask19, pt19⟩
  · exact ⟨mask20, pt20⟩
  · exact ⟨mask21, pt21⟩
  · exact ⟨mask22, pt22⟩
  · exact ⟨mask23, pt23⟩
  · exact ⟨mask24, pt24⟩
  · exact ⟨mask25, pt25⟩
  · exact ⟨mask26, pt26⟩
  · exact ⟨mask27, pt27⟩
  · exact ⟨mask28, pt28⟩
  · exact ⟨mask29, pt29⟩
  · exact ⟨mask30, pt30⟩
  · exact ⟨mask31, pt31⟩
  · exact ⟨mask32, pt32⟩
  · exact ⟨mask33, pt33⟩
  · exact ⟨mask34, pt34⟩
  · exact ⟨mask35, pt35⟩
  · exact ⟨mask36, pt36⟩
  · exact ⟨mask37, pt37⟩
  · exact ⟨mask38, pt38⟩
  · exact ⟨mask39, pt39⟩
  · exact ⟨mask40, pt40⟩
  · exact ⟨mask41, pt41⟩
  · exact ⟨mask42, pt42⟩
  · exact ⟨mask43, pt43⟩
  · exact ⟨mask44, pt44⟩
  · exact ⟨mask45, pt45⟩
  · exact ⟨mask46, pt46⟩
  · exact ⟨mask47, pt47⟩
  · exact ⟨mask48, pt48⟩
  · exact ⟨mask49, pt49⟩
  · exact ⟨mask50, pt50⟩
  · exact ⟨mask51, pt51⟩
  · exact ⟨mask52, pt52⟩
  · exact ⟨mask53, pt53⟩
  · exact ⟨mask54, pt54⟩
  · exact ⟨mask55, pt55⟩
  · exact ⟨mask56, pt56⟩
  · exact ⟨mask57, pt57⟩
  · exact ⟨mask58, pt58⟩
  · exact ⟨mask59, pt59⟩
  · exact ⟨mask60, pt60⟩
  · exact ⟨mask61, pt61⟩
  · exact ⟨mask62, pt62⟩
  · exact ⟨mask63, pt63⟩
  · exact ⟨mask64, pt64⟩
  · exact ⟨mask65, pt65⟩
  · exact ⟨mask66, pt66⟩
  · exact ⟨mask67, pt67⟩

#print axioms first_cases
end SparsePowers.Certificate.Orbit
