import TriSet40
import TriSet48
import TriSet44
import TriSet36
import TriSet51
import TriSet43
import TriSet47
import TriSet52
import TriSet50
import TriSet42
import TriSet46
import TriSet4
import TriSet8
import TriSet12
import TriSet16
import TriSet20
import TriSet24
import TriSet28
import TriSet32
import TriSet37
import TriSet45
import TriSet55

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
theorem covered : ∀ j ∈ shortJ, AllKeys j := by
  intro j hj
  rw [show shortJ = [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 62, 66, 67] by decide +kernel] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact keySet4
  · exact keySet5
  · exact keySet6
  · exact keySet7
  · exact keySet8
  · exact keySet9
  · exact keySet10
  · exact keySet11
  · exact keySet12
  · exact keySet13
  · exact keySet14
  · exact keySet15
  · exact keySet16
  · exact keySet17
  · exact keySet18
  · exact keySet19
  · exact keySet20
  · exact keySet21
  · exact keySet22
  · exact keySet23
  · exact keySet24
  · exact keySet25
  · exact keySet26
  · exact keySet27
  · exact keySet28
  · exact keySet29
  · exact keySet30
  · exact keySet31
  · exact keySet32
  · exact keySet33
  · exact keySet34
  · exact keySet35
  · exact keySet36
  · exact keySet37
  · exact keySet38
  · exact keySet39
  · exact keySet40
  · exact keySet41
  · exact keySet42
  · exact keySet43
  · exact keySet44
  · exact keySet45
  · exact keySet46
  · exact keySet47
  · exact keySet48
  · exact keySet49
  · exact keySet50
  · exact keySet51
  · exact keySet52
  · exact keySet53
  · exact keySet54
  · exact keySet55
  · exact keySet56
  · exact keySet57
  · exact keySet58
  · exact keySet59
  · exact keySet62
  · exact keySet66
  · exact keySet67
#print axioms covered
end SparsePowers.FrontJoin.Triangle.Direct
