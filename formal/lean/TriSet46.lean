import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready46_0 : Cover 46 0 := single (by decide +kernel)
private theorem ready46_1 : Cover 46 1 := single (by decide +kernel)
private theorem ready46_2 : Cover 46 2 := single (by decide +kernel)
private theorem ready46_3 : Cover 46 3 := single (by decide +kernel)
private theorem ready46_4 : Cover 46 4 := single (by decide +kernel)
private theorem ready46_5 : Cover 46 5 := single (by decide +kernel)
private theorem ready46_6 : Cover 46 6 := single (by decide +kernel)
private theorem ready46_7 : Cover 46 7 := single (by decide +kernel)
private theorem ready46_8 : Cover 46 8 := single (by decide +kernel)
private theorem ready46_9 : Cover 46 9 := single (by decide +kernel)
private theorem ready46_10 : Cover 46 10 := single (by decide +kernel)
private theorem ready46_11 : Cover 46 11 := single (by decide +kernel)
private theorem ready46_12 : Cover 46 12 := single (by decide +kernel)
private theorem ready46_13 : Cover 46 13 := single (by decide +kernel)
private theorem ready46_14 : Cover 46 14 := single (by decide +kernel)
private theorem ready46_15 : Cover 46 15 := single (by decide +kernel)
private theorem ready46_16 : Cover 46 16 := single (by decide +kernel)
private theorem ready46_17 : Cover 46 17 := single (by decide +kernel)
private theorem ready46_18 : Cover 46 18 := single (by decide +kernel)
private theorem ready46_19 : Cover 46 19 := single (by decide +kernel)
private theorem ready46_20 : Cover 46 20 := single (by decide +kernel)
private theorem ready46_21 : Cover 46 21 := single (by decide +kernel)
private theorem ready46_22 : Cover 46 22 := single (by decide +kernel)
private theorem ready46_23 : Cover 46 23 := single (by decide +kernel)
private theorem ready46_24 : Cover 46 24 := single (by decide +kernel)
private theorem ready46_25 : Cover 46 25 := single (by decide +kernel)
private theorem ready46_26 : Cover 46 26 := single (by decide +kernel)
private theorem ready46_27 : Cover 46 27 := single (by decide +kernel)
private theorem ready46_28 : Cover 46 28 := single (by decide +kernel)
private theorem ready46_29 : Cover 46 29 := single (by decide +kernel)
private theorem ready46_30 : Cover 46 30 := single (by decide +kernel)
private theorem ready46_31 : Cover 46 31 := single (by decide +kernel)
theorem keySet46 : AllKeys 46 := by
  intro v hv
  interval_cases v
  · exact ready46_0
  · exact ready46_1
  · exact ready46_2
  · exact ready46_3
  · exact ready46_4
  · exact ready46_5
  · exact ready46_6
  · exact ready46_7
  · exact ready46_8
  · exact ready46_9
  · exact ready46_10
  · exact ready46_11
  · exact ready46_12
  · exact ready46_13
  · exact ready46_14
  · exact ready46_15
  · exact ready46_16
  · exact ready46_17
  · exact ready46_18
  · exact ready46_19
  · exact ready46_20
  · exact ready46_21
  · exact ready46_22
  · exact ready46_23
  · exact ready46_24
  · exact ready46_25
  · exact ready46_26
  · exact ready46_27
  · exact ready46_28
  · exact ready46_29
  · exact ready46_30
  · exact ready46_31
#print axioms keySet46

end SparsePowers.FrontJoin.Triangle.Direct
