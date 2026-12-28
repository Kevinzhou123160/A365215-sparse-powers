import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready42_0 : Cover 42 0 := single (by decide +kernel)
private theorem ready42_1 : Cover 42 1 := single (by decide +kernel)
private theorem ready42_2 : Cover 42 2 := single (by decide +kernel)
private theorem ready42_3 : Cover 42 3 := single (by decide +kernel)
private theorem ready42_4 : Cover 42 4 := single (by decide +kernel)
private theorem ready42_5 : Cover 42 5 := single (by decide +kernel)
private theorem ready42_6 : Cover 42 6 := single (by decide +kernel)
private theorem ready42_7 : Cover 42 7 := single (by decide +kernel)
private theorem ready42_8 : Cover 42 8 := single (by decide +kernel)
private theorem ready42_9 : Cover 42 9 := single (by decide +kernel)
private theorem ready42_10 : Cover 42 10 := single (by decide +kernel)
private theorem ready42_11 : Cover 42 11 := single (by decide +kernel)
private theorem ready42_12 : Cover 42 12 := single (by decide +kernel)
private theorem ready42_13 : Cover 42 13 := single (by decide +kernel)
private theorem ready42_14 : Cover 42 14 := single (by decide +kernel)
private theorem ready42_15 : Cover 42 15 := single (by decide +kernel)
private theorem ready42_16 : Cover 42 16 := single (by decide +kernel)
private theorem ready42_17 : Cover 42 17 := single (by decide +kernel)
private theorem ready42_18 : Cover 42 18 := single (by decide +kernel)
private theorem ready42_19 : Cover 42 19 := single (by decide +kernel)
private theorem ready42_20 : Cover 42 20 := single (by decide +kernel)
private theorem ready42_21 : Cover 42 21 := single (by decide +kernel)
private theorem ready42_22 : Cover 42 22 := single (by decide +kernel)
private theorem ready42_23 : Cover 42 23 := single (by decide +kernel)
private theorem ready42_24 : Cover 42 24 := single (by decide +kernel)
private theorem ready42_25 : Cover 42 25 := single (by decide +kernel)
private theorem ready42_26 : Cover 42 26 := single (by decide +kernel)
private theorem ready42_27 : Cover 42 27 := single (by decide +kernel)
private theorem ready42_28 : Cover 42 28 := single (by decide +kernel)
private theorem ready42_29 : Cover 42 29 := single (by decide +kernel)
private theorem ready42_30 : Cover 42 30 := single (by decide +kernel)
private theorem ready42_31 : Cover 42 31 := single (by decide +kernel)
theorem keySet42 : AllKeys 42 := by
  intro v hv
  interval_cases v
  · exact ready42_0
  · exact ready42_1
  · exact ready42_2
  · exact ready42_3
  · exact ready42_4
  · exact ready42_5
  · exact ready42_6
  · exact ready42_7
  · exact ready42_8
  · exact ready42_9
  · exact ready42_10
  · exact ready42_11
  · exact ready42_12
  · exact ready42_13
  · exact ready42_14
  · exact ready42_15
  · exact ready42_16
  · exact ready42_17
  · exact ready42_18
  · exact ready42_19
  · exact ready42_20
  · exact ready42_21
  · exact ready42_22
  · exact ready42_23
  · exact ready42_24
  · exact ready42_25
  · exact ready42_26
  · exact ready42_27
  · exact ready42_28
  · exact ready42_29
  · exact ready42_30
  · exact ready42_31
#print axioms keySet42

end SparsePowers.FrontJoin.Triangle.Direct
