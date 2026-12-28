import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready43_0 : Cover 43 0 := single (by decide +kernel)
private theorem ready43_1 : Cover 43 1 := single (by decide +kernel)
private theorem ready43_2 : Cover 43 2 := single (by decide +kernel)
private theorem ready43_3 : Cover 43 3 := single (by decide +kernel)
private theorem ready43_4 : Cover 43 4 := single (by decide +kernel)
private theorem pass43_5_0 : sweep 43 5 1 0 = true := by decide +kernel
private theorem pass43_5_1 : sweep 43 5 1 1 = true := by decide +kernel
private theorem pass43_5_2 : sweep 43 5 1 2 = true := by decide +kernel
private theorem pass43_5_3 : sweep 43 5 1 3 = true := by decide +kernel
private theorem pass43_5_4 : sweep 43 5 1 4 = true := by decide +kernel
private theorem pass43_5_5 : sweep 43 5 1 5 = true := by decide +kernel
private theorem pass43_5_6 : sweep 43 5 1 6 = true := by decide +kernel
private theorem pass43_5_7 : sweep 43 5 1 7 = true := by decide +kernel
private theorem pass43_5_8 : sweep 43 5 1 8 = true := by decide +kernel
private theorem pass43_5_9 : sweep 43 5 1 9 = true := by decide +kernel
private theorem pass43_5_10 : sweep 43 5 1 10 = true := by decide +kernel
private theorem pass43_5_11 : sweep 43 5 1 11 = true := by decide +kernel
private theorem pass43_5_12 : sweep 43 5 1 12 = true := by decide +kernel
private theorem pass43_5_13 : sweep 43 5 1 13 = true := by decide +kernel
private theorem pass43_5_14 : sweep 43 5 1 14 = true := by decide +kernel
private theorem pass43_5_15 : sweep 43 5 1 15 = true := by decide +kernel
private theorem pass43_5_16 : sweep 43 5 1 16 = true := by decide +kernel
private theorem ready43_5 : Cover 43 5 :=
  Or.inr (add_spans (sweep 43 5 1) 0 8 9
 (add_spans (sweep 43 5 1) 0 4 4
 (add_spans (sweep 43 5 1) 0 2 2
 (add_spans (sweep 43 5 1) 0 1 1
 (start_point (sweep 43 5 1) 0 pass43_5_0)
 (start_point (sweep 43 5 1) 1 pass43_5_1))
 (add_spans (sweep 43 5 1) 2 1 1
 (start_point (sweep 43 5 1) 2 pass43_5_2)
 (start_point (sweep 43 5 1) 3 pass43_5_3)))
 (add_spans (sweep 43 5 1) 4 2 2
 (add_spans (sweep 43 5 1) 4 1 1
 (start_point (sweep 43 5 1) 4 pass43_5_4)
 (start_point (sweep 43 5 1) 5 pass43_5_5))
 (add_spans (sweep 43 5 1) 6 1 1
 (start_point (sweep 43 5 1) 6 pass43_5_6)
 (start_point (sweep 43 5 1) 7 pass43_5_7))))
 (add_spans (sweep 43 5 1) 8 4 5
 (add_spans (sweep 43 5 1) 8 2 2
 (add_spans (sweep 43 5 1) 8 1 1
 (start_point (sweep 43 5 1) 8 pass43_5_8)
 (start_point (sweep 43 5 1) 9 pass43_5_9))
 (add_spans (sweep 43 5 1) 10 1 1
 (start_point (sweep 43 5 1) 10 pass43_5_10)
 (start_point (sweep 43 5 1) 11 pass43_5_11)))
 (add_spans (sweep 43 5 1) 12 2 3
 (add_spans (sweep 43 5 1) 12 1 1
 (start_point (sweep 43 5 1) 12 pass43_5_12)
 (start_point (sweep 43 5 1) 13 pass43_5_13))
 (add_spans (sweep 43 5 1) 14 1 2
 (start_point (sweep 43 5 1) 14 pass43_5_14)
 (add_spans (sweep 43 5 1) 15 1 1
 (start_point (sweep 43 5 1) 15 pass43_5_15)
 (start_point (sweep 43 5 1) 16 pass43_5_16))))))
private theorem ready43_6 : Cover 43 6 := single (by decide +kernel)
private theorem ready43_7 : Cover 43 7 := single (by decide +kernel)
private theorem ready43_8 : Cover 43 8 := single (by decide +kernel)
private theorem ready43_9 : Cover 43 9 := single (by decide +kernel)
private theorem ready43_10 : Cover 43 10 := single (by decide +kernel)
private theorem ready43_11 : Cover 43 11 := single (by decide +kernel)
private theorem ready43_12 : Cover 43 12 := single (by decide +kernel)
private theorem ready43_13 : Cover 43 13 := single (by decide +kernel)
private theorem ready43_14 : Cover 43 14 := single (by decide +kernel)
private theorem ready43_15 : Cover 43 15 := single (by decide +kernel)
private theorem ready43_16 : Cover 43 16 := single (by decide +kernel)
private theorem ready43_17 : Cover 43 17 := single (by decide +kernel)
private theorem ready43_18 : Cover 43 18 := single (by decide +kernel)
private theorem ready43_19 : Cover 43 19 := single (by decide +kernel)
private theorem ready43_20 : Cover 43 20 := single (by decide +kernel)
private theorem ready43_21 : Cover 43 21 := single (by decide +kernel)
private theorem ready43_22 : Cover 43 22 := single (by decide +kernel)
private theorem ready43_23 : Cover 43 23 := single (by decide +kernel)
private theorem ready43_24 : Cover 43 24 := single (by decide +kernel)
private theorem ready43_25 : Cover 43 25 := single (by decide +kernel)
private theorem ready43_26 : Cover 43 26 := single (by decide +kernel)
private theorem ready43_27 : Cover 43 27 := single (by decide +kernel)
private theorem ready43_28 : Cover 43 28 := single (by decide +kernel)
private theorem ready43_29 : Cover 43 29 := single (by decide +kernel)
private theorem ready43_30 : Cover 43 30 := single (by decide +kernel)
private theorem ready43_31 : Cover 43 31 := single (by decide +kernel)
theorem keySet43 : AllKeys 43 := by
  intro v hv
  interval_cases v
  · exact ready43_0
  · exact ready43_1
  · exact ready43_2
  · exact ready43_3
  · exact ready43_4
  · exact ready43_5
  · exact ready43_6
  · exact ready43_7
  · exact ready43_8
  · exact ready43_9
  · exact ready43_10
  · exact ready43_11
  · exact ready43_12
  · exact ready43_13
  · exact ready43_14
  · exact ready43_15
  · exact ready43_16
  · exact ready43_17
  · exact ready43_18
  · exact ready43_19
  · exact ready43_20
  · exact ready43_21
  · exact ready43_22
  · exact ready43_23
  · exact ready43_24
  · exact ready43_25
  · exact ready43_26
  · exact ready43_27
  · exact ready43_28
  · exact ready43_29
  · exact ready43_30
  · exact ready43_31
#print axioms keySet43

end SparsePowers.FrontJoin.Triangle.Direct
