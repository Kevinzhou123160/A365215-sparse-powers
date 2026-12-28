import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready47_0 : Cover 47 0 := single (by decide +kernel)
private theorem ready47_1 : Cover 47 1 := single (by decide +kernel)
private theorem ready47_2 : Cover 47 2 := single (by decide +kernel)
private theorem ready47_3 : Cover 47 3 := single (by decide +kernel)
private theorem ready47_4 : Cover 47 4 := single (by decide +kernel)
private theorem ready47_5 : Cover 47 5 := single (by decide +kernel)
private theorem ready47_6 : Cover 47 6 := single (by decide +kernel)
private theorem ready47_7 : Cover 47 7 := single (by decide +kernel)
private theorem pass47_8_0 : sweep 47 8 1 0 = true := by decide +kernel
private theorem pass47_8_1 : sweep 47 8 1 1 = true := by decide +kernel
private theorem pass47_8_2 : sweep 47 8 1 2 = true := by decide +kernel
private theorem pass47_8_3 : sweep 47 8 1 3 = true := by decide +kernel
private theorem pass47_8_4 : sweep 47 8 1 4 = true := by decide +kernel
private theorem pass47_8_5 : sweep 47 8 1 5 = true := by decide +kernel
private theorem pass47_8_6 : sweep 47 8 1 6 = true := by decide +kernel
private theorem pass47_8_7 : sweep 47 8 1 7 = true := by decide +kernel
private theorem pass47_8_8 : sweep 47 8 1 8 = true := by decide +kernel
private theorem pass47_8_9 : sweep 47 8 1 9 = true := by decide +kernel
private theorem pass47_8_10 : sweep 47 8 1 10 = true := by decide +kernel
private theorem pass47_8_11 : sweep 47 8 1 11 = true := by decide +kernel
private theorem pass47_8_12 : sweep 47 8 1 12 = true := by decide +kernel
private theorem pass47_8_13 : sweep 47 8 1 13 = true := by decide +kernel
private theorem pass47_8_14 : sweep 47 8 1 14 = true := by decide +kernel
private theorem pass47_8_15 : sweep 47 8 1 15 = true := by decide +kernel
private theorem pass47_8_16 : sweep 47 8 1 16 = true := by decide +kernel
private theorem ready47_8 : Cover 47 8 :=
  Or.inr (add_spans (sweep 47 8 1) 0 8 9
 (add_spans (sweep 47 8 1) 0 4 4
 (add_spans (sweep 47 8 1) 0 2 2
 (add_spans (sweep 47 8 1) 0 1 1
 (start_point (sweep 47 8 1) 0 pass47_8_0)
 (start_point (sweep 47 8 1) 1 pass47_8_1))
 (add_spans (sweep 47 8 1) 2 1 1
 (start_point (sweep 47 8 1) 2 pass47_8_2)
 (start_point (sweep 47 8 1) 3 pass47_8_3)))
 (add_spans (sweep 47 8 1) 4 2 2
 (add_spans (sweep 47 8 1) 4 1 1
 (start_point (sweep 47 8 1) 4 pass47_8_4)
 (start_point (sweep 47 8 1) 5 pass47_8_5))
 (add_spans (sweep 47 8 1) 6 1 1
 (start_point (sweep 47 8 1) 6 pass47_8_6)
 (start_point (sweep 47 8 1) 7 pass47_8_7))))
 (add_spans (sweep 47 8 1) 8 4 5
 (add_spans (sweep 47 8 1) 8 2 2
 (add_spans (sweep 47 8 1) 8 1 1
 (start_point (sweep 47 8 1) 8 pass47_8_8)
 (start_point (sweep 47 8 1) 9 pass47_8_9))
 (add_spans (sweep 47 8 1) 10 1 1
 (start_point (sweep 47 8 1) 10 pass47_8_10)
 (start_point (sweep 47 8 1) 11 pass47_8_11)))
 (add_spans (sweep 47 8 1) 12 2 3
 (add_spans (sweep 47 8 1) 12 1 1
 (start_point (sweep 47 8 1) 12 pass47_8_12)
 (start_point (sweep 47 8 1) 13 pass47_8_13))
 (add_spans (sweep 47 8 1) 14 1 2
 (start_point (sweep 47 8 1) 14 pass47_8_14)
 (add_spans (sweep 47 8 1) 15 1 1
 (start_point (sweep 47 8 1) 15 pass47_8_15)
 (start_point (sweep 47 8 1) 16 pass47_8_16))))))
private theorem ready47_9 : Cover 47 9 := single (by decide +kernel)
private theorem ready47_10 : Cover 47 10 := single (by decide +kernel)
private theorem ready47_11 : Cover 47 11 := single (by decide +kernel)
private theorem ready47_12 : Cover 47 12 := single (by decide +kernel)
private theorem ready47_13 : Cover 47 13 := single (by decide +kernel)
private theorem ready47_14 : Cover 47 14 := single (by decide +kernel)
private theorem ready47_15 : Cover 47 15 := single (by decide +kernel)
private theorem ready47_16 : Cover 47 16 := single (by decide +kernel)
private theorem ready47_17 : Cover 47 17 := single (by decide +kernel)
private theorem ready47_18 : Cover 47 18 := single (by decide +kernel)
private theorem ready47_19 : Cover 47 19 := single (by decide +kernel)
private theorem ready47_20 : Cover 47 20 := single (by decide +kernel)
private theorem ready47_21 : Cover 47 21 := single (by decide +kernel)
private theorem ready47_22 : Cover 47 22 := single (by decide +kernel)
private theorem ready47_23 : Cover 47 23 := single (by decide +kernel)
private theorem ready47_24 : Cover 47 24 := single (by decide +kernel)
private theorem ready47_25 : Cover 47 25 := single (by decide +kernel)
private theorem ready47_26 : Cover 47 26 := single (by decide +kernel)
private theorem ready47_27 : Cover 47 27 := single (by decide +kernel)
private theorem ready47_28 : Cover 47 28 := single (by decide +kernel)
private theorem ready47_29 : Cover 47 29 := single (by decide +kernel)
private theorem ready47_30 : Cover 47 30 := single (by decide +kernel)
private theorem ready47_31 : Cover 47 31 := single (by decide +kernel)
theorem keySet47 : AllKeys 47 := by
  intro v hv
  interval_cases v
  · exact ready47_0
  · exact ready47_1
  · exact ready47_2
  · exact ready47_3
  · exact ready47_4
  · exact ready47_5
  · exact ready47_6
  · exact ready47_7
  · exact ready47_8
  · exact ready47_9
  · exact ready47_10
  · exact ready47_11
  · exact ready47_12
  · exact ready47_13
  · exact ready47_14
  · exact ready47_15
  · exact ready47_16
  · exact ready47_17
  · exact ready47_18
  · exact ready47_19
  · exact ready47_20
  · exact ready47_21
  · exact ready47_22
  · exact ready47_23
  · exact ready47_24
  · exact ready47_25
  · exact ready47_26
  · exact ready47_27
  · exact ready47_28
  · exact ready47_29
  · exact ready47_30
  · exact ready47_31
#print axioms keySet47

end SparsePowers.FrontJoin.Triangle.Direct
