import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem pass52_0_0 : sweep 52 0 1 0 = true := by decide +kernel
private theorem pass52_0_1 : sweep 52 0 1 1 = true := by decide +kernel
private theorem pass52_0_2 : sweep 52 0 1 2 = true := by decide +kernel
private theorem pass52_0_3 : sweep 52 0 1 3 = true := by decide +kernel
private theorem pass52_0_4 : sweep 52 0 1 4 = true := by decide +kernel
private theorem pass52_0_5 : sweep 52 0 1 5 = true := by decide +kernel
private theorem pass52_0_6 : sweep 52 0 1 6 = true := by decide +kernel
private theorem pass52_0_7 : sweep 52 0 1 7 = true := by decide +kernel
private theorem pass52_0_8 : sweep 52 0 1 8 = true := by decide +kernel
private theorem pass52_0_9 : sweep 52 0 1 9 = true := by decide +kernel
private theorem pass52_0_10 : sweep 52 0 1 10 = true := by decide +kernel
private theorem pass52_0_11 : sweep 52 0 1 11 = true := by decide +kernel
private theorem pass52_0_12 : sweep 52 0 1 12 = true := by decide +kernel
private theorem pass52_0_13 : sweep 52 0 1 13 = true := by decide +kernel
private theorem pass52_0_14 : sweep 52 0 1 14 = true := by decide +kernel
private theorem pass52_0_15 : sweep 52 0 1 15 = true := by decide +kernel
private theorem pass52_0_16 : sweep 52 0 1 16 = true := by decide +kernel
private theorem ready52_0 : Cover 52 0 :=
  Or.inr (add_spans (sweep 52 0 1) 0 8 9
 (add_spans (sweep 52 0 1) 0 4 4
 (add_spans (sweep 52 0 1) 0 2 2
 (add_spans (sweep 52 0 1) 0 1 1
 (start_point (sweep 52 0 1) 0 pass52_0_0)
 (start_point (sweep 52 0 1) 1 pass52_0_1))
 (add_spans (sweep 52 0 1) 2 1 1
 (start_point (sweep 52 0 1) 2 pass52_0_2)
 (start_point (sweep 52 0 1) 3 pass52_0_3)))
 (add_spans (sweep 52 0 1) 4 2 2
 (add_spans (sweep 52 0 1) 4 1 1
 (start_point (sweep 52 0 1) 4 pass52_0_4)
 (start_point (sweep 52 0 1) 5 pass52_0_5))
 (add_spans (sweep 52 0 1) 6 1 1
 (start_point (sweep 52 0 1) 6 pass52_0_6)
 (start_point (sweep 52 0 1) 7 pass52_0_7))))
 (add_spans (sweep 52 0 1) 8 4 5
 (add_spans (sweep 52 0 1) 8 2 2
 (add_spans (sweep 52 0 1) 8 1 1
 (start_point (sweep 52 0 1) 8 pass52_0_8)
 (start_point (sweep 52 0 1) 9 pass52_0_9))
 (add_spans (sweep 52 0 1) 10 1 1
 (start_point (sweep 52 0 1) 10 pass52_0_10)
 (start_point (sweep 52 0 1) 11 pass52_0_11)))
 (add_spans (sweep 52 0 1) 12 2 3
 (add_spans (sweep 52 0 1) 12 1 1
 (start_point (sweep 52 0 1) 12 pass52_0_12)
 (start_point (sweep 52 0 1) 13 pass52_0_13))
 (add_spans (sweep 52 0 1) 14 1 2
 (start_point (sweep 52 0 1) 14 pass52_0_14)
 (add_spans (sweep 52 0 1) 15 1 1
 (start_point (sweep 52 0 1) 15 pass52_0_15)
 (start_point (sweep 52 0 1) 16 pass52_0_16))))))
private theorem ready52_1 : Cover 52 1 := single (by decide +kernel)
private theorem ready52_2 : Cover 52 2 := single (by decide +kernel)
private theorem ready52_3 : Cover 52 3 := single (by decide +kernel)
private theorem ready52_4 : Cover 52 4 := single (by decide +kernel)
private theorem ready52_5 : Cover 52 5 := single (by decide +kernel)
private theorem ready52_6 : Cover 52 6 := single (by decide +kernel)
private theorem ready52_7 : Cover 52 7 := single (by decide +kernel)
private theorem ready52_8 : Cover 52 8 := single (by decide +kernel)
private theorem ready52_9 : Cover 52 9 := single (by decide +kernel)
private theorem ready52_10 : Cover 52 10 := single (by decide +kernel)
private theorem ready52_11 : Cover 52 11 := single (by decide +kernel)
private theorem ready52_12 : Cover 52 12 := single (by decide +kernel)
private theorem ready52_13 : Cover 52 13 := single (by decide +kernel)
private theorem ready52_14 : Cover 52 14 := single (by decide +kernel)
private theorem ready52_15 : Cover 52 15 := single (by decide +kernel)
private theorem ready52_16 : Cover 52 16 := single (by decide +kernel)
private theorem ready52_17 : Cover 52 17 := single (by decide +kernel)
private theorem ready52_18 : Cover 52 18 := single (by decide +kernel)
private theorem ready52_19 : Cover 52 19 := single (by decide +kernel)
private theorem ready52_20 : Cover 52 20 := single (by decide +kernel)
private theorem ready52_21 : Cover 52 21 := single (by decide +kernel)
private theorem ready52_22 : Cover 52 22 := single (by decide +kernel)
private theorem ready52_23 : Cover 52 23 := single (by decide +kernel)
private theorem pass52_24_0 : sweep 52 24 1 0 = true := by decide +kernel
private theorem pass52_24_1 : sweep 52 24 1 1 = true := by decide +kernel
private theorem pass52_24_2 : sweep 52 24 1 2 = true := by decide +kernel
private theorem pass52_24_3 : sweep 52 24 1 3 = true := by decide +kernel
private theorem pass52_24_4 : sweep 52 24 1 4 = true := by decide +kernel
private theorem pass52_24_5 : sweep 52 24 1 5 = true := by decide +kernel
private theorem pass52_24_6 : sweep 52 24 1 6 = true := by decide +kernel
private theorem pass52_24_7 : sweep 52 24 1 7 = true := by decide +kernel
private theorem pass52_24_8 : sweep 52 24 1 8 = true := by decide +kernel
private theorem pass52_24_9 : sweep 52 24 1 9 = true := by decide +kernel
private theorem pass52_24_10 : sweep 52 24 1 10 = true := by decide +kernel
private theorem pass52_24_11 : sweep 52 24 1 11 = true := by decide +kernel
private theorem pass52_24_12 : sweep 52 24 1 12 = true := by decide +kernel
private theorem pass52_24_13 : sweep 52 24 1 13 = true := by decide +kernel
private theorem pass52_24_14 : sweep 52 24 1 14 = true := by decide +kernel
private theorem pass52_24_15 : sweep 52 24 1 15 = true := by decide +kernel
private theorem pass52_24_16 : sweep 52 24 1 16 = true := by decide +kernel
private theorem ready52_24 : Cover 52 24 :=
  Or.inr (add_spans (sweep 52 24 1) 0 8 9
 (add_spans (sweep 52 24 1) 0 4 4
 (add_spans (sweep 52 24 1) 0 2 2
 (add_spans (sweep 52 24 1) 0 1 1
 (start_point (sweep 52 24 1) 0 pass52_24_0)
 (start_point (sweep 52 24 1) 1 pass52_24_1))
 (add_spans (sweep 52 24 1) 2 1 1
 (start_point (sweep 52 24 1) 2 pass52_24_2)
 (start_point (sweep 52 24 1) 3 pass52_24_3)))
 (add_spans (sweep 52 24 1) 4 2 2
 (add_spans (sweep 52 24 1) 4 1 1
 (start_point (sweep 52 24 1) 4 pass52_24_4)
 (start_point (sweep 52 24 1) 5 pass52_24_5))
 (add_spans (sweep 52 24 1) 6 1 1
 (start_point (sweep 52 24 1) 6 pass52_24_6)
 (start_point (sweep 52 24 1) 7 pass52_24_7))))
 (add_spans (sweep 52 24 1) 8 4 5
 (add_spans (sweep 52 24 1) 8 2 2
 (add_spans (sweep 52 24 1) 8 1 1
 (start_point (sweep 52 24 1) 8 pass52_24_8)
 (start_point (sweep 52 24 1) 9 pass52_24_9))
 (add_spans (sweep 52 24 1) 10 1 1
 (start_point (sweep 52 24 1) 10 pass52_24_10)
 (start_point (sweep 52 24 1) 11 pass52_24_11)))
 (add_spans (sweep 52 24 1) 12 2 3
 (add_spans (sweep 52 24 1) 12 1 1
 (start_point (sweep 52 24 1) 12 pass52_24_12)
 (start_point (sweep 52 24 1) 13 pass52_24_13))
 (add_spans (sweep 52 24 1) 14 1 2
 (start_point (sweep 52 24 1) 14 pass52_24_14)
 (add_spans (sweep 52 24 1) 15 1 1
 (start_point (sweep 52 24 1) 15 pass52_24_15)
 (start_point (sweep 52 24 1) 16 pass52_24_16))))))
private theorem ready52_25 : Cover 52 25 := single (by decide +kernel)
private theorem ready52_26 : Cover 52 26 := single (by decide +kernel)
private theorem ready52_27 : Cover 52 27 := single (by decide +kernel)
private theorem ready52_28 : Cover 52 28 := single (by decide +kernel)
private theorem ready52_29 : Cover 52 29 := single (by decide +kernel)
private theorem ready52_30 : Cover 52 30 := single (by decide +kernel)
private theorem ready52_31 : Cover 52 31 := single (by decide +kernel)
theorem keySet52 : AllKeys 52 := by
  intro v hv
  interval_cases v
  · exact ready52_0
  · exact ready52_1
  · exact ready52_2
  · exact ready52_3
  · exact ready52_4
  · exact ready52_5
  · exact ready52_6
  · exact ready52_7
  · exact ready52_8
  · exact ready52_9
  · exact ready52_10
  · exact ready52_11
  · exact ready52_12
  · exact ready52_13
  · exact ready52_14
  · exact ready52_15
  · exact ready52_16
  · exact ready52_17
  · exact ready52_18
  · exact ready52_19
  · exact ready52_20
  · exact ready52_21
  · exact ready52_22
  · exact ready52_23
  · exact ready52_24
  · exact ready52_25
  · exact ready52_26
  · exact ready52_27
  · exact ready52_28
  · exact ready52_29
  · exact ready52_30
  · exact ready52_31
#print axioms keySet52

end SparsePowers.FrontJoin.Triangle.Direct
