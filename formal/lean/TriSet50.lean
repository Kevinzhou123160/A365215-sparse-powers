import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem pass50_0_0 : sweep 50 0 1 0 = true := by decide +kernel
private theorem pass50_0_1 : sweep 50 0 1 1 = true := by decide +kernel
private theorem pass50_0_2 : sweep 50 0 1 2 = true := by decide +kernel
private theorem pass50_0_3 : sweep 50 0 1 3 = true := by decide +kernel
private theorem pass50_0_4 : sweep 50 0 1 4 = true := by decide +kernel
private theorem pass50_0_5 : sweep 50 0 1 5 = true := by decide +kernel
private theorem pass50_0_6 : sweep 50 0 1 6 = true := by decide +kernel
private theorem pass50_0_7 : sweep 50 0 1 7 = true := by decide +kernel
private theorem pass50_0_8 : sweep 50 0 1 8 = true := by decide +kernel
private theorem pass50_0_9 : sweep 50 0 1 9 = true := by decide +kernel
private theorem pass50_0_10 : sweep 50 0 1 10 = true := by decide +kernel
private theorem pass50_0_11 : sweep 50 0 1 11 = true := by decide +kernel
private theorem pass50_0_12 : sweep 50 0 1 12 = true := by decide +kernel
private theorem pass50_0_13 : sweep 50 0 1 13 = true := by decide +kernel
private theorem pass50_0_14 : sweep 50 0 1 14 = true := by decide +kernel
private theorem pass50_0_15 : sweep 50 0 1 15 = true := by decide +kernel
private theorem pass50_0_16 : sweep 50 0 1 16 = true := by decide +kernel
private theorem ready50_0 : Cover 50 0 :=
  Or.inr (add_spans (sweep 50 0 1) 0 8 9
 (add_spans (sweep 50 0 1) 0 4 4
 (add_spans (sweep 50 0 1) 0 2 2
 (add_spans (sweep 50 0 1) 0 1 1
 (start_point (sweep 50 0 1) 0 pass50_0_0)
 (start_point (sweep 50 0 1) 1 pass50_0_1))
 (add_spans (sweep 50 0 1) 2 1 1
 (start_point (sweep 50 0 1) 2 pass50_0_2)
 (start_point (sweep 50 0 1) 3 pass50_0_3)))
 (add_spans (sweep 50 0 1) 4 2 2
 (add_spans (sweep 50 0 1) 4 1 1
 (start_point (sweep 50 0 1) 4 pass50_0_4)
 (start_point (sweep 50 0 1) 5 pass50_0_5))
 (add_spans (sweep 50 0 1) 6 1 1
 (start_point (sweep 50 0 1) 6 pass50_0_6)
 (start_point (sweep 50 0 1) 7 pass50_0_7))))
 (add_spans (sweep 50 0 1) 8 4 5
 (add_spans (sweep 50 0 1) 8 2 2
 (add_spans (sweep 50 0 1) 8 1 1
 (start_point (sweep 50 0 1) 8 pass50_0_8)
 (start_point (sweep 50 0 1) 9 pass50_0_9))
 (add_spans (sweep 50 0 1) 10 1 1
 (start_point (sweep 50 0 1) 10 pass50_0_10)
 (start_point (sweep 50 0 1) 11 pass50_0_11)))
 (add_spans (sweep 50 0 1) 12 2 3
 (add_spans (sweep 50 0 1) 12 1 1
 (start_point (sweep 50 0 1) 12 pass50_0_12)
 (start_point (sweep 50 0 1) 13 pass50_0_13))
 (add_spans (sweep 50 0 1) 14 1 2
 (start_point (sweep 50 0 1) 14 pass50_0_14)
 (add_spans (sweep 50 0 1) 15 1 1
 (start_point (sweep 50 0 1) 15 pass50_0_15)
 (start_point (sweep 50 0 1) 16 pass50_0_16))))))
private theorem ready50_1 : Cover 50 1 := single (by decide +kernel)
private theorem ready50_2 : Cover 50 2 := single (by decide +kernel)
private theorem pass50_3_0 : sweep 50 3 1 0 = true := by decide +kernel
private theorem pass50_3_1 : sweep 50 3 1 1 = true := by decide +kernel
private theorem pass50_3_2 : sweep 50 3 1 2 = true := by decide +kernel
private theorem pass50_3_3 : sweep 50 3 1 3 = true := by decide +kernel
private theorem pass50_3_4 : sweep 50 3 1 4 = true := by decide +kernel
private theorem pass50_3_5 : sweep 50 3 1 5 = true := by decide +kernel
private theorem pass50_3_6 : sweep 50 3 1 6 = true := by decide +kernel
private theorem pass50_3_7 : sweep 50 3 1 7 = true := by decide +kernel
private theorem pass50_3_8 : sweep 50 3 1 8 = true := by decide +kernel
private theorem pass50_3_9 : sweep 50 3 1 9 = true := by decide +kernel
private theorem pass50_3_10 : sweep 50 3 1 10 = true := by decide +kernel
private theorem pass50_3_11 : sweep 50 3 1 11 = true := by decide +kernel
private theorem pass50_3_12 : sweep 50 3 1 12 = true := by decide +kernel
private theorem pass50_3_13 : sweep 50 3 1 13 = true := by decide +kernel
private theorem pass50_3_14 : sweep 50 3 1 14 = true := by decide +kernel
private theorem pass50_3_15 : sweep 50 3 1 15 = true := by decide +kernel
private theorem pass50_3_16 : sweep 50 3 1 16 = true := by decide +kernel
private theorem ready50_3 : Cover 50 3 :=
  Or.inr (add_spans (sweep 50 3 1) 0 8 9
 (add_spans (sweep 50 3 1) 0 4 4
 (add_spans (sweep 50 3 1) 0 2 2
 (add_spans (sweep 50 3 1) 0 1 1
 (start_point (sweep 50 3 1) 0 pass50_3_0)
 (start_point (sweep 50 3 1) 1 pass50_3_1))
 (add_spans (sweep 50 3 1) 2 1 1
 (start_point (sweep 50 3 1) 2 pass50_3_2)
 (start_point (sweep 50 3 1) 3 pass50_3_3)))
 (add_spans (sweep 50 3 1) 4 2 2
 (add_spans (sweep 50 3 1) 4 1 1
 (start_point (sweep 50 3 1) 4 pass50_3_4)
 (start_point (sweep 50 3 1) 5 pass50_3_5))
 (add_spans (sweep 50 3 1) 6 1 1
 (start_point (sweep 50 3 1) 6 pass50_3_6)
 (start_point (sweep 50 3 1) 7 pass50_3_7))))
 (add_spans (sweep 50 3 1) 8 4 5
 (add_spans (sweep 50 3 1) 8 2 2
 (add_spans (sweep 50 3 1) 8 1 1
 (start_point (sweep 50 3 1) 8 pass50_3_8)
 (start_point (sweep 50 3 1) 9 pass50_3_9))
 (add_spans (sweep 50 3 1) 10 1 1
 (start_point (sweep 50 3 1) 10 pass50_3_10)
 (start_point (sweep 50 3 1) 11 pass50_3_11)))
 (add_spans (sweep 50 3 1) 12 2 3
 (add_spans (sweep 50 3 1) 12 1 1
 (start_point (sweep 50 3 1) 12 pass50_3_12)
 (start_point (sweep 50 3 1) 13 pass50_3_13))
 (add_spans (sweep 50 3 1) 14 1 2
 (start_point (sweep 50 3 1) 14 pass50_3_14)
 (add_spans (sweep 50 3 1) 15 1 1
 (start_point (sweep 50 3 1) 15 pass50_3_15)
 (start_point (sweep 50 3 1) 16 pass50_3_16))))))
private theorem ready50_4 : Cover 50 4 := single (by decide +kernel)
private theorem ready50_5 : Cover 50 5 := single (by decide +kernel)
private theorem ready50_6 : Cover 50 6 := single (by decide +kernel)
private theorem ready50_7 : Cover 50 7 := single (by decide +kernel)
private theorem ready50_8 : Cover 50 8 := single (by decide +kernel)
private theorem ready50_9 : Cover 50 9 := single (by decide +kernel)
private theorem ready50_10 : Cover 50 10 := single (by decide +kernel)
private theorem ready50_11 : Cover 50 11 := single (by decide +kernel)
private theorem ready50_12 : Cover 50 12 := single (by decide +kernel)
private theorem ready50_13 : Cover 50 13 := single (by decide +kernel)
private theorem ready50_14 : Cover 50 14 := single (by decide +kernel)
private theorem ready50_15 : Cover 50 15 := single (by decide +kernel)
private theorem ready50_16 : Cover 50 16 := single (by decide +kernel)
private theorem ready50_17 : Cover 50 17 := single (by decide +kernel)
private theorem ready50_18 : Cover 50 18 := single (by decide +kernel)
private theorem ready50_19 : Cover 50 19 := single (by decide +kernel)
private theorem ready50_20 : Cover 50 20 := single (by decide +kernel)
private theorem ready50_21 : Cover 50 21 := single (by decide +kernel)
private theorem ready50_22 : Cover 50 22 := single (by decide +kernel)
private theorem ready50_23 : Cover 50 23 := single (by decide +kernel)
private theorem ready50_24 : Cover 50 24 := single (by decide +kernel)
private theorem ready50_25 : Cover 50 25 := single (by decide +kernel)
private theorem ready50_26 : Cover 50 26 := single (by decide +kernel)
private theorem ready50_27 : Cover 50 27 := single (by decide +kernel)
private theorem ready50_28 : Cover 50 28 := single (by decide +kernel)
private theorem ready50_29 : Cover 50 29 := single (by decide +kernel)
private theorem ready50_30 : Cover 50 30 := single (by decide +kernel)
private theorem ready50_31 : Cover 50 31 := single (by decide +kernel)
theorem keySet50 : AllKeys 50 := by
  intro v hv
  interval_cases v
  · exact ready50_0
  · exact ready50_1
  · exact ready50_2
  · exact ready50_3
  · exact ready50_4
  · exact ready50_5
  · exact ready50_6
  · exact ready50_7
  · exact ready50_8
  · exact ready50_9
  · exact ready50_10
  · exact ready50_11
  · exact ready50_12
  · exact ready50_13
  · exact ready50_14
  · exact ready50_15
  · exact ready50_16
  · exact ready50_17
  · exact ready50_18
  · exact ready50_19
  · exact ready50_20
  · exact ready50_21
  · exact ready50_22
  · exact ready50_23
  · exact ready50_24
  · exact ready50_25
  · exact ready50_26
  · exact ready50_27
  · exact ready50_28
  · exact ready50_29
  · exact ready50_30
  · exact ready50_31
#print axioms keySet50

end SparsePowers.FrontJoin.Triangle.Direct
