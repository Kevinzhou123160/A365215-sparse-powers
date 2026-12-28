import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready51_0 : Cover 51 0 := single (by decide +kernel)
private theorem ready51_1 : Cover 51 1 := single (by decide +kernel)
private theorem ready51_2 : Cover 51 2 := single (by decide +kernel)
private theorem ready51_3 : Cover 51 3 := single (by decide +kernel)
private theorem ready51_4 : Cover 51 4 := single (by decide +kernel)
private theorem ready51_5 : Cover 51 5 := single (by decide +kernel)
private theorem ready51_6 : Cover 51 6 := single (by decide +kernel)
private theorem ready51_7 : Cover 51 7 := single (by decide +kernel)
private theorem ready51_8 : Cover 51 8 := single (by decide +kernel)
private theorem ready51_9 : Cover 51 9 := single (by decide +kernel)
private theorem ready51_10 : Cover 51 10 := single (by decide +kernel)
private theorem ready51_11 : Cover 51 11 := single (by decide +kernel)
private theorem ready51_12 : Cover 51 12 := single (by decide +kernel)
private theorem ready51_13 : Cover 51 13 := single (by decide +kernel)
private theorem ready51_14 : Cover 51 14 := single (by decide +kernel)
private theorem ready51_15 : Cover 51 15 := single (by decide +kernel)
private theorem pass51_16_0 : sweep 51 16 1 0 = true := by decide +kernel
private theorem pass51_16_1 : sweep 51 16 1 1 = true := by decide +kernel
private theorem pass51_16_2 : sweep 51 16 1 2 = true := by decide +kernel
private theorem pass51_16_3 : sweep 51 16 1 3 = true := by decide +kernel
private theorem pass51_16_4 : sweep 51 16 1 4 = true := by decide +kernel
private theorem pass51_16_5 : sweep 51 16 1 5 = true := by decide +kernel
private theorem pass51_16_6 : sweep 51 16 1 6 = true := by decide +kernel
private theorem pass51_16_7 : sweep 51 16 1 7 = true := by decide +kernel
private theorem pass51_16_8 : sweep 51 16 1 8 = true := by decide +kernel
private theorem pass51_16_9 : sweep 51 16 1 9 = true := by decide +kernel
private theorem pass51_16_10 : sweep 51 16 1 10 = true := by decide +kernel
private theorem pass51_16_11 : sweep 51 16 1 11 = true := by decide +kernel
private theorem pass51_16_12 : sweep 51 16 1 12 = true := by decide +kernel
private theorem pass51_16_13 : sweep 51 16 1 13 = true := by decide +kernel
private theorem pass51_16_14 : sweep 51 16 1 14 = true := by decide +kernel
private theorem pass51_16_15 : sweep 51 16 1 15 = true := by decide +kernel
private theorem pass51_16_16 : sweep 51 16 1 16 = true := by decide +kernel
private theorem ready51_16 : Cover 51 16 :=
  Or.inr (add_spans (sweep 51 16 1) 0 8 9
 (add_spans (sweep 51 16 1) 0 4 4
 (add_spans (sweep 51 16 1) 0 2 2
 (add_spans (sweep 51 16 1) 0 1 1
 (start_point (sweep 51 16 1) 0 pass51_16_0)
 (start_point (sweep 51 16 1) 1 pass51_16_1))
 (add_spans (sweep 51 16 1) 2 1 1
 (start_point (sweep 51 16 1) 2 pass51_16_2)
 (start_point (sweep 51 16 1) 3 pass51_16_3)))
 (add_spans (sweep 51 16 1) 4 2 2
 (add_spans (sweep 51 16 1) 4 1 1
 (start_point (sweep 51 16 1) 4 pass51_16_4)
 (start_point (sweep 51 16 1) 5 pass51_16_5))
 (add_spans (sweep 51 16 1) 6 1 1
 (start_point (sweep 51 16 1) 6 pass51_16_6)
 (start_point (sweep 51 16 1) 7 pass51_16_7))))
 (add_spans (sweep 51 16 1) 8 4 5
 (add_spans (sweep 51 16 1) 8 2 2
 (add_spans (sweep 51 16 1) 8 1 1
 (start_point (sweep 51 16 1) 8 pass51_16_8)
 (start_point (sweep 51 16 1) 9 pass51_16_9))
 (add_spans (sweep 51 16 1) 10 1 1
 (start_point (sweep 51 16 1) 10 pass51_16_10)
 (start_point (sweep 51 16 1) 11 pass51_16_11)))
 (add_spans (sweep 51 16 1) 12 2 3
 (add_spans (sweep 51 16 1) 12 1 1
 (start_point (sweep 51 16 1) 12 pass51_16_12)
 (start_point (sweep 51 16 1) 13 pass51_16_13))
 (add_spans (sweep 51 16 1) 14 1 2
 (start_point (sweep 51 16 1) 14 pass51_16_14)
 (add_spans (sweep 51 16 1) 15 1 1
 (start_point (sweep 51 16 1) 15 pass51_16_15)
 (start_point (sweep 51 16 1) 16 pass51_16_16))))))
private theorem pass51_17_0 : sweep 51 17 1 0 = true := by decide +kernel
private theorem pass51_17_1 : sweep 51 17 1 1 = true := by decide +kernel
private theorem pass51_17_2 : sweep 51 17 1 2 = true := by decide +kernel
private theorem pass51_17_3 : sweep 51 17 1 3 = true := by decide +kernel
private theorem pass51_17_4 : sweep 51 17 1 4 = true := by decide +kernel
private theorem pass51_17_5 : sweep 51 17 1 5 = true := by decide +kernel
private theorem pass51_17_6 : sweep 51 17 1 6 = true := by decide +kernel
private theorem pass51_17_7 : sweep 51 17 1 7 = true := by decide +kernel
private theorem pass51_17_8 : sweep 51 17 1 8 = true := by decide +kernel
private theorem pass51_17_9 : sweep 51 17 1 9 = true := by decide +kernel
private theorem pass51_17_10 : sweep 51 17 1 10 = true := by decide +kernel
private theorem pass51_17_11 : sweep 51 17 1 11 = true := by decide +kernel
private theorem pass51_17_12 : sweep 51 17 1 12 = true := by decide +kernel
private theorem pass51_17_13 : sweep 51 17 1 13 = true := by decide +kernel
private theorem pass51_17_14 : sweep 51 17 1 14 = true := by decide +kernel
private theorem pass51_17_15 : sweep 51 17 1 15 = true := by decide +kernel
private theorem pass51_17_16 : sweep 51 17 1 16 = true := by decide +kernel
private theorem ready51_17 : Cover 51 17 :=
  Or.inr (add_spans (sweep 51 17 1) 0 8 9
 (add_spans (sweep 51 17 1) 0 4 4
 (add_spans (sweep 51 17 1) 0 2 2
 (add_spans (sweep 51 17 1) 0 1 1
 (start_point (sweep 51 17 1) 0 pass51_17_0)
 (start_point (sweep 51 17 1) 1 pass51_17_1))
 (add_spans (sweep 51 17 1) 2 1 1
 (start_point (sweep 51 17 1) 2 pass51_17_2)
 (start_point (sweep 51 17 1) 3 pass51_17_3)))
 (add_spans (sweep 51 17 1) 4 2 2
 (add_spans (sweep 51 17 1) 4 1 1
 (start_point (sweep 51 17 1) 4 pass51_17_4)
 (start_point (sweep 51 17 1) 5 pass51_17_5))
 (add_spans (sweep 51 17 1) 6 1 1
 (start_point (sweep 51 17 1) 6 pass51_17_6)
 (start_point (sweep 51 17 1) 7 pass51_17_7))))
 (add_spans (sweep 51 17 1) 8 4 5
 (add_spans (sweep 51 17 1) 8 2 2
 (add_spans (sweep 51 17 1) 8 1 1
 (start_point (sweep 51 17 1) 8 pass51_17_8)
 (start_point (sweep 51 17 1) 9 pass51_17_9))
 (add_spans (sweep 51 17 1) 10 1 1
 (start_point (sweep 51 17 1) 10 pass51_17_10)
 (start_point (sweep 51 17 1) 11 pass51_17_11)))
 (add_spans (sweep 51 17 1) 12 2 3
 (add_spans (sweep 51 17 1) 12 1 1
 (start_point (sweep 51 17 1) 12 pass51_17_12)
 (start_point (sweep 51 17 1) 13 pass51_17_13))
 (add_spans (sweep 51 17 1) 14 1 2
 (start_point (sweep 51 17 1) 14 pass51_17_14)
 (add_spans (sweep 51 17 1) 15 1 1
 (start_point (sweep 51 17 1) 15 pass51_17_15)
 (start_point (sweep 51 17 1) 16 pass51_17_16))))))
private theorem ready51_18 : Cover 51 18 := single (by decide +kernel)
private theorem ready51_19 : Cover 51 19 := single (by decide +kernel)
private theorem pass51_20_0 : sweep 51 20 1 0 = true := by decide +kernel
private theorem pass51_20_1 : sweep 51 20 1 1 = true := by decide +kernel
private theorem pass51_20_2 : sweep 51 20 1 2 = true := by decide +kernel
private theorem pass51_20_3 : sweep 51 20 1 3 = true := by decide +kernel
private theorem pass51_20_4 : sweep 51 20 1 4 = true := by decide +kernel
private theorem pass51_20_5 : sweep 51 20 1 5 = true := by decide +kernel
private theorem pass51_20_6 : sweep 51 20 1 6 = true := by decide +kernel
private theorem pass51_20_7 : sweep 51 20 1 7 = true := by decide +kernel
private theorem pass51_20_8 : sweep 51 20 1 8 = true := by decide +kernel
private theorem pass51_20_9 : sweep 51 20 1 9 = true := by decide +kernel
private theorem pass51_20_10 : sweep 51 20 1 10 = true := by decide +kernel
private theorem pass51_20_11 : sweep 51 20 1 11 = true := by decide +kernel
private theorem pass51_20_12 : sweep 51 20 1 12 = true := by decide +kernel
private theorem pass51_20_13 : sweep 51 20 1 13 = true := by decide +kernel
private theorem pass51_20_14 : sweep 51 20 1 14 = true := by decide +kernel
private theorem pass51_20_15 : sweep 51 20 1 15 = true := by decide +kernel
private theorem pass51_20_16 : sweep 51 20 1 16 = true := by decide +kernel
private theorem ready51_20 : Cover 51 20 :=
  Or.inr (add_spans (sweep 51 20 1) 0 8 9
 (add_spans (sweep 51 20 1) 0 4 4
 (add_spans (sweep 51 20 1) 0 2 2
 (add_spans (sweep 51 20 1) 0 1 1
 (start_point (sweep 51 20 1) 0 pass51_20_0)
 (start_point (sweep 51 20 1) 1 pass51_20_1))
 (add_spans (sweep 51 20 1) 2 1 1
 (start_point (sweep 51 20 1) 2 pass51_20_2)
 (start_point (sweep 51 20 1) 3 pass51_20_3)))
 (add_spans (sweep 51 20 1) 4 2 2
 (add_spans (sweep 51 20 1) 4 1 1
 (start_point (sweep 51 20 1) 4 pass51_20_4)
 (start_point (sweep 51 20 1) 5 pass51_20_5))
 (add_spans (sweep 51 20 1) 6 1 1
 (start_point (sweep 51 20 1) 6 pass51_20_6)
 (start_point (sweep 51 20 1) 7 pass51_20_7))))
 (add_spans (sweep 51 20 1) 8 4 5
 (add_spans (sweep 51 20 1) 8 2 2
 (add_spans (sweep 51 20 1) 8 1 1
 (start_point (sweep 51 20 1) 8 pass51_20_8)
 (start_point (sweep 51 20 1) 9 pass51_20_9))
 (add_spans (sweep 51 20 1) 10 1 1
 (start_point (sweep 51 20 1) 10 pass51_20_10)
 (start_point (sweep 51 20 1) 11 pass51_20_11)))
 (add_spans (sweep 51 20 1) 12 2 3
 (add_spans (sweep 51 20 1) 12 1 1
 (start_point (sweep 51 20 1) 12 pass51_20_12)
 (start_point (sweep 51 20 1) 13 pass51_20_13))
 (add_spans (sweep 51 20 1) 14 1 2
 (start_point (sweep 51 20 1) 14 pass51_20_14)
 (add_spans (sweep 51 20 1) 15 1 1
 (start_point (sweep 51 20 1) 15 pass51_20_15)
 (start_point (sweep 51 20 1) 16 pass51_20_16))))))
private theorem pass51_21_0 : sweep 51 21 1 0 = true := by decide +kernel
private theorem pass51_21_1 : sweep 51 21 1 1 = true := by decide +kernel
private theorem pass51_21_2 : sweep 51 21 1 2 = true := by decide +kernel
private theorem pass51_21_3 : sweep 51 21 1 3 = true := by decide +kernel
private theorem pass51_21_4 : sweep 51 21 1 4 = true := by decide +kernel
private theorem pass51_21_5 : sweep 51 21 1 5 = true := by decide +kernel
private theorem pass51_21_6 : sweep 51 21 1 6 = true := by decide +kernel
private theorem pass51_21_7 : sweep 51 21 1 7 = true := by decide +kernel
private theorem pass51_21_8 : sweep 51 21 1 8 = true := by decide +kernel
private theorem pass51_21_9 : sweep 51 21 1 9 = true := by decide +kernel
private theorem pass51_21_10 : sweep 51 21 1 10 = true := by decide +kernel
private theorem pass51_21_11 : sweep 51 21 1 11 = true := by decide +kernel
private theorem pass51_21_12 : sweep 51 21 1 12 = true := by decide +kernel
private theorem pass51_21_13 : sweep 51 21 1 13 = true := by decide +kernel
private theorem pass51_21_14 : sweep 51 21 1 14 = true := by decide +kernel
private theorem pass51_21_15 : sweep 51 21 1 15 = true := by decide +kernel
private theorem pass51_21_16 : sweep 51 21 1 16 = true := by decide +kernel
private theorem ready51_21 : Cover 51 21 :=
  Or.inr (add_spans (sweep 51 21 1) 0 8 9
 (add_spans (sweep 51 21 1) 0 4 4
 (add_spans (sweep 51 21 1) 0 2 2
 (add_spans (sweep 51 21 1) 0 1 1
 (start_point (sweep 51 21 1) 0 pass51_21_0)
 (start_point (sweep 51 21 1) 1 pass51_21_1))
 (add_spans (sweep 51 21 1) 2 1 1
 (start_point (sweep 51 21 1) 2 pass51_21_2)
 (start_point (sweep 51 21 1) 3 pass51_21_3)))
 (add_spans (sweep 51 21 1) 4 2 2
 (add_spans (sweep 51 21 1) 4 1 1
 (start_point (sweep 51 21 1) 4 pass51_21_4)
 (start_point (sweep 51 21 1) 5 pass51_21_5))
 (add_spans (sweep 51 21 1) 6 1 1
 (start_point (sweep 51 21 1) 6 pass51_21_6)
 (start_point (sweep 51 21 1) 7 pass51_21_7))))
 (add_spans (sweep 51 21 1) 8 4 5
 (add_spans (sweep 51 21 1) 8 2 2
 (add_spans (sweep 51 21 1) 8 1 1
 (start_point (sweep 51 21 1) 8 pass51_21_8)
 (start_point (sweep 51 21 1) 9 pass51_21_9))
 (add_spans (sweep 51 21 1) 10 1 1
 (start_point (sweep 51 21 1) 10 pass51_21_10)
 (start_point (sweep 51 21 1) 11 pass51_21_11)))
 (add_spans (sweep 51 21 1) 12 2 3
 (add_spans (sweep 51 21 1) 12 1 1
 (start_point (sweep 51 21 1) 12 pass51_21_12)
 (start_point (sweep 51 21 1) 13 pass51_21_13))
 (add_spans (sweep 51 21 1) 14 1 2
 (start_point (sweep 51 21 1) 14 pass51_21_14)
 (add_spans (sweep 51 21 1) 15 1 1
 (start_point (sweep 51 21 1) 15 pass51_21_15)
 (start_point (sweep 51 21 1) 16 pass51_21_16))))))
private theorem ready51_22 : Cover 51 22 := single (by decide +kernel)
private theorem ready51_23 : Cover 51 23 := single (by decide +kernel)
private theorem ready51_24 : Cover 51 24 := single (by decide +kernel)
private theorem ready51_25 : Cover 51 25 := single (by decide +kernel)
private theorem ready51_26 : Cover 51 26 := single (by decide +kernel)
private theorem ready51_27 : Cover 51 27 := single (by decide +kernel)
private theorem ready51_28 : Cover 51 28 := single (by decide +kernel)
private theorem ready51_29 : Cover 51 29 := single (by decide +kernel)
private theorem ready51_30 : Cover 51 30 := single (by decide +kernel)
private theorem ready51_31 : Cover 51 31 := single (by decide +kernel)
theorem keySet51 : AllKeys 51 := by
  intro v hv
  interval_cases v
  · exact ready51_0
  · exact ready51_1
  · exact ready51_2
  · exact ready51_3
  · exact ready51_4
  · exact ready51_5
  · exact ready51_6
  · exact ready51_7
  · exact ready51_8
  · exact ready51_9
  · exact ready51_10
  · exact ready51_11
  · exact ready51_12
  · exact ready51_13
  · exact ready51_14
  · exact ready51_15
  · exact ready51_16
  · exact ready51_17
  · exact ready51_18
  · exact ready51_19
  · exact ready51_20
  · exact ready51_21
  · exact ready51_22
  · exact ready51_23
  · exact ready51_24
  · exact ready51_25
  · exact ready51_26
  · exact ready51_27
  · exact ready51_28
  · exact ready51_29
  · exact ready51_30
  · exact ready51_31
#print axioms keySet51

end SparsePowers.FrontJoin.Triangle.Direct
