import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem pass40_0_0 : sweep 40 0 1 0 = true := by decide +kernel
private theorem pass40_0_1 : sweep 40 0 1 1 = true := by decide +kernel
private theorem pass40_0_2 : sweep 40 0 1 2 = true := by decide +kernel
private theorem pass40_0_3 : sweep 40 0 1 3 = true := by decide +kernel
private theorem pass40_0_4 : sweep 40 0 1 4 = true := by decide +kernel
private theorem pass40_0_5 : sweep 40 0 1 5 = true := by decide +kernel
private theorem pass40_0_6 : sweep 40 0 1 6 = true := by decide +kernel
private theorem pass40_0_7 : sweep 40 0 1 7 = true := by decide +kernel
private theorem pass40_0_8 : sweep 40 0 1 8 = true := by decide +kernel
private theorem pass40_0_9 : sweep 40 0 1 9 = true := by decide +kernel
private theorem pass40_0_10 : sweep 40 0 1 10 = true := by decide +kernel
private theorem pass40_0_11 : sweep 40 0 1 11 = true := by decide +kernel
private theorem pass40_0_12 : sweep 40 0 1 12 = true := by decide +kernel
private theorem pass40_0_13 : sweep 40 0 1 13 = true := by decide +kernel
private theorem pass40_0_14 : sweep 40 0 1 14 = true := by decide +kernel
private theorem pass40_0_15 : sweep 40 0 1 15 = true := by decide +kernel
private theorem pass40_0_16 : sweep 40 0 1 16 = true := by decide +kernel
private theorem ready40_0 : Cover 40 0 :=
  Or.inr (add_spans (sweep 40 0 1) 0 8 9
 (add_spans (sweep 40 0 1) 0 4 4
 (add_spans (sweep 40 0 1) 0 2 2
 (add_spans (sweep 40 0 1) 0 1 1
 (start_point (sweep 40 0 1) 0 pass40_0_0)
 (start_point (sweep 40 0 1) 1 pass40_0_1))
 (add_spans (sweep 40 0 1) 2 1 1
 (start_point (sweep 40 0 1) 2 pass40_0_2)
 (start_point (sweep 40 0 1) 3 pass40_0_3)))
 (add_spans (sweep 40 0 1) 4 2 2
 (add_spans (sweep 40 0 1) 4 1 1
 (start_point (sweep 40 0 1) 4 pass40_0_4)
 (start_point (sweep 40 0 1) 5 pass40_0_5))
 (add_spans (sweep 40 0 1) 6 1 1
 (start_point (sweep 40 0 1) 6 pass40_0_6)
 (start_point (sweep 40 0 1) 7 pass40_0_7))))
 (add_spans (sweep 40 0 1) 8 4 5
 (add_spans (sweep 40 0 1) 8 2 2
 (add_spans (sweep 40 0 1) 8 1 1
 (start_point (sweep 40 0 1) 8 pass40_0_8)
 (start_point (sweep 40 0 1) 9 pass40_0_9))
 (add_spans (sweep 40 0 1) 10 1 1
 (start_point (sweep 40 0 1) 10 pass40_0_10)
 (start_point (sweep 40 0 1) 11 pass40_0_11)))
 (add_spans (sweep 40 0 1) 12 2 3
 (add_spans (sweep 40 0 1) 12 1 1
 (start_point (sweep 40 0 1) 12 pass40_0_12)
 (start_point (sweep 40 0 1) 13 pass40_0_13))
 (add_spans (sweep 40 0 1) 14 1 2
 (start_point (sweep 40 0 1) 14 pass40_0_14)
 (add_spans (sweep 40 0 1) 15 1 1
 (start_point (sweep 40 0 1) 15 pass40_0_15)
 (start_point (sweep 40 0 1) 16 pass40_0_16))))))
private theorem ready40_1 : Cover 40 1 := single (by decide +kernel)
private theorem pass40_2_0 : sweep 40 2 1 0 = true := by decide +kernel
private theorem pass40_2_1 : sweep 40 2 1 1 = true := by decide +kernel
private theorem pass40_2_2 : sweep 40 2 1 2 = true := by decide +kernel
private theorem pass40_2_3 : sweep 40 2 1 3 = true := by decide +kernel
private theorem pass40_2_4 : sweep 40 2 1 4 = true := by decide +kernel
private theorem pass40_2_5 : sweep 40 2 1 5 = true := by decide +kernel
private theorem pass40_2_6 : sweep 40 2 1 6 = true := by decide +kernel
private theorem pass40_2_7 : sweep 40 2 1 7 = true := by decide +kernel
private theorem pass40_2_8 : sweep 40 2 1 8 = true := by decide +kernel
private theorem pass40_2_9 : sweep 40 2 1 9 = true := by decide +kernel
private theorem pass40_2_10 : sweep 40 2 1 10 = true := by decide +kernel
private theorem pass40_2_11 : sweep 40 2 1 11 = true := by decide +kernel
private theorem pass40_2_12 : sweep 40 2 1 12 = true := by decide +kernel
private theorem pass40_2_13 : sweep 40 2 1 13 = true := by decide +kernel
private theorem pass40_2_14 : sweep 40 2 1 14 = true := by decide +kernel
private theorem pass40_2_15 : sweep 40 2 1 15 = true := by decide +kernel
private theorem pass40_2_16 : sweep 40 2 1 16 = true := by decide +kernel
private theorem ready40_2 : Cover 40 2 :=
  Or.inr (add_spans (sweep 40 2 1) 0 8 9
 (add_spans (sweep 40 2 1) 0 4 4
 (add_spans (sweep 40 2 1) 0 2 2
 (add_spans (sweep 40 2 1) 0 1 1
 (start_point (sweep 40 2 1) 0 pass40_2_0)
 (start_point (sweep 40 2 1) 1 pass40_2_1))
 (add_spans (sweep 40 2 1) 2 1 1
 (start_point (sweep 40 2 1) 2 pass40_2_2)
 (start_point (sweep 40 2 1) 3 pass40_2_3)))
 (add_spans (sweep 40 2 1) 4 2 2
 (add_spans (sweep 40 2 1) 4 1 1
 (start_point (sweep 40 2 1) 4 pass40_2_4)
 (start_point (sweep 40 2 1) 5 pass40_2_5))
 (add_spans (sweep 40 2 1) 6 1 1
 (start_point (sweep 40 2 1) 6 pass40_2_6)
 (start_point (sweep 40 2 1) 7 pass40_2_7))))
 (add_spans (sweep 40 2 1) 8 4 5
 (add_spans (sweep 40 2 1) 8 2 2
 (add_spans (sweep 40 2 1) 8 1 1
 (start_point (sweep 40 2 1) 8 pass40_2_8)
 (start_point (sweep 40 2 1) 9 pass40_2_9))
 (add_spans (sweep 40 2 1) 10 1 1
 (start_point (sweep 40 2 1) 10 pass40_2_10)
 (start_point (sweep 40 2 1) 11 pass40_2_11)))
 (add_spans (sweep 40 2 1) 12 2 3
 (add_spans (sweep 40 2 1) 12 1 1
 (start_point (sweep 40 2 1) 12 pass40_2_12)
 (start_point (sweep 40 2 1) 13 pass40_2_13))
 (add_spans (sweep 40 2 1) 14 1 2
 (start_point (sweep 40 2 1) 14 pass40_2_14)
 (add_spans (sweep 40 2 1) 15 1 1
 (start_point (sweep 40 2 1) 15 pass40_2_15)
 (start_point (sweep 40 2 1) 16 pass40_2_16))))))
private theorem pass40_3_0 : sweep 40 3 1 0 = true := by decide +kernel
private theorem pass40_3_1 : sweep 40 3 1 1 = true := by decide +kernel
private theorem pass40_3_2 : sweep 40 3 1 2 = true := by decide +kernel
private theorem pass40_3_3 : sweep 40 3 1 3 = true := by decide +kernel
private theorem pass40_3_4 : sweep 40 3 1 4 = true := by decide +kernel
private theorem pass40_3_5 : sweep 40 3 1 5 = true := by decide +kernel
private theorem pass40_3_6 : sweep 40 3 1 6 = true := by decide +kernel
private theorem pass40_3_7 : sweep 40 3 1 7 = true := by decide +kernel
private theorem pass40_3_8 : sweep 40 3 1 8 = true := by decide +kernel
private theorem pass40_3_9 : sweep 40 3 1 9 = true := by decide +kernel
private theorem pass40_3_10 : sweep 40 3 1 10 = true := by decide +kernel
private theorem pass40_3_11 : sweep 40 3 1 11 = true := by decide +kernel
private theorem pass40_3_12 : sweep 40 3 1 12 = true := by decide +kernel
private theorem pass40_3_13 : sweep 40 3 1 13 = true := by decide +kernel
private theorem pass40_3_14 : sweep 40 3 1 14 = true := by decide +kernel
private theorem pass40_3_15 : sweep 40 3 1 15 = true := by decide +kernel
private theorem pass40_3_16 : sweep 40 3 1 16 = true := by decide +kernel
private theorem ready40_3 : Cover 40 3 :=
  Or.inr (add_spans (sweep 40 3 1) 0 8 9
 (add_spans (sweep 40 3 1) 0 4 4
 (add_spans (sweep 40 3 1) 0 2 2
 (add_spans (sweep 40 3 1) 0 1 1
 (start_point (sweep 40 3 1) 0 pass40_3_0)
 (start_point (sweep 40 3 1) 1 pass40_3_1))
 (add_spans (sweep 40 3 1) 2 1 1
 (start_point (sweep 40 3 1) 2 pass40_3_2)
 (start_point (sweep 40 3 1) 3 pass40_3_3)))
 (add_spans (sweep 40 3 1) 4 2 2
 (add_spans (sweep 40 3 1) 4 1 1
 (start_point (sweep 40 3 1) 4 pass40_3_4)
 (start_point (sweep 40 3 1) 5 pass40_3_5))
 (add_spans (sweep 40 3 1) 6 1 1
 (start_point (sweep 40 3 1) 6 pass40_3_6)
 (start_point (sweep 40 3 1) 7 pass40_3_7))))
 (add_spans (sweep 40 3 1) 8 4 5
 (add_spans (sweep 40 3 1) 8 2 2
 (add_spans (sweep 40 3 1) 8 1 1
 (start_point (sweep 40 3 1) 8 pass40_3_8)
 (start_point (sweep 40 3 1) 9 pass40_3_9))
 (add_spans (sweep 40 3 1) 10 1 1
 (start_point (sweep 40 3 1) 10 pass40_3_10)
 (start_point (sweep 40 3 1) 11 pass40_3_11)))
 (add_spans (sweep 40 3 1) 12 2 3
 (add_spans (sweep 40 3 1) 12 1 1
 (start_point (sweep 40 3 1) 12 pass40_3_12)
 (start_point (sweep 40 3 1) 13 pass40_3_13))
 (add_spans (sweep 40 3 1) 14 1 2
 (start_point (sweep 40 3 1) 14 pass40_3_14)
 (add_spans (sweep 40 3 1) 15 1 1
 (start_point (sweep 40 3 1) 15 pass40_3_15)
 (start_point (sweep 40 3 1) 16 pass40_3_16))))))
private theorem pass40_4_0 : sweep 40 4 1 0 = true := by decide +kernel
private theorem pass40_4_1 : sweep 40 4 1 1 = true := by decide +kernel
private theorem pass40_4_2 : sweep 40 4 1 2 = true := by decide +kernel
private theorem pass40_4_3 : sweep 40 4 1 3 = true := by decide +kernel
private theorem pass40_4_4 : sweep 40 4 1 4 = true := by decide +kernel
private theorem pass40_4_5 : sweep 40 4 1 5 = true := by decide +kernel
private theorem pass40_4_6 : sweep 40 4 1 6 = true := by decide +kernel
private theorem pass40_4_7 : sweep 40 4 1 7 = true := by decide +kernel
private theorem pass40_4_8 : sweep 40 4 1 8 = true := by decide +kernel
private theorem pass40_4_9 : sweep 40 4 1 9 = true := by decide +kernel
private theorem pass40_4_10 : sweep 40 4 1 10 = true := by decide +kernel
private theorem pass40_4_11 : sweep 40 4 1 11 = true := by decide +kernel
private theorem pass40_4_12 : sweep 40 4 1 12 = true := by decide +kernel
private theorem pass40_4_13 : sweep 40 4 1 13 = true := by decide +kernel
private theorem pass40_4_14 : sweep 40 4 1 14 = true := by decide +kernel
private theorem pass40_4_15 : sweep 40 4 1 15 = true := by decide +kernel
private theorem pass40_4_16 : sweep 40 4 1 16 = true := by decide +kernel
private theorem ready40_4 : Cover 40 4 :=
  Or.inr (add_spans (sweep 40 4 1) 0 8 9
 (add_spans (sweep 40 4 1) 0 4 4
 (add_spans (sweep 40 4 1) 0 2 2
 (add_spans (sweep 40 4 1) 0 1 1
 (start_point (sweep 40 4 1) 0 pass40_4_0)
 (start_point (sweep 40 4 1) 1 pass40_4_1))
 (add_spans (sweep 40 4 1) 2 1 1
 (start_point (sweep 40 4 1) 2 pass40_4_2)
 (start_point (sweep 40 4 1) 3 pass40_4_3)))
 (add_spans (sweep 40 4 1) 4 2 2
 (add_spans (sweep 40 4 1) 4 1 1
 (start_point (sweep 40 4 1) 4 pass40_4_4)
 (start_point (sweep 40 4 1) 5 pass40_4_5))
 (add_spans (sweep 40 4 1) 6 1 1
 (start_point (sweep 40 4 1) 6 pass40_4_6)
 (start_point (sweep 40 4 1) 7 pass40_4_7))))
 (add_spans (sweep 40 4 1) 8 4 5
 (add_spans (sweep 40 4 1) 8 2 2
 (add_spans (sweep 40 4 1) 8 1 1
 (start_point (sweep 40 4 1) 8 pass40_4_8)
 (start_point (sweep 40 4 1) 9 pass40_4_9))
 (add_spans (sweep 40 4 1) 10 1 1
 (start_point (sweep 40 4 1) 10 pass40_4_10)
 (start_point (sweep 40 4 1) 11 pass40_4_11)))
 (add_spans (sweep 40 4 1) 12 2 3
 (add_spans (sweep 40 4 1) 12 1 1
 (start_point (sweep 40 4 1) 12 pass40_4_12)
 (start_point (sweep 40 4 1) 13 pass40_4_13))
 (add_spans (sweep 40 4 1) 14 1 2
 (start_point (sweep 40 4 1) 14 pass40_4_14)
 (add_spans (sweep 40 4 1) 15 1 1
 (start_point (sweep 40 4 1) 15 pass40_4_15)
 (start_point (sweep 40 4 1) 16 pass40_4_16))))))
private theorem ready40_5 : Cover 40 5 := single (by decide +kernel)
private theorem pass40_6_0 : sweep 40 6 1 0 = true := by decide +kernel
private theorem pass40_6_1 : sweep 40 6 1 1 = true := by decide +kernel
private theorem pass40_6_2 : sweep 40 6 1 2 = true := by decide +kernel
private theorem pass40_6_3 : sweep 40 6 1 3 = true := by decide +kernel
private theorem pass40_6_4 : sweep 40 6 1 4 = true := by decide +kernel
private theorem pass40_6_5 : sweep 40 6 1 5 = true := by decide +kernel
private theorem pass40_6_6 : sweep 40 6 1 6 = true := by decide +kernel
private theorem pass40_6_7 : sweep 40 6 1 7 = true := by decide +kernel
private theorem pass40_6_8 : sweep 40 6 1 8 = true := by decide +kernel
private theorem pass40_6_9 : sweep 40 6 1 9 = true := by decide +kernel
private theorem pass40_6_10 : sweep 40 6 1 10 = true := by decide +kernel
private theorem pass40_6_11 : sweep 40 6 1 11 = true := by decide +kernel
private theorem pass40_6_12 : sweep 40 6 1 12 = true := by decide +kernel
private theorem pass40_6_13 : sweep 40 6 1 13 = true := by decide +kernel
private theorem pass40_6_14 : sweep 40 6 1 14 = true := by decide +kernel
private theorem pass40_6_15 : sweep 40 6 1 15 = true := by decide +kernel
private theorem pass40_6_16 : sweep 40 6 1 16 = true := by decide +kernel
private theorem ready40_6 : Cover 40 6 :=
  Or.inr (add_spans (sweep 40 6 1) 0 8 9
 (add_spans (sweep 40 6 1) 0 4 4
 (add_spans (sweep 40 6 1) 0 2 2
 (add_spans (sweep 40 6 1) 0 1 1
 (start_point (sweep 40 6 1) 0 pass40_6_0)
 (start_point (sweep 40 6 1) 1 pass40_6_1))
 (add_spans (sweep 40 6 1) 2 1 1
 (start_point (sweep 40 6 1) 2 pass40_6_2)
 (start_point (sweep 40 6 1) 3 pass40_6_3)))
 (add_spans (sweep 40 6 1) 4 2 2
 (add_spans (sweep 40 6 1) 4 1 1
 (start_point (sweep 40 6 1) 4 pass40_6_4)
 (start_point (sweep 40 6 1) 5 pass40_6_5))
 (add_spans (sweep 40 6 1) 6 1 1
 (start_point (sweep 40 6 1) 6 pass40_6_6)
 (start_point (sweep 40 6 1) 7 pass40_6_7))))
 (add_spans (sweep 40 6 1) 8 4 5
 (add_spans (sweep 40 6 1) 8 2 2
 (add_spans (sweep 40 6 1) 8 1 1
 (start_point (sweep 40 6 1) 8 pass40_6_8)
 (start_point (sweep 40 6 1) 9 pass40_6_9))
 (add_spans (sweep 40 6 1) 10 1 1
 (start_point (sweep 40 6 1) 10 pass40_6_10)
 (start_point (sweep 40 6 1) 11 pass40_6_11)))
 (add_spans (sweep 40 6 1) 12 2 3
 (add_spans (sweep 40 6 1) 12 1 1
 (start_point (sweep 40 6 1) 12 pass40_6_12)
 (start_point (sweep 40 6 1) 13 pass40_6_13))
 (add_spans (sweep 40 6 1) 14 1 2
 (start_point (sweep 40 6 1) 14 pass40_6_14)
 (add_spans (sweep 40 6 1) 15 1 1
 (start_point (sweep 40 6 1) 15 pass40_6_15)
 (start_point (sweep 40 6 1) 16 pass40_6_16))))))
private theorem pass40_7_0 : sweep 40 7 1 0 = true := by decide +kernel
private theorem pass40_7_1 : sweep 40 7 1 1 = true := by decide +kernel
private theorem pass40_7_2 : sweep 40 7 1 2 = true := by decide +kernel
private theorem pass40_7_3 : sweep 40 7 1 3 = true := by decide +kernel
private theorem pass40_7_4 : sweep 40 7 1 4 = true := by decide +kernel
private theorem pass40_7_5 : sweep 40 7 1 5 = true := by decide +kernel
private theorem pass40_7_6 : sweep 40 7 1 6 = true := by decide +kernel
private theorem pass40_7_7 : sweep 40 7 1 7 = true := by decide +kernel
private theorem pass40_7_8 : sweep 40 7 1 8 = true := by decide +kernel
private theorem pass40_7_9 : sweep 40 7 1 9 = true := by decide +kernel
private theorem pass40_7_10 : sweep 40 7 1 10 = true := by decide +kernel
private theorem pass40_7_11 : sweep 40 7 1 11 = true := by decide +kernel
private theorem pass40_7_12 : sweep 40 7 1 12 = true := by decide +kernel
private theorem pass40_7_13 : sweep 40 7 1 13 = true := by decide +kernel
private theorem pass40_7_14 : sweep 40 7 1 14 = true := by decide +kernel
private theorem pass40_7_15 : sweep 40 7 1 15 = true := by decide +kernel
private theorem pass40_7_16 : sweep 40 7 1 16 = true := by decide +kernel
private theorem ready40_7 : Cover 40 7 :=
  Or.inr (add_spans (sweep 40 7 1) 0 8 9
 (add_spans (sweep 40 7 1) 0 4 4
 (add_spans (sweep 40 7 1) 0 2 2
 (add_spans (sweep 40 7 1) 0 1 1
 (start_point (sweep 40 7 1) 0 pass40_7_0)
 (start_point (sweep 40 7 1) 1 pass40_7_1))
 (add_spans (sweep 40 7 1) 2 1 1
 (start_point (sweep 40 7 1) 2 pass40_7_2)
 (start_point (sweep 40 7 1) 3 pass40_7_3)))
 (add_spans (sweep 40 7 1) 4 2 2
 (add_spans (sweep 40 7 1) 4 1 1
 (start_point (sweep 40 7 1) 4 pass40_7_4)
 (start_point (sweep 40 7 1) 5 pass40_7_5))
 (add_spans (sweep 40 7 1) 6 1 1
 (start_point (sweep 40 7 1) 6 pass40_7_6)
 (start_point (sweep 40 7 1) 7 pass40_7_7))))
 (add_spans (sweep 40 7 1) 8 4 5
 (add_spans (sweep 40 7 1) 8 2 2
 (add_spans (sweep 40 7 1) 8 1 1
 (start_point (sweep 40 7 1) 8 pass40_7_8)
 (start_point (sweep 40 7 1) 9 pass40_7_9))
 (add_spans (sweep 40 7 1) 10 1 1
 (start_point (sweep 40 7 1) 10 pass40_7_10)
 (start_point (sweep 40 7 1) 11 pass40_7_11)))
 (add_spans (sweep 40 7 1) 12 2 3
 (add_spans (sweep 40 7 1) 12 1 1
 (start_point (sweep 40 7 1) 12 pass40_7_12)
 (start_point (sweep 40 7 1) 13 pass40_7_13))
 (add_spans (sweep 40 7 1) 14 1 2
 (start_point (sweep 40 7 1) 14 pass40_7_14)
 (add_spans (sweep 40 7 1) 15 1 1
 (start_point (sweep 40 7 1) 15 pass40_7_15)
 (start_point (sweep 40 7 1) 16 pass40_7_16))))))
private theorem pass40_8_0 : sweep 40 8 1 0 = true := by decide +kernel
private theorem pass40_8_1 : sweep 40 8 1 1 = true := by decide +kernel
private theorem pass40_8_2 : sweep 40 8 1 2 = true := by decide +kernel
private theorem pass40_8_3 : sweep 40 8 1 3 = true := by decide +kernel
private theorem pass40_8_4 : sweep 40 8 1 4 = true := by decide +kernel
private theorem pass40_8_5 : sweep 40 8 1 5 = true := by decide +kernel
private theorem pass40_8_6 : sweep 40 8 1 6 = true := by decide +kernel
private theorem pass40_8_7 : sweep 40 8 1 7 = true := by decide +kernel
private theorem pass40_8_8 : sweep 40 8 1 8 = true := by decide +kernel
private theorem pass40_8_9 : sweep 40 8 1 9 = true := by decide +kernel
private theorem pass40_8_10 : sweep 40 8 1 10 = true := by decide +kernel
private theorem pass40_8_11 : sweep 40 8 1 11 = true := by decide +kernel
private theorem pass40_8_12 : sweep 40 8 1 12 = true := by decide +kernel
private theorem pass40_8_13 : sweep 40 8 1 13 = true := by decide +kernel
private theorem pass40_8_14 : sweep 40 8 1 14 = true := by decide +kernel
private theorem pass40_8_15 : sweep 40 8 1 15 = true := by decide +kernel
private theorem pass40_8_16 : sweep 40 8 1 16 = true := by decide +kernel
private theorem ready40_8 : Cover 40 8 :=
  Or.inr (add_spans (sweep 40 8 1) 0 8 9
 (add_spans (sweep 40 8 1) 0 4 4
 (add_spans (sweep 40 8 1) 0 2 2
 (add_spans (sweep 40 8 1) 0 1 1
 (start_point (sweep 40 8 1) 0 pass40_8_0)
 (start_point (sweep 40 8 1) 1 pass40_8_1))
 (add_spans (sweep 40 8 1) 2 1 1
 (start_point (sweep 40 8 1) 2 pass40_8_2)
 (start_point (sweep 40 8 1) 3 pass40_8_3)))
 (add_spans (sweep 40 8 1) 4 2 2
 (add_spans (sweep 40 8 1) 4 1 1
 (start_point (sweep 40 8 1) 4 pass40_8_4)
 (start_point (sweep 40 8 1) 5 pass40_8_5))
 (add_spans (sweep 40 8 1) 6 1 1
 (start_point (sweep 40 8 1) 6 pass40_8_6)
 (start_point (sweep 40 8 1) 7 pass40_8_7))))
 (add_spans (sweep 40 8 1) 8 4 5
 (add_spans (sweep 40 8 1) 8 2 2
 (add_spans (sweep 40 8 1) 8 1 1
 (start_point (sweep 40 8 1) 8 pass40_8_8)
 (start_point (sweep 40 8 1) 9 pass40_8_9))
 (add_spans (sweep 40 8 1) 10 1 1
 (start_point (sweep 40 8 1) 10 pass40_8_10)
 (start_point (sweep 40 8 1) 11 pass40_8_11)))
 (add_spans (sweep 40 8 1) 12 2 3
 (add_spans (sweep 40 8 1) 12 1 1
 (start_point (sweep 40 8 1) 12 pass40_8_12)
 (start_point (sweep 40 8 1) 13 pass40_8_13))
 (add_spans (sweep 40 8 1) 14 1 2
 (start_point (sweep 40 8 1) 14 pass40_8_14)
 (add_spans (sweep 40 8 1) 15 1 1
 (start_point (sweep 40 8 1) 15 pass40_8_15)
 (start_point (sweep 40 8 1) 16 pass40_8_16))))))
private theorem ready40_9 : Cover 40 9 := single (by decide +kernel)
private theorem ready40_10 : Cover 40 10 := single (by decide +kernel)
private theorem pass40_11_0 : sweep 40 11 1 0 = true := by decide +kernel
private theorem pass40_11_1 : sweep 40 11 1 1 = true := by decide +kernel
private theorem pass40_11_2 : sweep 40 11 1 2 = true := by decide +kernel
private theorem pass40_11_3 : sweep 40 11 1 3 = true := by decide +kernel
private theorem pass40_11_4 : sweep 40 11 1 4 = true := by decide +kernel
private theorem pass40_11_5 : sweep 40 11 1 5 = true := by decide +kernel
private theorem pass40_11_6 : sweep 40 11 1 6 = true := by decide +kernel
private theorem pass40_11_7 : sweep 40 11 1 7 = true := by decide +kernel
private theorem pass40_11_8 : sweep 40 11 1 8 = true := by decide +kernel
private theorem pass40_11_9 : sweep 40 11 1 9 = true := by decide +kernel
private theorem pass40_11_10 : sweep 40 11 1 10 = true := by decide +kernel
private theorem pass40_11_11 : sweep 40 11 1 11 = true := by decide +kernel
private theorem pass40_11_12 : sweep 40 11 1 12 = true := by decide +kernel
private theorem pass40_11_13 : sweep 40 11 1 13 = true := by decide +kernel
private theorem pass40_11_14 : sweep 40 11 1 14 = true := by decide +kernel
private theorem pass40_11_15 : sweep 40 11 1 15 = true := by decide +kernel
private theorem pass40_11_16 : sweep 40 11 1 16 = true := by decide +kernel
private theorem ready40_11 : Cover 40 11 :=
  Or.inr (add_spans (sweep 40 11 1) 0 8 9
 (add_spans (sweep 40 11 1) 0 4 4
 (add_spans (sweep 40 11 1) 0 2 2
 (add_spans (sweep 40 11 1) 0 1 1
 (start_point (sweep 40 11 1) 0 pass40_11_0)
 (start_point (sweep 40 11 1) 1 pass40_11_1))
 (add_spans (sweep 40 11 1) 2 1 1
 (start_point (sweep 40 11 1) 2 pass40_11_2)
 (start_point (sweep 40 11 1) 3 pass40_11_3)))
 (add_spans (sweep 40 11 1) 4 2 2
 (add_spans (sweep 40 11 1) 4 1 1
 (start_point (sweep 40 11 1) 4 pass40_11_4)
 (start_point (sweep 40 11 1) 5 pass40_11_5))
 (add_spans (sweep 40 11 1) 6 1 1
 (start_point (sweep 40 11 1) 6 pass40_11_6)
 (start_point (sweep 40 11 1) 7 pass40_11_7))))
 (add_spans (sweep 40 11 1) 8 4 5
 (add_spans (sweep 40 11 1) 8 2 2
 (add_spans (sweep 40 11 1) 8 1 1
 (start_point (sweep 40 11 1) 8 pass40_11_8)
 (start_point (sweep 40 11 1) 9 pass40_11_9))
 (add_spans (sweep 40 11 1) 10 1 1
 (start_point (sweep 40 11 1) 10 pass40_11_10)
 (start_point (sweep 40 11 1) 11 pass40_11_11)))
 (add_spans (sweep 40 11 1) 12 2 3
 (add_spans (sweep 40 11 1) 12 1 1
 (start_point (sweep 40 11 1) 12 pass40_11_12)
 (start_point (sweep 40 11 1) 13 pass40_11_13))
 (add_spans (sweep 40 11 1) 14 1 2
 (start_point (sweep 40 11 1) 14 pass40_11_14)
 (add_spans (sweep 40 11 1) 15 1 1
 (start_point (sweep 40 11 1) 15 pass40_11_15)
 (start_point (sweep 40 11 1) 16 pass40_11_16))))))
private theorem pass40_12_0 : sweep 40 12 1 0 = true := by decide +kernel
private theorem pass40_12_1 : sweep 40 12 1 1 = true := by decide +kernel
private theorem pass40_12_2 : sweep 40 12 1 2 = true := by decide +kernel
private theorem pass40_12_3 : sweep 40 12 1 3 = true := by decide +kernel
private theorem pass40_12_4 : sweep 40 12 1 4 = true := by decide +kernel
private theorem pass40_12_5 : sweep 40 12 1 5 = true := by decide +kernel
private theorem pass40_12_6 : sweep 40 12 1 6 = true := by decide +kernel
private theorem pass40_12_7 : sweep 40 12 1 7 = true := by decide +kernel
private theorem pass40_12_8 : sweep 40 12 1 8 = true := by decide +kernel
private theorem pass40_12_9 : sweep 40 12 1 9 = true := by decide +kernel
private theorem pass40_12_10 : sweep 40 12 1 10 = true := by decide +kernel
private theorem pass40_12_11 : sweep 40 12 1 11 = true := by decide +kernel
private theorem pass40_12_12 : sweep 40 12 1 12 = true := by decide +kernel
private theorem pass40_12_13 : sweep 40 12 1 13 = true := by decide +kernel
private theorem pass40_12_14 : sweep 40 12 1 14 = true := by decide +kernel
private theorem pass40_12_15 : sweep 40 12 1 15 = true := by decide +kernel
private theorem pass40_12_16 : sweep 40 12 1 16 = true := by decide +kernel
private theorem ready40_12 : Cover 40 12 :=
  Or.inr (add_spans (sweep 40 12 1) 0 8 9
 (add_spans (sweep 40 12 1) 0 4 4
 (add_spans (sweep 40 12 1) 0 2 2
 (add_spans (sweep 40 12 1) 0 1 1
 (start_point (sweep 40 12 1) 0 pass40_12_0)
 (start_point (sweep 40 12 1) 1 pass40_12_1))
 (add_spans (sweep 40 12 1) 2 1 1
 (start_point (sweep 40 12 1) 2 pass40_12_2)
 (start_point (sweep 40 12 1) 3 pass40_12_3)))
 (add_spans (sweep 40 12 1) 4 2 2
 (add_spans (sweep 40 12 1) 4 1 1
 (start_point (sweep 40 12 1) 4 pass40_12_4)
 (start_point (sweep 40 12 1) 5 pass40_12_5))
 (add_spans (sweep 40 12 1) 6 1 1
 (start_point (sweep 40 12 1) 6 pass40_12_6)
 (start_point (sweep 40 12 1) 7 pass40_12_7))))
 (add_spans (sweep 40 12 1) 8 4 5
 (add_spans (sweep 40 12 1) 8 2 2
 (add_spans (sweep 40 12 1) 8 1 1
 (start_point (sweep 40 12 1) 8 pass40_12_8)
 (start_point (sweep 40 12 1) 9 pass40_12_9))
 (add_spans (sweep 40 12 1) 10 1 1
 (start_point (sweep 40 12 1) 10 pass40_12_10)
 (start_point (sweep 40 12 1) 11 pass40_12_11)))
 (add_spans (sweep 40 12 1) 12 2 3
 (add_spans (sweep 40 12 1) 12 1 1
 (start_point (sweep 40 12 1) 12 pass40_12_12)
 (start_point (sweep 40 12 1) 13 pass40_12_13))
 (add_spans (sweep 40 12 1) 14 1 2
 (start_point (sweep 40 12 1) 14 pass40_12_14)
 (add_spans (sweep 40 12 1) 15 1 1
 (start_point (sweep 40 12 1) 15 pass40_12_15)
 (start_point (sweep 40 12 1) 16 pass40_12_16))))))
private theorem ready40_13 : Cover 40 13 := single (by decide +kernel)
private theorem pass40_14_0 : sweep 40 14 1 0 = true := by decide +kernel
private theorem pass40_14_1 : sweep 40 14 1 1 = true := by decide +kernel
private theorem pass40_14_2 : sweep 40 14 1 2 = true := by decide +kernel
private theorem pass40_14_3 : sweep 40 14 1 3 = true := by decide +kernel
private theorem pass40_14_4 : sweep 40 14 1 4 = true := by decide +kernel
private theorem pass40_14_5 : sweep 40 14 1 5 = true := by decide +kernel
private theorem pass40_14_6 : sweep 40 14 1 6 = true := by decide +kernel
private theorem pass40_14_7 : sweep 40 14 1 7 = true := by decide +kernel
private theorem pass40_14_8 : sweep 40 14 1 8 = true := by decide +kernel
private theorem pass40_14_9 : sweep 40 14 1 9 = true := by decide +kernel
private theorem pass40_14_10 : sweep 40 14 1 10 = true := by decide +kernel
private theorem pass40_14_11 : sweep 40 14 1 11 = true := by decide +kernel
private theorem pass40_14_12 : sweep 40 14 1 12 = true := by decide +kernel
private theorem pass40_14_13 : sweep 40 14 1 13 = true := by decide +kernel
private theorem pass40_14_14 : sweep 40 14 1 14 = true := by decide +kernel
private theorem pass40_14_15 : sweep 40 14 1 15 = true := by decide +kernel
private theorem pass40_14_16 : sweep 40 14 1 16 = true := by decide +kernel
private theorem ready40_14 : Cover 40 14 :=
  Or.inr (add_spans (sweep 40 14 1) 0 8 9
 (add_spans (sweep 40 14 1) 0 4 4
 (add_spans (sweep 40 14 1) 0 2 2
 (add_spans (sweep 40 14 1) 0 1 1
 (start_point (sweep 40 14 1) 0 pass40_14_0)
 (start_point (sweep 40 14 1) 1 pass40_14_1))
 (add_spans (sweep 40 14 1) 2 1 1
 (start_point (sweep 40 14 1) 2 pass40_14_2)
 (start_point (sweep 40 14 1) 3 pass40_14_3)))
 (add_spans (sweep 40 14 1) 4 2 2
 (add_spans (sweep 40 14 1) 4 1 1
 (start_point (sweep 40 14 1) 4 pass40_14_4)
 (start_point (sweep 40 14 1) 5 pass40_14_5))
 (add_spans (sweep 40 14 1) 6 1 1
 (start_point (sweep 40 14 1) 6 pass40_14_6)
 (start_point (sweep 40 14 1) 7 pass40_14_7))))
 (add_spans (sweep 40 14 1) 8 4 5
 (add_spans (sweep 40 14 1) 8 2 2
 (add_spans (sweep 40 14 1) 8 1 1
 (start_point (sweep 40 14 1) 8 pass40_14_8)
 (start_point (sweep 40 14 1) 9 pass40_14_9))
 (add_spans (sweep 40 14 1) 10 1 1
 (start_point (sweep 40 14 1) 10 pass40_14_10)
 (start_point (sweep 40 14 1) 11 pass40_14_11)))
 (add_spans (sweep 40 14 1) 12 2 3
 (add_spans (sweep 40 14 1) 12 1 1
 (start_point (sweep 40 14 1) 12 pass40_14_12)
 (start_point (sweep 40 14 1) 13 pass40_14_13))
 (add_spans (sweep 40 14 1) 14 1 2
 (start_point (sweep 40 14 1) 14 pass40_14_14)
 (add_spans (sweep 40 14 1) 15 1 1
 (start_point (sweep 40 14 1) 15 pass40_14_15)
 (start_point (sweep 40 14 1) 16 pass40_14_16))))))
private theorem pass40_15_0 : sweep 40 15 1 0 = true := by decide +kernel
private theorem pass40_15_1 : sweep 40 15 1 1 = true := by decide +kernel
private theorem pass40_15_2 : sweep 40 15 1 2 = true := by decide +kernel
private theorem pass40_15_3 : sweep 40 15 1 3 = true := by decide +kernel
private theorem pass40_15_4 : sweep 40 15 1 4 = true := by decide +kernel
private theorem pass40_15_5 : sweep 40 15 1 5 = true := by decide +kernel
private theorem pass40_15_6 : sweep 40 15 1 6 = true := by decide +kernel
private theorem pass40_15_7 : sweep 40 15 1 7 = true := by decide +kernel
private theorem pass40_15_8 : sweep 40 15 1 8 = true := by decide +kernel
private theorem pass40_15_9 : sweep 40 15 1 9 = true := by decide +kernel
private theorem pass40_15_10 : sweep 40 15 1 10 = true := by decide +kernel
private theorem pass40_15_11 : sweep 40 15 1 11 = true := by decide +kernel
private theorem pass40_15_12 : sweep 40 15 1 12 = true := by decide +kernel
private theorem pass40_15_13 : sweep 40 15 1 13 = true := by decide +kernel
private theorem pass40_15_14 : sweep 40 15 1 14 = true := by decide +kernel
private theorem pass40_15_15 : sweep 40 15 1 15 = true := by decide +kernel
private theorem pass40_15_16 : sweep 40 15 1 16 = true := by decide +kernel
private theorem ready40_15 : Cover 40 15 :=
  Or.inr (add_spans (sweep 40 15 1) 0 8 9
 (add_spans (sweep 40 15 1) 0 4 4
 (add_spans (sweep 40 15 1) 0 2 2
 (add_spans (sweep 40 15 1) 0 1 1
 (start_point (sweep 40 15 1) 0 pass40_15_0)
 (start_point (sweep 40 15 1) 1 pass40_15_1))
 (add_spans (sweep 40 15 1) 2 1 1
 (start_point (sweep 40 15 1) 2 pass40_15_2)
 (start_point (sweep 40 15 1) 3 pass40_15_3)))
 (add_spans (sweep 40 15 1) 4 2 2
 (add_spans (sweep 40 15 1) 4 1 1
 (start_point (sweep 40 15 1) 4 pass40_15_4)
 (start_point (sweep 40 15 1) 5 pass40_15_5))
 (add_spans (sweep 40 15 1) 6 1 1
 (start_point (sweep 40 15 1) 6 pass40_15_6)
 (start_point (sweep 40 15 1) 7 pass40_15_7))))
 (add_spans (sweep 40 15 1) 8 4 5
 (add_spans (sweep 40 15 1) 8 2 2
 (add_spans (sweep 40 15 1) 8 1 1
 (start_point (sweep 40 15 1) 8 pass40_15_8)
 (start_point (sweep 40 15 1) 9 pass40_15_9))
 (add_spans (sweep 40 15 1) 10 1 1
 (start_point (sweep 40 15 1) 10 pass40_15_10)
 (start_point (sweep 40 15 1) 11 pass40_15_11)))
 (add_spans (sweep 40 15 1) 12 2 3
 (add_spans (sweep 40 15 1) 12 1 1
 (start_point (sweep 40 15 1) 12 pass40_15_12)
 (start_point (sweep 40 15 1) 13 pass40_15_13))
 (add_spans (sweep 40 15 1) 14 1 2
 (start_point (sweep 40 15 1) 14 pass40_15_14)
 (add_spans (sweep 40 15 1) 15 1 1
 (start_point (sweep 40 15 1) 15 pass40_15_15)
 (start_point (sweep 40 15 1) 16 pass40_15_16))))))
private theorem pass40_16_0 : sweep 40 16 1 0 = true := by decide +kernel
private theorem pass40_16_1 : sweep 40 16 1 1 = true := by decide +kernel
private theorem pass40_16_2 : sweep 40 16 1 2 = true := by decide +kernel
private theorem pass40_16_3 : sweep 40 16 1 3 = true := by decide +kernel
private theorem pass40_16_4 : sweep 40 16 1 4 = true := by decide +kernel
private theorem pass40_16_5 : sweep 40 16 1 5 = true := by decide +kernel
private theorem pass40_16_6 : sweep 40 16 1 6 = true := by decide +kernel
private theorem pass40_16_7 : sweep 40 16 1 7 = true := by decide +kernel
private theorem pass40_16_8 : sweep 40 16 1 8 = true := by decide +kernel
private theorem pass40_16_9 : sweep 40 16 1 9 = true := by decide +kernel
private theorem pass40_16_10 : sweep 40 16 1 10 = true := by decide +kernel
private theorem pass40_16_11 : sweep 40 16 1 11 = true := by decide +kernel
private theorem pass40_16_12 : sweep 40 16 1 12 = true := by decide +kernel
private theorem pass40_16_13 : sweep 40 16 1 13 = true := by decide +kernel
private theorem pass40_16_14 : sweep 40 16 1 14 = true := by decide +kernel
private theorem pass40_16_15 : sweep 40 16 1 15 = true := by decide +kernel
private theorem pass40_16_16 : sweep 40 16 1 16 = true := by decide +kernel
private theorem ready40_16 : Cover 40 16 :=
  Or.inr (add_spans (sweep 40 16 1) 0 8 9
 (add_spans (sweep 40 16 1) 0 4 4
 (add_spans (sweep 40 16 1) 0 2 2
 (add_spans (sweep 40 16 1) 0 1 1
 (start_point (sweep 40 16 1) 0 pass40_16_0)
 (start_point (sweep 40 16 1) 1 pass40_16_1))
 (add_spans (sweep 40 16 1) 2 1 1
 (start_point (sweep 40 16 1) 2 pass40_16_2)
 (start_point (sweep 40 16 1) 3 pass40_16_3)))
 (add_spans (sweep 40 16 1) 4 2 2
 (add_spans (sweep 40 16 1) 4 1 1
 (start_point (sweep 40 16 1) 4 pass40_16_4)
 (start_point (sweep 40 16 1) 5 pass40_16_5))
 (add_spans (sweep 40 16 1) 6 1 1
 (start_point (sweep 40 16 1) 6 pass40_16_6)
 (start_point (sweep 40 16 1) 7 pass40_16_7))))
 (add_spans (sweep 40 16 1) 8 4 5
 (add_spans (sweep 40 16 1) 8 2 2
 (add_spans (sweep 40 16 1) 8 1 1
 (start_point (sweep 40 16 1) 8 pass40_16_8)
 (start_point (sweep 40 16 1) 9 pass40_16_9))
 (add_spans (sweep 40 16 1) 10 1 1
 (start_point (sweep 40 16 1) 10 pass40_16_10)
 (start_point (sweep 40 16 1) 11 pass40_16_11)))
 (add_spans (sweep 40 16 1) 12 2 3
 (add_spans (sweep 40 16 1) 12 1 1
 (start_point (sweep 40 16 1) 12 pass40_16_12)
 (start_point (sweep 40 16 1) 13 pass40_16_13))
 (add_spans (sweep 40 16 1) 14 1 2
 (start_point (sweep 40 16 1) 14 pass40_16_14)
 (add_spans (sweep 40 16 1) 15 1 1
 (start_point (sweep 40 16 1) 15 pass40_16_15)
 (start_point (sweep 40 16 1) 16 pass40_16_16))))))
private theorem ready40_17 : Cover 40 17 := single (by decide +kernel)
private theorem ready40_18 : Cover 40 18 := single (by decide +kernel)
private theorem pass40_19_0 : sweep 40 19 1 0 = true := by decide +kernel
private theorem pass40_19_1 : sweep 40 19 1 1 = true := by decide +kernel
private theorem pass40_19_2 : sweep 40 19 1 2 = true := by decide +kernel
private theorem pass40_19_3 : sweep 40 19 1 3 = true := by decide +kernel
private theorem pass40_19_4 : sweep 40 19 1 4 = true := by decide +kernel
private theorem pass40_19_5 : sweep 40 19 1 5 = true := by decide +kernel
private theorem pass40_19_6 : sweep 40 19 1 6 = true := by decide +kernel
private theorem pass40_19_7 : sweep 40 19 1 7 = true := by decide +kernel
private theorem pass40_19_8 : sweep 40 19 1 8 = true := by decide +kernel
private theorem pass40_19_9 : sweep 40 19 1 9 = true := by decide +kernel
private theorem pass40_19_10 : sweep 40 19 1 10 = true := by decide +kernel
private theorem pass40_19_11 : sweep 40 19 1 11 = true := by decide +kernel
private theorem pass40_19_12 : sweep 40 19 1 12 = true := by decide +kernel
private theorem pass40_19_13 : sweep 40 19 1 13 = true := by decide +kernel
private theorem pass40_19_14 : sweep 40 19 1 14 = true := by decide +kernel
private theorem pass40_19_15 : sweep 40 19 1 15 = true := by decide +kernel
private theorem pass40_19_16 : sweep 40 19 1 16 = true := by decide +kernel
private theorem ready40_19 : Cover 40 19 :=
  Or.inr (add_spans (sweep 40 19 1) 0 8 9
 (add_spans (sweep 40 19 1) 0 4 4
 (add_spans (sweep 40 19 1) 0 2 2
 (add_spans (sweep 40 19 1) 0 1 1
 (start_point (sweep 40 19 1) 0 pass40_19_0)
 (start_point (sweep 40 19 1) 1 pass40_19_1))
 (add_spans (sweep 40 19 1) 2 1 1
 (start_point (sweep 40 19 1) 2 pass40_19_2)
 (start_point (sweep 40 19 1) 3 pass40_19_3)))
 (add_spans (sweep 40 19 1) 4 2 2
 (add_spans (sweep 40 19 1) 4 1 1
 (start_point (sweep 40 19 1) 4 pass40_19_4)
 (start_point (sweep 40 19 1) 5 pass40_19_5))
 (add_spans (sweep 40 19 1) 6 1 1
 (start_point (sweep 40 19 1) 6 pass40_19_6)
 (start_point (sweep 40 19 1) 7 pass40_19_7))))
 (add_spans (sweep 40 19 1) 8 4 5
 (add_spans (sweep 40 19 1) 8 2 2
 (add_spans (sweep 40 19 1) 8 1 1
 (start_point (sweep 40 19 1) 8 pass40_19_8)
 (start_point (sweep 40 19 1) 9 pass40_19_9))
 (add_spans (sweep 40 19 1) 10 1 1
 (start_point (sweep 40 19 1) 10 pass40_19_10)
 (start_point (sweep 40 19 1) 11 pass40_19_11)))
 (add_spans (sweep 40 19 1) 12 2 3
 (add_spans (sweep 40 19 1) 12 1 1
 (start_point (sweep 40 19 1) 12 pass40_19_12)
 (start_point (sweep 40 19 1) 13 pass40_19_13))
 (add_spans (sweep 40 19 1) 14 1 2
 (start_point (sweep 40 19 1) 14 pass40_19_14)
 (add_spans (sweep 40 19 1) 15 1 1
 (start_point (sweep 40 19 1) 15 pass40_19_15)
 (start_point (sweep 40 19 1) 16 pass40_19_16))))))
private theorem ready40_20 : Cover 40 20 := single (by decide +kernel)
private theorem ready40_21 : Cover 40 21 := single (by decide +kernel)
private theorem pass40_22_0 : sweep 40 22 1 0 = true := by decide +kernel
private theorem pass40_22_1 : sweep 40 22 1 1 = true := by decide +kernel
private theorem pass40_22_2 : sweep 40 22 1 2 = true := by decide +kernel
private theorem pass40_22_3 : sweep 40 22 1 3 = true := by decide +kernel
private theorem pass40_22_4 : sweep 40 22 1 4 = true := by decide +kernel
private theorem pass40_22_5 : sweep 40 22 1 5 = true := by decide +kernel
private theorem pass40_22_6 : sweep 40 22 1 6 = true := by decide +kernel
private theorem pass40_22_7 : sweep 40 22 1 7 = true := by decide +kernel
private theorem pass40_22_8 : sweep 40 22 1 8 = true := by decide +kernel
private theorem pass40_22_9 : sweep 40 22 1 9 = true := by decide +kernel
private theorem pass40_22_10 : sweep 40 22 1 10 = true := by decide +kernel
private theorem pass40_22_11 : sweep 40 22 1 11 = true := by decide +kernel
private theorem pass40_22_12 : sweep 40 22 1 12 = true := by decide +kernel
private theorem pass40_22_13 : sweep 40 22 1 13 = true := by decide +kernel
private theorem pass40_22_14 : sweep 40 22 1 14 = true := by decide +kernel
private theorem pass40_22_15 : sweep 40 22 1 15 = true := by decide +kernel
private theorem pass40_22_16 : sweep 40 22 1 16 = true := by decide +kernel
private theorem ready40_22 : Cover 40 22 :=
  Or.inr (add_spans (sweep 40 22 1) 0 8 9
 (add_spans (sweep 40 22 1) 0 4 4
 (add_spans (sweep 40 22 1) 0 2 2
 (add_spans (sweep 40 22 1) 0 1 1
 (start_point (sweep 40 22 1) 0 pass40_22_0)
 (start_point (sweep 40 22 1) 1 pass40_22_1))
 (add_spans (sweep 40 22 1) 2 1 1
 (start_point (sweep 40 22 1) 2 pass40_22_2)
 (start_point (sweep 40 22 1) 3 pass40_22_3)))
 (add_spans (sweep 40 22 1) 4 2 2
 (add_spans (sweep 40 22 1) 4 1 1
 (start_point (sweep 40 22 1) 4 pass40_22_4)
 (start_point (sweep 40 22 1) 5 pass40_22_5))
 (add_spans (sweep 40 22 1) 6 1 1
 (start_point (sweep 40 22 1) 6 pass40_22_6)
 (start_point (sweep 40 22 1) 7 pass40_22_7))))
 (add_spans (sweep 40 22 1) 8 4 5
 (add_spans (sweep 40 22 1) 8 2 2
 (add_spans (sweep 40 22 1) 8 1 1
 (start_point (sweep 40 22 1) 8 pass40_22_8)
 (start_point (sweep 40 22 1) 9 pass40_22_9))
 (add_spans (sweep 40 22 1) 10 1 1
 (start_point (sweep 40 22 1) 10 pass40_22_10)
 (start_point (sweep 40 22 1) 11 pass40_22_11)))
 (add_spans (sweep 40 22 1) 12 2 3
 (add_spans (sweep 40 22 1) 12 1 1
 (start_point (sweep 40 22 1) 12 pass40_22_12)
 (start_point (sweep 40 22 1) 13 pass40_22_13))
 (add_spans (sweep 40 22 1) 14 1 2
 (start_point (sweep 40 22 1) 14 pass40_22_14)
 (add_spans (sweep 40 22 1) 15 1 1
 (start_point (sweep 40 22 1) 15 pass40_22_15)
 (start_point (sweep 40 22 1) 16 pass40_22_16))))))
private theorem pass40_23_0 : sweep 40 23 1 0 = true := by decide +kernel
private theorem pass40_23_1 : sweep 40 23 1 1 = true := by decide +kernel
private theorem pass40_23_2 : sweep 40 23 1 2 = true := by decide +kernel
private theorem pass40_23_3 : sweep 40 23 1 3 = true := by decide +kernel
private theorem pass40_23_4 : sweep 40 23 1 4 = true := by decide +kernel
private theorem pass40_23_5 : sweep 40 23 1 5 = true := by decide +kernel
private theorem pass40_23_6 : sweep 40 23 1 6 = true := by decide +kernel
private theorem pass40_23_7 : sweep 40 23 1 7 = true := by decide +kernel
private theorem pass40_23_8 : sweep 40 23 1 8 = true := by decide +kernel
private theorem pass40_23_9 : sweep 40 23 1 9 = true := by decide +kernel
private theorem pass40_23_10 : sweep 40 23 1 10 = true := by decide +kernel
private theorem pass40_23_11 : sweep 40 23 1 11 = true := by decide +kernel
private theorem pass40_23_12 : sweep 40 23 1 12 = true := by decide +kernel
private theorem pass40_23_13 : sweep 40 23 1 13 = true := by decide +kernel
private theorem pass40_23_14 : sweep 40 23 1 14 = true := by decide +kernel
private theorem pass40_23_15 : sweep 40 23 1 15 = true := by decide +kernel
private theorem pass40_23_16 : sweep 40 23 1 16 = true := by decide +kernel
private theorem ready40_23 : Cover 40 23 :=
  Or.inr (add_spans (sweep 40 23 1) 0 8 9
 (add_spans (sweep 40 23 1) 0 4 4
 (add_spans (sweep 40 23 1) 0 2 2
 (add_spans (sweep 40 23 1) 0 1 1
 (start_point (sweep 40 23 1) 0 pass40_23_0)
 (start_point (sweep 40 23 1) 1 pass40_23_1))
 (add_spans (sweep 40 23 1) 2 1 1
 (start_point (sweep 40 23 1) 2 pass40_23_2)
 (start_point (sweep 40 23 1) 3 pass40_23_3)))
 (add_spans (sweep 40 23 1) 4 2 2
 (add_spans (sweep 40 23 1) 4 1 1
 (start_point (sweep 40 23 1) 4 pass40_23_4)
 (start_point (sweep 40 23 1) 5 pass40_23_5))
 (add_spans (sweep 40 23 1) 6 1 1
 (start_point (sweep 40 23 1) 6 pass40_23_6)
 (start_point (sweep 40 23 1) 7 pass40_23_7))))
 (add_spans (sweep 40 23 1) 8 4 5
 (add_spans (sweep 40 23 1) 8 2 2
 (add_spans (sweep 40 23 1) 8 1 1
 (start_point (sweep 40 23 1) 8 pass40_23_8)
 (start_point (sweep 40 23 1) 9 pass40_23_9))
 (add_spans (sweep 40 23 1) 10 1 1
 (start_point (sweep 40 23 1) 10 pass40_23_10)
 (start_point (sweep 40 23 1) 11 pass40_23_11)))
 (add_spans (sweep 40 23 1) 12 2 3
 (add_spans (sweep 40 23 1) 12 1 1
 (start_point (sweep 40 23 1) 12 pass40_23_12)
 (start_point (sweep 40 23 1) 13 pass40_23_13))
 (add_spans (sweep 40 23 1) 14 1 2
 (start_point (sweep 40 23 1) 14 pass40_23_14)
 (add_spans (sweep 40 23 1) 15 1 1
 (start_point (sweep 40 23 1) 15 pass40_23_15)
 (start_point (sweep 40 23 1) 16 pass40_23_16))))))
private theorem pass40_24_0 : sweep 40 24 1 0 = true := by decide +kernel
private theorem pass40_24_1 : sweep 40 24 1 1 = true := by decide +kernel
private theorem pass40_24_2 : sweep 40 24 1 2 = true := by decide +kernel
private theorem pass40_24_3 : sweep 40 24 1 3 = true := by decide +kernel
private theorem pass40_24_4 : sweep 40 24 1 4 = true := by decide +kernel
private theorem pass40_24_5 : sweep 40 24 1 5 = true := by decide +kernel
private theorem pass40_24_6 : sweep 40 24 1 6 = true := by decide +kernel
private theorem pass40_24_7 : sweep 40 24 1 7 = true := by decide +kernel
private theorem pass40_24_8 : sweep 40 24 1 8 = true := by decide +kernel
private theorem pass40_24_9 : sweep 40 24 1 9 = true := by decide +kernel
private theorem pass40_24_10 : sweep 40 24 1 10 = true := by decide +kernel
private theorem pass40_24_11 : sweep 40 24 1 11 = true := by decide +kernel
private theorem pass40_24_12 : sweep 40 24 1 12 = true := by decide +kernel
private theorem pass40_24_13 : sweep 40 24 1 13 = true := by decide +kernel
private theorem pass40_24_14 : sweep 40 24 1 14 = true := by decide +kernel
private theorem pass40_24_15 : sweep 40 24 1 15 = true := by decide +kernel
private theorem pass40_24_16 : sweep 40 24 1 16 = true := by decide +kernel
private theorem ready40_24 : Cover 40 24 :=
  Or.inr (add_spans (sweep 40 24 1) 0 8 9
 (add_spans (sweep 40 24 1) 0 4 4
 (add_spans (sweep 40 24 1) 0 2 2
 (add_spans (sweep 40 24 1) 0 1 1
 (start_point (sweep 40 24 1) 0 pass40_24_0)
 (start_point (sweep 40 24 1) 1 pass40_24_1))
 (add_spans (sweep 40 24 1) 2 1 1
 (start_point (sweep 40 24 1) 2 pass40_24_2)
 (start_point (sweep 40 24 1) 3 pass40_24_3)))
 (add_spans (sweep 40 24 1) 4 2 2
 (add_spans (sweep 40 24 1) 4 1 1
 (start_point (sweep 40 24 1) 4 pass40_24_4)
 (start_point (sweep 40 24 1) 5 pass40_24_5))
 (add_spans (sweep 40 24 1) 6 1 1
 (start_point (sweep 40 24 1) 6 pass40_24_6)
 (start_point (sweep 40 24 1) 7 pass40_24_7))))
 (add_spans (sweep 40 24 1) 8 4 5
 (add_spans (sweep 40 24 1) 8 2 2
 (add_spans (sweep 40 24 1) 8 1 1
 (start_point (sweep 40 24 1) 8 pass40_24_8)
 (start_point (sweep 40 24 1) 9 pass40_24_9))
 (add_spans (sweep 40 24 1) 10 1 1
 (start_point (sweep 40 24 1) 10 pass40_24_10)
 (start_point (sweep 40 24 1) 11 pass40_24_11)))
 (add_spans (sweep 40 24 1) 12 2 3
 (add_spans (sweep 40 24 1) 12 1 1
 (start_point (sweep 40 24 1) 12 pass40_24_12)
 (start_point (sweep 40 24 1) 13 pass40_24_13))
 (add_spans (sweep 40 24 1) 14 1 2
 (start_point (sweep 40 24 1) 14 pass40_24_14)
 (add_spans (sweep 40 24 1) 15 1 1
 (start_point (sweep 40 24 1) 15 pass40_24_15)
 (start_point (sweep 40 24 1) 16 pass40_24_16))))))
private theorem ready40_25 : Cover 40 25 := single (by decide +kernel)
private theorem pass40_26_0 : sweep 40 26 1 0 = true := by decide +kernel
private theorem pass40_26_1 : sweep 40 26 1 1 = true := by decide +kernel
private theorem pass40_26_2 : sweep 40 26 1 2 = true := by decide +kernel
private theorem pass40_26_3 : sweep 40 26 1 3 = true := by decide +kernel
private theorem pass40_26_4 : sweep 40 26 1 4 = true := by decide +kernel
private theorem pass40_26_5 : sweep 40 26 1 5 = true := by decide +kernel
private theorem pass40_26_6 : sweep 40 26 1 6 = true := by decide +kernel
private theorem pass40_26_7 : sweep 40 26 1 7 = true := by decide +kernel
private theorem pass40_26_8 : sweep 40 26 1 8 = true := by decide +kernel
private theorem pass40_26_9 : sweep 40 26 1 9 = true := by decide +kernel
private theorem pass40_26_10 : sweep 40 26 1 10 = true := by decide +kernel
private theorem pass40_26_11 : sweep 40 26 1 11 = true := by decide +kernel
private theorem pass40_26_12 : sweep 40 26 1 12 = true := by decide +kernel
private theorem pass40_26_13 : sweep 40 26 1 13 = true := by decide +kernel
private theorem pass40_26_14 : sweep 40 26 1 14 = true := by decide +kernel
private theorem pass40_26_15 : sweep 40 26 1 15 = true := by decide +kernel
private theorem pass40_26_16 : sweep 40 26 1 16 = true := by decide +kernel
private theorem ready40_26 : Cover 40 26 :=
  Or.inr (add_spans (sweep 40 26 1) 0 8 9
 (add_spans (sweep 40 26 1) 0 4 4
 (add_spans (sweep 40 26 1) 0 2 2
 (add_spans (sweep 40 26 1) 0 1 1
 (start_point (sweep 40 26 1) 0 pass40_26_0)
 (start_point (sweep 40 26 1) 1 pass40_26_1))
 (add_spans (sweep 40 26 1) 2 1 1
 (start_point (sweep 40 26 1) 2 pass40_26_2)
 (start_point (sweep 40 26 1) 3 pass40_26_3)))
 (add_spans (sweep 40 26 1) 4 2 2
 (add_spans (sweep 40 26 1) 4 1 1
 (start_point (sweep 40 26 1) 4 pass40_26_4)
 (start_point (sweep 40 26 1) 5 pass40_26_5))
 (add_spans (sweep 40 26 1) 6 1 1
 (start_point (sweep 40 26 1) 6 pass40_26_6)
 (start_point (sweep 40 26 1) 7 pass40_26_7))))
 (add_spans (sweep 40 26 1) 8 4 5
 (add_spans (sweep 40 26 1) 8 2 2
 (add_spans (sweep 40 26 1) 8 1 1
 (start_point (sweep 40 26 1) 8 pass40_26_8)
 (start_point (sweep 40 26 1) 9 pass40_26_9))
 (add_spans (sweep 40 26 1) 10 1 1
 (start_point (sweep 40 26 1) 10 pass40_26_10)
 (start_point (sweep 40 26 1) 11 pass40_26_11)))
 (add_spans (sweep 40 26 1) 12 2 3
 (add_spans (sweep 40 26 1) 12 1 1
 (start_point (sweep 40 26 1) 12 pass40_26_12)
 (start_point (sweep 40 26 1) 13 pass40_26_13))
 (add_spans (sweep 40 26 1) 14 1 2
 (start_point (sweep 40 26 1) 14 pass40_26_14)
 (add_spans (sweep 40 26 1) 15 1 1
 (start_point (sweep 40 26 1) 15 pass40_26_15)
 (start_point (sweep 40 26 1) 16 pass40_26_16))))))
private theorem pass40_27_0 : sweep 40 27 1 0 = true := by decide +kernel
private theorem pass40_27_1 : sweep 40 27 1 1 = true := by decide +kernel
private theorem pass40_27_2 : sweep 40 27 1 2 = true := by decide +kernel
private theorem pass40_27_3 : sweep 40 27 1 3 = true := by decide +kernel
private theorem pass40_27_4 : sweep 40 27 1 4 = true := by decide +kernel
private theorem pass40_27_5 : sweep 40 27 1 5 = true := by decide +kernel
private theorem pass40_27_6 : sweep 40 27 1 6 = true := by decide +kernel
private theorem pass40_27_7 : sweep 40 27 1 7 = true := by decide +kernel
private theorem pass40_27_8 : sweep 40 27 1 8 = true := by decide +kernel
private theorem pass40_27_9 : sweep 40 27 1 9 = true := by decide +kernel
private theorem pass40_27_10 : sweep 40 27 1 10 = true := by decide +kernel
private theorem pass40_27_11 : sweep 40 27 1 11 = true := by decide +kernel
private theorem pass40_27_12 : sweep 40 27 1 12 = true := by decide +kernel
private theorem pass40_27_13 : sweep 40 27 1 13 = true := by decide +kernel
private theorem pass40_27_14 : sweep 40 27 1 14 = true := by decide +kernel
private theorem pass40_27_15 : sweep 40 27 1 15 = true := by decide +kernel
private theorem pass40_27_16 : sweep 40 27 1 16 = true := by decide +kernel
private theorem ready40_27 : Cover 40 27 :=
  Or.inr (add_spans (sweep 40 27 1) 0 8 9
 (add_spans (sweep 40 27 1) 0 4 4
 (add_spans (sweep 40 27 1) 0 2 2
 (add_spans (sweep 40 27 1) 0 1 1
 (start_point (sweep 40 27 1) 0 pass40_27_0)
 (start_point (sweep 40 27 1) 1 pass40_27_1))
 (add_spans (sweep 40 27 1) 2 1 1
 (start_point (sweep 40 27 1) 2 pass40_27_2)
 (start_point (sweep 40 27 1) 3 pass40_27_3)))
 (add_spans (sweep 40 27 1) 4 2 2
 (add_spans (sweep 40 27 1) 4 1 1
 (start_point (sweep 40 27 1) 4 pass40_27_4)
 (start_point (sweep 40 27 1) 5 pass40_27_5))
 (add_spans (sweep 40 27 1) 6 1 1
 (start_point (sweep 40 27 1) 6 pass40_27_6)
 (start_point (sweep 40 27 1) 7 pass40_27_7))))
 (add_spans (sweep 40 27 1) 8 4 5
 (add_spans (sweep 40 27 1) 8 2 2
 (add_spans (sweep 40 27 1) 8 1 1
 (start_point (sweep 40 27 1) 8 pass40_27_8)
 (start_point (sweep 40 27 1) 9 pass40_27_9))
 (add_spans (sweep 40 27 1) 10 1 1
 (start_point (sweep 40 27 1) 10 pass40_27_10)
 (start_point (sweep 40 27 1) 11 pass40_27_11)))
 (add_spans (sweep 40 27 1) 12 2 3
 (add_spans (sweep 40 27 1) 12 1 1
 (start_point (sweep 40 27 1) 12 pass40_27_12)
 (start_point (sweep 40 27 1) 13 pass40_27_13))
 (add_spans (sweep 40 27 1) 14 1 2
 (start_point (sweep 40 27 1) 14 pass40_27_14)
 (add_spans (sweep 40 27 1) 15 1 1
 (start_point (sweep 40 27 1) 15 pass40_27_15)
 (start_point (sweep 40 27 1) 16 pass40_27_16))))))
private theorem pass40_28_0 : sweep 40 28 1 0 = true := by decide +kernel
private theorem pass40_28_1 : sweep 40 28 1 1 = true := by decide +kernel
private theorem pass40_28_2 : sweep 40 28 1 2 = true := by decide +kernel
private theorem pass40_28_3 : sweep 40 28 1 3 = true := by decide +kernel
private theorem pass40_28_4 : sweep 40 28 1 4 = true := by decide +kernel
private theorem pass40_28_5 : sweep 40 28 1 5 = true := by decide +kernel
private theorem pass40_28_6 : sweep 40 28 1 6 = true := by decide +kernel
private theorem pass40_28_7 : sweep 40 28 1 7 = true := by decide +kernel
private theorem pass40_28_8 : sweep 40 28 1 8 = true := by decide +kernel
private theorem pass40_28_9 : sweep 40 28 1 9 = true := by decide +kernel
private theorem pass40_28_10 : sweep 40 28 1 10 = true := by decide +kernel
private theorem pass40_28_11 : sweep 40 28 1 11 = true := by decide +kernel
private theorem pass40_28_12 : sweep 40 28 1 12 = true := by decide +kernel
private theorem pass40_28_13 : sweep 40 28 1 13 = true := by decide +kernel
private theorem pass40_28_14 : sweep 40 28 1 14 = true := by decide +kernel
private theorem pass40_28_15 : sweep 40 28 1 15 = true := by decide +kernel
private theorem pass40_28_16 : sweep 40 28 1 16 = true := by decide +kernel
private theorem ready40_28 : Cover 40 28 :=
  Or.inr (add_spans (sweep 40 28 1) 0 8 9
 (add_spans (sweep 40 28 1) 0 4 4
 (add_spans (sweep 40 28 1) 0 2 2
 (add_spans (sweep 40 28 1) 0 1 1
 (start_point (sweep 40 28 1) 0 pass40_28_0)
 (start_point (sweep 40 28 1) 1 pass40_28_1))
 (add_spans (sweep 40 28 1) 2 1 1
 (start_point (sweep 40 28 1) 2 pass40_28_2)
 (start_point (sweep 40 28 1) 3 pass40_28_3)))
 (add_spans (sweep 40 28 1) 4 2 2
 (add_spans (sweep 40 28 1) 4 1 1
 (start_point (sweep 40 28 1) 4 pass40_28_4)
 (start_point (sweep 40 28 1) 5 pass40_28_5))
 (add_spans (sweep 40 28 1) 6 1 1
 (start_point (sweep 40 28 1) 6 pass40_28_6)
 (start_point (sweep 40 28 1) 7 pass40_28_7))))
 (add_spans (sweep 40 28 1) 8 4 5
 (add_spans (sweep 40 28 1) 8 2 2
 (add_spans (sweep 40 28 1) 8 1 1
 (start_point (sweep 40 28 1) 8 pass40_28_8)
 (start_point (sweep 40 28 1) 9 pass40_28_9))
 (add_spans (sweep 40 28 1) 10 1 1
 (start_point (sweep 40 28 1) 10 pass40_28_10)
 (start_point (sweep 40 28 1) 11 pass40_28_11)))
 (add_spans (sweep 40 28 1) 12 2 3
 (add_spans (sweep 40 28 1) 12 1 1
 (start_point (sweep 40 28 1) 12 pass40_28_12)
 (start_point (sweep 40 28 1) 13 pass40_28_13))
 (add_spans (sweep 40 28 1) 14 1 2
 (start_point (sweep 40 28 1) 14 pass40_28_14)
 (add_spans (sweep 40 28 1) 15 1 1
 (start_point (sweep 40 28 1) 15 pass40_28_15)
 (start_point (sweep 40 28 1) 16 pass40_28_16))))))
private theorem ready40_29 : Cover 40 29 := single (by decide +kernel)
private theorem ready40_30 : Cover 40 30 := single (by decide +kernel)
private theorem pass40_31_0 : sweep 40 31 1 0 = true := by decide +kernel
private theorem pass40_31_1 : sweep 40 31 1 1 = true := by decide +kernel
private theorem pass40_31_2 : sweep 40 31 1 2 = true := by decide +kernel
private theorem pass40_31_3 : sweep 40 31 1 3 = true := by decide +kernel
private theorem pass40_31_4 : sweep 40 31 1 4 = true := by decide +kernel
private theorem pass40_31_5 : sweep 40 31 1 5 = true := by decide +kernel
private theorem pass40_31_6 : sweep 40 31 1 6 = true := by decide +kernel
private theorem pass40_31_7 : sweep 40 31 1 7 = true := by decide +kernel
private theorem pass40_31_8 : sweep 40 31 1 8 = true := by decide +kernel
private theorem pass40_31_9 : sweep 40 31 1 9 = true := by decide +kernel
private theorem pass40_31_10 : sweep 40 31 1 10 = true := by decide +kernel
private theorem pass40_31_11 : sweep 40 31 1 11 = true := by decide +kernel
private theorem pass40_31_12 : sweep 40 31 1 12 = true := by decide +kernel
private theorem pass40_31_13 : sweep 40 31 1 13 = true := by decide +kernel
private theorem pass40_31_14 : sweep 40 31 1 14 = true := by decide +kernel
private theorem pass40_31_15 : sweep 40 31 1 15 = true := by decide +kernel
private theorem pass40_31_16 : sweep 40 31 1 16 = true := by decide +kernel
private theorem ready40_31 : Cover 40 31 :=
  Or.inr (add_spans (sweep 40 31 1) 0 8 9
 (add_spans (sweep 40 31 1) 0 4 4
 (add_spans (sweep 40 31 1) 0 2 2
 (add_spans (sweep 40 31 1) 0 1 1
 (start_point (sweep 40 31 1) 0 pass40_31_0)
 (start_point (sweep 40 31 1) 1 pass40_31_1))
 (add_spans (sweep 40 31 1) 2 1 1
 (start_point (sweep 40 31 1) 2 pass40_31_2)
 (start_point (sweep 40 31 1) 3 pass40_31_3)))
 (add_spans (sweep 40 31 1) 4 2 2
 (add_spans (sweep 40 31 1) 4 1 1
 (start_point (sweep 40 31 1) 4 pass40_31_4)
 (start_point (sweep 40 31 1) 5 pass40_31_5))
 (add_spans (sweep 40 31 1) 6 1 1
 (start_point (sweep 40 31 1) 6 pass40_31_6)
 (start_point (sweep 40 31 1) 7 pass40_31_7))))
 (add_spans (sweep 40 31 1) 8 4 5
 (add_spans (sweep 40 31 1) 8 2 2
 (add_spans (sweep 40 31 1) 8 1 1
 (start_point (sweep 40 31 1) 8 pass40_31_8)
 (start_point (sweep 40 31 1) 9 pass40_31_9))
 (add_spans (sweep 40 31 1) 10 1 1
 (start_point (sweep 40 31 1) 10 pass40_31_10)
 (start_point (sweep 40 31 1) 11 pass40_31_11)))
 (add_spans (sweep 40 31 1) 12 2 3
 (add_spans (sweep 40 31 1) 12 1 1
 (start_point (sweep 40 31 1) 12 pass40_31_12)
 (start_point (sweep 40 31 1) 13 pass40_31_13))
 (add_spans (sweep 40 31 1) 14 1 2
 (start_point (sweep 40 31 1) 14 pass40_31_14)
 (add_spans (sweep 40 31 1) 15 1 1
 (start_point (sweep 40 31 1) 15 pass40_31_15)
 (start_point (sweep 40 31 1) 16 pass40_31_16))))))
theorem keySet40 : AllKeys 40 := by
  intro v hv
  interval_cases v
  · exact ready40_0
  · exact ready40_1
  · exact ready40_2
  · exact ready40_3
  · exact ready40_4
  · exact ready40_5
  · exact ready40_6
  · exact ready40_7
  · exact ready40_8
  · exact ready40_9
  · exact ready40_10
  · exact ready40_11
  · exact ready40_12
  · exact ready40_13
  · exact ready40_14
  · exact ready40_15
  · exact ready40_16
  · exact ready40_17
  · exact ready40_18
  · exact ready40_19
  · exact ready40_20
  · exact ready40_21
  · exact ready40_22
  · exact ready40_23
  · exact ready40_24
  · exact ready40_25
  · exact ready40_26
  · exact ready40_27
  · exact ready40_28
  · exact ready40_29
  · exact ready40_30
  · exact ready40_31
#print axioms keySet40

end SparsePowers.FrontJoin.Triangle.Direct
