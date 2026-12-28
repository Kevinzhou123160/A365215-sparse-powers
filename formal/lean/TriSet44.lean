import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready44_0 : Cover 44 0 := single (by decide +kernel)
private theorem pass44_1_0 : sweep 44 1 1 0 = true := by decide +kernel
private theorem pass44_1_1 : sweep 44 1 1 1 = true := by decide +kernel
private theorem pass44_1_2 : sweep 44 1 1 2 = true := by decide +kernel
private theorem pass44_1_3 : sweep 44 1 1 3 = true := by decide +kernel
private theorem pass44_1_4 : sweep 44 1 1 4 = true := by decide +kernel
private theorem pass44_1_5 : sweep 44 1 1 5 = true := by decide +kernel
private theorem pass44_1_6 : sweep 44 1 1 6 = true := by decide +kernel
private theorem pass44_1_7 : sweep 44 1 1 7 = true := by decide +kernel
private theorem pass44_1_8 : sweep 44 1 1 8 = true := by decide +kernel
private theorem pass44_1_9 : sweep 44 1 1 9 = true := by decide +kernel
private theorem pass44_1_10 : sweep 44 1 1 10 = true := by decide +kernel
private theorem pass44_1_11 : sweep 44 1 1 11 = true := by decide +kernel
private theorem pass44_1_12 : sweep 44 1 1 12 = true := by decide +kernel
private theorem pass44_1_13 : sweep 44 1 1 13 = true := by decide +kernel
private theorem pass44_1_14 : sweep 44 1 1 14 = true := by decide +kernel
private theorem pass44_1_15 : sweep 44 1 1 15 = true := by decide +kernel
private theorem pass44_1_16 : sweep 44 1 1 16 = true := by decide +kernel
private theorem ready44_1 : Cover 44 1 :=
  Or.inr (add_spans (sweep 44 1 1) 0 8 9
 (add_spans (sweep 44 1 1) 0 4 4
 (add_spans (sweep 44 1 1) 0 2 2
 (add_spans (sweep 44 1 1) 0 1 1
 (start_point (sweep 44 1 1) 0 pass44_1_0)
 (start_point (sweep 44 1 1) 1 pass44_1_1))
 (add_spans (sweep 44 1 1) 2 1 1
 (start_point (sweep 44 1 1) 2 pass44_1_2)
 (start_point (sweep 44 1 1) 3 pass44_1_3)))
 (add_spans (sweep 44 1 1) 4 2 2
 (add_spans (sweep 44 1 1) 4 1 1
 (start_point (sweep 44 1 1) 4 pass44_1_4)
 (start_point (sweep 44 1 1) 5 pass44_1_5))
 (add_spans (sweep 44 1 1) 6 1 1
 (start_point (sweep 44 1 1) 6 pass44_1_6)
 (start_point (sweep 44 1 1) 7 pass44_1_7))))
 (add_spans (sweep 44 1 1) 8 4 5
 (add_spans (sweep 44 1 1) 8 2 2
 (add_spans (sweep 44 1 1) 8 1 1
 (start_point (sweep 44 1 1) 8 pass44_1_8)
 (start_point (sweep 44 1 1) 9 pass44_1_9))
 (add_spans (sweep 44 1 1) 10 1 1
 (start_point (sweep 44 1 1) 10 pass44_1_10)
 (start_point (sweep 44 1 1) 11 pass44_1_11)))
 (add_spans (sweep 44 1 1) 12 2 3
 (add_spans (sweep 44 1 1) 12 1 1
 (start_point (sweep 44 1 1) 12 pass44_1_12)
 (start_point (sweep 44 1 1) 13 pass44_1_13))
 (add_spans (sweep 44 1 1) 14 1 2
 (start_point (sweep 44 1 1) 14 pass44_1_14)
 (add_spans (sweep 44 1 1) 15 1 1
 (start_point (sweep 44 1 1) 15 pass44_1_15)
 (start_point (sweep 44 1 1) 16 pass44_1_16))))))
private theorem pass44_2_0 : sweep 44 2 1 0 = true := by decide +kernel
private theorem pass44_2_1 : sweep 44 2 1 1 = true := by decide +kernel
private theorem pass44_2_2 : sweep 44 2 1 2 = true := by decide +kernel
private theorem pass44_2_3 : sweep 44 2 1 3 = true := by decide +kernel
private theorem pass44_2_4 : sweep 44 2 1 4 = true := by decide +kernel
private theorem pass44_2_5 : sweep 44 2 1 5 = true := by decide +kernel
private theorem pass44_2_6 : sweep 44 2 1 6 = true := by decide +kernel
private theorem pass44_2_7 : sweep 44 2 1 7 = true := by decide +kernel
private theorem pass44_2_8 : sweep 44 2 1 8 = true := by decide +kernel
private theorem pass44_2_9 : sweep 44 2 1 9 = true := by decide +kernel
private theorem pass44_2_10 : sweep 44 2 1 10 = true := by decide +kernel
private theorem pass44_2_11 : sweep 44 2 1 11 = true := by decide +kernel
private theorem pass44_2_12 : sweep 44 2 1 12 = true := by decide +kernel
private theorem pass44_2_13 : sweep 44 2 1 13 = true := by decide +kernel
private theorem pass44_2_14 : sweep 44 2 1 14 = true := by decide +kernel
private theorem pass44_2_15 : sweep 44 2 1 15 = true := by decide +kernel
private theorem pass44_2_16 : sweep 44 2 1 16 = true := by decide +kernel
private theorem ready44_2 : Cover 44 2 :=
  Or.inr (add_spans (sweep 44 2 1) 0 8 9
 (add_spans (sweep 44 2 1) 0 4 4
 (add_spans (sweep 44 2 1) 0 2 2
 (add_spans (sweep 44 2 1) 0 1 1
 (start_point (sweep 44 2 1) 0 pass44_2_0)
 (start_point (sweep 44 2 1) 1 pass44_2_1))
 (add_spans (sweep 44 2 1) 2 1 1
 (start_point (sweep 44 2 1) 2 pass44_2_2)
 (start_point (sweep 44 2 1) 3 pass44_2_3)))
 (add_spans (sweep 44 2 1) 4 2 2
 (add_spans (sweep 44 2 1) 4 1 1
 (start_point (sweep 44 2 1) 4 pass44_2_4)
 (start_point (sweep 44 2 1) 5 pass44_2_5))
 (add_spans (sweep 44 2 1) 6 1 1
 (start_point (sweep 44 2 1) 6 pass44_2_6)
 (start_point (sweep 44 2 1) 7 pass44_2_7))))
 (add_spans (sweep 44 2 1) 8 4 5
 (add_spans (sweep 44 2 1) 8 2 2
 (add_spans (sweep 44 2 1) 8 1 1
 (start_point (sweep 44 2 1) 8 pass44_2_8)
 (start_point (sweep 44 2 1) 9 pass44_2_9))
 (add_spans (sweep 44 2 1) 10 1 1
 (start_point (sweep 44 2 1) 10 pass44_2_10)
 (start_point (sweep 44 2 1) 11 pass44_2_11)))
 (add_spans (sweep 44 2 1) 12 2 3
 (add_spans (sweep 44 2 1) 12 1 1
 (start_point (sweep 44 2 1) 12 pass44_2_12)
 (start_point (sweep 44 2 1) 13 pass44_2_13))
 (add_spans (sweep 44 2 1) 14 1 2
 (start_point (sweep 44 2 1) 14 pass44_2_14)
 (add_spans (sweep 44 2 1) 15 1 1
 (start_point (sweep 44 2 1) 15 pass44_2_15)
 (start_point (sweep 44 2 1) 16 pass44_2_16))))))
private theorem pass44_3_0 : sweep 44 3 1 0 = true := by decide +kernel
private theorem pass44_3_1 : sweep 44 3 1 1 = true := by decide +kernel
private theorem pass44_3_2 : sweep 44 3 1 2 = true := by decide +kernel
private theorem pass44_3_3 : sweep 44 3 1 3 = true := by decide +kernel
private theorem pass44_3_4 : sweep 44 3 1 4 = true := by decide +kernel
private theorem pass44_3_5 : sweep 44 3 1 5 = true := by decide +kernel
private theorem pass44_3_6 : sweep 44 3 1 6 = true := by decide +kernel
private theorem pass44_3_7 : sweep 44 3 1 7 = true := by decide +kernel
private theorem pass44_3_8 : sweep 44 3 1 8 = true := by decide +kernel
private theorem pass44_3_9 : sweep 44 3 1 9 = true := by decide +kernel
private theorem pass44_3_10 : sweep 44 3 1 10 = true := by decide +kernel
private theorem pass44_3_11 : sweep 44 3 1 11 = true := by decide +kernel
private theorem pass44_3_12 : sweep 44 3 1 12 = true := by decide +kernel
private theorem pass44_3_13 : sweep 44 3 1 13 = true := by decide +kernel
private theorem pass44_3_14 : sweep 44 3 1 14 = true := by decide +kernel
private theorem pass44_3_15 : sweep 44 3 1 15 = true := by decide +kernel
private theorem pass44_3_16 : sweep 44 3 1 16 = true := by decide +kernel
private theorem ready44_3 : Cover 44 3 :=
  Or.inr (add_spans (sweep 44 3 1) 0 8 9
 (add_spans (sweep 44 3 1) 0 4 4
 (add_spans (sweep 44 3 1) 0 2 2
 (add_spans (sweep 44 3 1) 0 1 1
 (start_point (sweep 44 3 1) 0 pass44_3_0)
 (start_point (sweep 44 3 1) 1 pass44_3_1))
 (add_spans (sweep 44 3 1) 2 1 1
 (start_point (sweep 44 3 1) 2 pass44_3_2)
 (start_point (sweep 44 3 1) 3 pass44_3_3)))
 (add_spans (sweep 44 3 1) 4 2 2
 (add_spans (sweep 44 3 1) 4 1 1
 (start_point (sweep 44 3 1) 4 pass44_3_4)
 (start_point (sweep 44 3 1) 5 pass44_3_5))
 (add_spans (sweep 44 3 1) 6 1 1
 (start_point (sweep 44 3 1) 6 pass44_3_6)
 (start_point (sweep 44 3 1) 7 pass44_3_7))))
 (add_spans (sweep 44 3 1) 8 4 5
 (add_spans (sweep 44 3 1) 8 2 2
 (add_spans (sweep 44 3 1) 8 1 1
 (start_point (sweep 44 3 1) 8 pass44_3_8)
 (start_point (sweep 44 3 1) 9 pass44_3_9))
 (add_spans (sweep 44 3 1) 10 1 1
 (start_point (sweep 44 3 1) 10 pass44_3_10)
 (start_point (sweep 44 3 1) 11 pass44_3_11)))
 (add_spans (sweep 44 3 1) 12 2 3
 (add_spans (sweep 44 3 1) 12 1 1
 (start_point (sweep 44 3 1) 12 pass44_3_12)
 (start_point (sweep 44 3 1) 13 pass44_3_13))
 (add_spans (sweep 44 3 1) 14 1 2
 (start_point (sweep 44 3 1) 14 pass44_3_14)
 (add_spans (sweep 44 3 1) 15 1 1
 (start_point (sweep 44 3 1) 15 pass44_3_15)
 (start_point (sweep 44 3 1) 16 pass44_3_16))))))
private theorem ready44_4 : Cover 44 4 := single (by decide +kernel)
private theorem ready44_5 : Cover 44 5 := single (by decide +kernel)
private theorem ready44_6 : Cover 44 6 := single (by decide +kernel)
private theorem ready44_7 : Cover 44 7 := single (by decide +kernel)
private theorem ready44_8 : Cover 44 8 := single (by decide +kernel)
private theorem ready44_9 : Cover 44 9 := single (by decide +kernel)
private theorem ready44_10 : Cover 44 10 := single (by decide +kernel)
private theorem pass44_11_0 : sweep 44 11 1 0 = true := by decide +kernel
private theorem pass44_11_1 : sweep 44 11 1 1 = true := by decide +kernel
private theorem pass44_11_2 : sweep 44 11 1 2 = true := by decide +kernel
private theorem pass44_11_3 : sweep 44 11 1 3 = true := by decide +kernel
private theorem pass44_11_4 : sweep 44 11 1 4 = true := by decide +kernel
private theorem pass44_11_5 : sweep 44 11 1 5 = true := by decide +kernel
private theorem pass44_11_6 : sweep 44 11 1 6 = true := by decide +kernel
private theorem pass44_11_7 : sweep 44 11 1 7 = true := by decide +kernel
private theorem pass44_11_8 : sweep 44 11 1 8 = true := by decide +kernel
private theorem pass44_11_9 : sweep 44 11 1 9 = true := by decide +kernel
private theorem pass44_11_10 : sweep 44 11 1 10 = true := by decide +kernel
private theorem pass44_11_11 : sweep 44 11 1 11 = true := by decide +kernel
private theorem pass44_11_12 : sweep 44 11 1 12 = true := by decide +kernel
private theorem pass44_11_13 : sweep 44 11 1 13 = true := by decide +kernel
private theorem pass44_11_14 : sweep 44 11 1 14 = true := by decide +kernel
private theorem pass44_11_15 : sweep 44 11 1 15 = true := by decide +kernel
private theorem pass44_11_16 : sweep 44 11 1 16 = true := by decide +kernel
private theorem ready44_11 : Cover 44 11 :=
  Or.inr (add_spans (sweep 44 11 1) 0 8 9
 (add_spans (sweep 44 11 1) 0 4 4
 (add_spans (sweep 44 11 1) 0 2 2
 (add_spans (sweep 44 11 1) 0 1 1
 (start_point (sweep 44 11 1) 0 pass44_11_0)
 (start_point (sweep 44 11 1) 1 pass44_11_1))
 (add_spans (sweep 44 11 1) 2 1 1
 (start_point (sweep 44 11 1) 2 pass44_11_2)
 (start_point (sweep 44 11 1) 3 pass44_11_3)))
 (add_spans (sweep 44 11 1) 4 2 2
 (add_spans (sweep 44 11 1) 4 1 1
 (start_point (sweep 44 11 1) 4 pass44_11_4)
 (start_point (sweep 44 11 1) 5 pass44_11_5))
 (add_spans (sweep 44 11 1) 6 1 1
 (start_point (sweep 44 11 1) 6 pass44_11_6)
 (start_point (sweep 44 11 1) 7 pass44_11_7))))
 (add_spans (sweep 44 11 1) 8 4 5
 (add_spans (sweep 44 11 1) 8 2 2
 (add_spans (sweep 44 11 1) 8 1 1
 (start_point (sweep 44 11 1) 8 pass44_11_8)
 (start_point (sweep 44 11 1) 9 pass44_11_9))
 (add_spans (sweep 44 11 1) 10 1 1
 (start_point (sweep 44 11 1) 10 pass44_11_10)
 (start_point (sweep 44 11 1) 11 pass44_11_11)))
 (add_spans (sweep 44 11 1) 12 2 3
 (add_spans (sweep 44 11 1) 12 1 1
 (start_point (sweep 44 11 1) 12 pass44_11_12)
 (start_point (sweep 44 11 1) 13 pass44_11_13))
 (add_spans (sweep 44 11 1) 14 1 2
 (start_point (sweep 44 11 1) 14 pass44_11_14)
 (add_spans (sweep 44 11 1) 15 1 1
 (start_point (sweep 44 11 1) 15 pass44_11_15)
 (start_point (sweep 44 11 1) 16 pass44_11_16))))))
private theorem ready44_12 : Cover 44 12 := single (by decide +kernel)
private theorem ready44_13 : Cover 44 13 := single (by decide +kernel)
private theorem pass44_14_0 : sweep 44 14 1 0 = true := by decide +kernel
private theorem pass44_14_1 : sweep 44 14 1 1 = true := by decide +kernel
private theorem pass44_14_2 : sweep 44 14 1 2 = true := by decide +kernel
private theorem pass44_14_3 : sweep 44 14 1 3 = true := by decide +kernel
private theorem pass44_14_4 : sweep 44 14 1 4 = true := by decide +kernel
private theorem pass44_14_5 : sweep 44 14 1 5 = true := by decide +kernel
private theorem pass44_14_6 : sweep 44 14 1 6 = true := by decide +kernel
private theorem pass44_14_7 : sweep 44 14 1 7 = true := by decide +kernel
private theorem pass44_14_8 : sweep 44 14 1 8 = true := by decide +kernel
private theorem pass44_14_9 : sweep 44 14 1 9 = true := by decide +kernel
private theorem pass44_14_10 : sweep 44 14 1 10 = true := by decide +kernel
private theorem pass44_14_11 : sweep 44 14 1 11 = true := by decide +kernel
private theorem pass44_14_12 : sweep 44 14 1 12 = true := by decide +kernel
private theorem pass44_14_13 : sweep 44 14 1 13 = true := by decide +kernel
private theorem pass44_14_14 : sweep 44 14 1 14 = true := by decide +kernel
private theorem pass44_14_15 : sweep 44 14 1 15 = true := by decide +kernel
private theorem pass44_14_16 : sweep 44 14 1 16 = true := by decide +kernel
private theorem ready44_14 : Cover 44 14 :=
  Or.inr (add_spans (sweep 44 14 1) 0 8 9
 (add_spans (sweep 44 14 1) 0 4 4
 (add_spans (sweep 44 14 1) 0 2 2
 (add_spans (sweep 44 14 1) 0 1 1
 (start_point (sweep 44 14 1) 0 pass44_14_0)
 (start_point (sweep 44 14 1) 1 pass44_14_1))
 (add_spans (sweep 44 14 1) 2 1 1
 (start_point (sweep 44 14 1) 2 pass44_14_2)
 (start_point (sweep 44 14 1) 3 pass44_14_3)))
 (add_spans (sweep 44 14 1) 4 2 2
 (add_spans (sweep 44 14 1) 4 1 1
 (start_point (sweep 44 14 1) 4 pass44_14_4)
 (start_point (sweep 44 14 1) 5 pass44_14_5))
 (add_spans (sweep 44 14 1) 6 1 1
 (start_point (sweep 44 14 1) 6 pass44_14_6)
 (start_point (sweep 44 14 1) 7 pass44_14_7))))
 (add_spans (sweep 44 14 1) 8 4 5
 (add_spans (sweep 44 14 1) 8 2 2
 (add_spans (sweep 44 14 1) 8 1 1
 (start_point (sweep 44 14 1) 8 pass44_14_8)
 (start_point (sweep 44 14 1) 9 pass44_14_9))
 (add_spans (sweep 44 14 1) 10 1 1
 (start_point (sweep 44 14 1) 10 pass44_14_10)
 (start_point (sweep 44 14 1) 11 pass44_14_11)))
 (add_spans (sweep 44 14 1) 12 2 3
 (add_spans (sweep 44 14 1) 12 1 1
 (start_point (sweep 44 14 1) 12 pass44_14_12)
 (start_point (sweep 44 14 1) 13 pass44_14_13))
 (add_spans (sweep 44 14 1) 14 1 2
 (start_point (sweep 44 14 1) 14 pass44_14_14)
 (add_spans (sweep 44 14 1) 15 1 1
 (start_point (sweep 44 14 1) 15 pass44_14_15)
 (start_point (sweep 44 14 1) 16 pass44_14_16))))))
private theorem ready44_15 : Cover 44 15 := single (by decide +kernel)
private theorem ready44_16 : Cover 44 16 := single (by decide +kernel)
private theorem ready44_17 : Cover 44 17 := single (by decide +kernel)
private theorem ready44_18 : Cover 44 18 := single (by decide +kernel)
private theorem ready44_19 : Cover 44 19 := single (by decide +kernel)
private theorem ready44_20 : Cover 44 20 := single (by decide +kernel)
private theorem ready44_21 : Cover 44 21 := single (by decide +kernel)
private theorem pass44_22_0 : sweep 44 22 1 0 = true := by decide +kernel
private theorem pass44_22_1 : sweep 44 22 1 1 = true := by decide +kernel
private theorem pass44_22_2 : sweep 44 22 1 2 = true := by decide +kernel
private theorem pass44_22_3 : sweep 44 22 1 3 = true := by decide +kernel
private theorem pass44_22_4 : sweep 44 22 1 4 = true := by decide +kernel
private theorem pass44_22_5 : sweep 44 22 1 5 = true := by decide +kernel
private theorem pass44_22_6 : sweep 44 22 1 6 = true := by decide +kernel
private theorem pass44_22_7 : sweep 44 22 1 7 = true := by decide +kernel
private theorem pass44_22_8 : sweep 44 22 1 8 = true := by decide +kernel
private theorem pass44_22_9 : sweep 44 22 1 9 = true := by decide +kernel
private theorem pass44_22_10 : sweep 44 22 1 10 = true := by decide +kernel
private theorem pass44_22_11 : sweep 44 22 1 11 = true := by decide +kernel
private theorem pass44_22_12 : sweep 44 22 1 12 = true := by decide +kernel
private theorem pass44_22_13 : sweep 44 22 1 13 = true := by decide +kernel
private theorem pass44_22_14 : sweep 44 22 1 14 = true := by decide +kernel
private theorem pass44_22_15 : sweep 44 22 1 15 = true := by decide +kernel
private theorem pass44_22_16 : sweep 44 22 1 16 = true := by decide +kernel
private theorem ready44_22 : Cover 44 22 :=
  Or.inr (add_spans (sweep 44 22 1) 0 8 9
 (add_spans (sweep 44 22 1) 0 4 4
 (add_spans (sweep 44 22 1) 0 2 2
 (add_spans (sweep 44 22 1) 0 1 1
 (start_point (sweep 44 22 1) 0 pass44_22_0)
 (start_point (sweep 44 22 1) 1 pass44_22_1))
 (add_spans (sweep 44 22 1) 2 1 1
 (start_point (sweep 44 22 1) 2 pass44_22_2)
 (start_point (sweep 44 22 1) 3 pass44_22_3)))
 (add_spans (sweep 44 22 1) 4 2 2
 (add_spans (sweep 44 22 1) 4 1 1
 (start_point (sweep 44 22 1) 4 pass44_22_4)
 (start_point (sweep 44 22 1) 5 pass44_22_5))
 (add_spans (sweep 44 22 1) 6 1 1
 (start_point (sweep 44 22 1) 6 pass44_22_6)
 (start_point (sweep 44 22 1) 7 pass44_22_7))))
 (add_spans (sweep 44 22 1) 8 4 5
 (add_spans (sweep 44 22 1) 8 2 2
 (add_spans (sweep 44 22 1) 8 1 1
 (start_point (sweep 44 22 1) 8 pass44_22_8)
 (start_point (sweep 44 22 1) 9 pass44_22_9))
 (add_spans (sweep 44 22 1) 10 1 1
 (start_point (sweep 44 22 1) 10 pass44_22_10)
 (start_point (sweep 44 22 1) 11 pass44_22_11)))
 (add_spans (sweep 44 22 1) 12 2 3
 (add_spans (sweep 44 22 1) 12 1 1
 (start_point (sweep 44 22 1) 12 pass44_22_12)
 (start_point (sweep 44 22 1) 13 pass44_22_13))
 (add_spans (sweep 44 22 1) 14 1 2
 (start_point (sweep 44 22 1) 14 pass44_22_14)
 (add_spans (sweep 44 22 1) 15 1 1
 (start_point (sweep 44 22 1) 15 pass44_22_15)
 (start_point (sweep 44 22 1) 16 pass44_22_16))))))
private theorem ready44_23 : Cover 44 23 := single (by decide +kernel)
private theorem ready44_24 : Cover 44 24 := single (by decide +kernel)
private theorem pass44_25_0 : sweep 44 25 1 0 = true := by decide +kernel
private theorem pass44_25_1 : sweep 44 25 1 1 = true := by decide +kernel
private theorem pass44_25_2 : sweep 44 25 1 2 = true := by decide +kernel
private theorem pass44_25_3 : sweep 44 25 1 3 = true := by decide +kernel
private theorem pass44_25_4 : sweep 44 25 1 4 = true := by decide +kernel
private theorem pass44_25_5 : sweep 44 25 1 5 = true := by decide +kernel
private theorem pass44_25_6 : sweep 44 25 1 6 = true := by decide +kernel
private theorem pass44_25_7 : sweep 44 25 1 7 = true := by decide +kernel
private theorem pass44_25_8 : sweep 44 25 1 8 = true := by decide +kernel
private theorem pass44_25_9 : sweep 44 25 1 9 = true := by decide +kernel
private theorem pass44_25_10 : sweep 44 25 1 10 = true := by decide +kernel
private theorem pass44_25_11 : sweep 44 25 1 11 = true := by decide +kernel
private theorem pass44_25_12 : sweep 44 25 1 12 = true := by decide +kernel
private theorem pass44_25_13 : sweep 44 25 1 13 = true := by decide +kernel
private theorem pass44_25_14 : sweep 44 25 1 14 = true := by decide +kernel
private theorem pass44_25_15 : sweep 44 25 1 15 = true := by decide +kernel
private theorem pass44_25_16 : sweep 44 25 1 16 = true := by decide +kernel
private theorem ready44_25 : Cover 44 25 :=
  Or.inr (add_spans (sweep 44 25 1) 0 8 9
 (add_spans (sweep 44 25 1) 0 4 4
 (add_spans (sweep 44 25 1) 0 2 2
 (add_spans (sweep 44 25 1) 0 1 1
 (start_point (sweep 44 25 1) 0 pass44_25_0)
 (start_point (sweep 44 25 1) 1 pass44_25_1))
 (add_spans (sweep 44 25 1) 2 1 1
 (start_point (sweep 44 25 1) 2 pass44_25_2)
 (start_point (sweep 44 25 1) 3 pass44_25_3)))
 (add_spans (sweep 44 25 1) 4 2 2
 (add_spans (sweep 44 25 1) 4 1 1
 (start_point (sweep 44 25 1) 4 pass44_25_4)
 (start_point (sweep 44 25 1) 5 pass44_25_5))
 (add_spans (sweep 44 25 1) 6 1 1
 (start_point (sweep 44 25 1) 6 pass44_25_6)
 (start_point (sweep 44 25 1) 7 pass44_25_7))))
 (add_spans (sweep 44 25 1) 8 4 5
 (add_spans (sweep 44 25 1) 8 2 2
 (add_spans (sweep 44 25 1) 8 1 1
 (start_point (sweep 44 25 1) 8 pass44_25_8)
 (start_point (sweep 44 25 1) 9 pass44_25_9))
 (add_spans (sweep 44 25 1) 10 1 1
 (start_point (sweep 44 25 1) 10 pass44_25_10)
 (start_point (sweep 44 25 1) 11 pass44_25_11)))
 (add_spans (sweep 44 25 1) 12 2 3
 (add_spans (sweep 44 25 1) 12 1 1
 (start_point (sweep 44 25 1) 12 pass44_25_12)
 (start_point (sweep 44 25 1) 13 pass44_25_13))
 (add_spans (sweep 44 25 1) 14 1 2
 (start_point (sweep 44 25 1) 14 pass44_25_14)
 (add_spans (sweep 44 25 1) 15 1 1
 (start_point (sweep 44 25 1) 15 pass44_25_15)
 (start_point (sweep 44 25 1) 16 pass44_25_16))))))
private theorem ready44_26 : Cover 44 26 := single (by decide +kernel)
private theorem ready44_27 : Cover 44 27 := single (by decide +kernel)
private theorem ready44_28 : Cover 44 28 := single (by decide +kernel)
private theorem ready44_29 : Cover 44 29 := single (by decide +kernel)
private theorem ready44_30 : Cover 44 30 := single (by decide +kernel)
private theorem ready44_31 : Cover 44 31 := single (by decide +kernel)
theorem keySet44 : AllKeys 44 := by
  intro v hv
  interval_cases v
  · exact ready44_0
  · exact ready44_1
  · exact ready44_2
  · exact ready44_3
  · exact ready44_4
  · exact ready44_5
  · exact ready44_6
  · exact ready44_7
  · exact ready44_8
  · exact ready44_9
  · exact ready44_10
  · exact ready44_11
  · exact ready44_12
  · exact ready44_13
  · exact ready44_14
  · exact ready44_15
  · exact ready44_16
  · exact ready44_17
  · exact ready44_18
  · exact ready44_19
  · exact ready44_20
  · exact ready44_21
  · exact ready44_22
  · exact ready44_23
  · exact ready44_24
  · exact ready44_25
  · exact ready44_26
  · exact ready44_27
  · exact ready44_28
  · exact ready44_29
  · exact ready44_30
  · exact ready44_31
#print axioms keySet44

end SparsePowers.FrontJoin.Triangle.Direct
