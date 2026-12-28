import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem pass48_0_0 : sweep 48 0 1 0 = true := by decide +kernel
private theorem pass48_0_1 : sweep 48 0 1 1 = true := by decide +kernel
private theorem pass48_0_2 : sweep 48 0 1 2 = true := by decide +kernel
private theorem pass48_0_3 : sweep 48 0 1 3 = true := by decide +kernel
private theorem pass48_0_4 : sweep 48 0 1 4 = true := by decide +kernel
private theorem pass48_0_5 : sweep 48 0 1 5 = true := by decide +kernel
private theorem pass48_0_6 : sweep 48 0 1 6 = true := by decide +kernel
private theorem pass48_0_7 : sweep 48 0 1 7 = true := by decide +kernel
private theorem pass48_0_8 : sweep 48 0 1 8 = true := by decide +kernel
private theorem pass48_0_9 : sweep 48 0 1 9 = true := by decide +kernel
private theorem pass48_0_10 : sweep 48 0 1 10 = true := by decide +kernel
private theorem pass48_0_11 : sweep 48 0 1 11 = true := by decide +kernel
private theorem pass48_0_12 : sweep 48 0 1 12 = true := by decide +kernel
private theorem pass48_0_13 : sweep 48 0 1 13 = true := by decide +kernel
private theorem pass48_0_14 : sweep 48 0 1 14 = true := by decide +kernel
private theorem pass48_0_15 : sweep 48 0 1 15 = true := by decide +kernel
private theorem pass48_0_16 : sweep 48 0 1 16 = true := by decide +kernel
private theorem ready48_0 : Cover 48 0 :=
  Or.inr (add_spans (sweep 48 0 1) 0 8 9
 (add_spans (sweep 48 0 1) 0 4 4
 (add_spans (sweep 48 0 1) 0 2 2
 (add_spans (sweep 48 0 1) 0 1 1
 (start_point (sweep 48 0 1) 0 pass48_0_0)
 (start_point (sweep 48 0 1) 1 pass48_0_1))
 (add_spans (sweep 48 0 1) 2 1 1
 (start_point (sweep 48 0 1) 2 pass48_0_2)
 (start_point (sweep 48 0 1) 3 pass48_0_3)))
 (add_spans (sweep 48 0 1) 4 2 2
 (add_spans (sweep 48 0 1) 4 1 1
 (start_point (sweep 48 0 1) 4 pass48_0_4)
 (start_point (sweep 48 0 1) 5 pass48_0_5))
 (add_spans (sweep 48 0 1) 6 1 1
 (start_point (sweep 48 0 1) 6 pass48_0_6)
 (start_point (sweep 48 0 1) 7 pass48_0_7))))
 (add_spans (sweep 48 0 1) 8 4 5
 (add_spans (sweep 48 0 1) 8 2 2
 (add_spans (sweep 48 0 1) 8 1 1
 (start_point (sweep 48 0 1) 8 pass48_0_8)
 (start_point (sweep 48 0 1) 9 pass48_0_9))
 (add_spans (sweep 48 0 1) 10 1 1
 (start_point (sweep 48 0 1) 10 pass48_0_10)
 (start_point (sweep 48 0 1) 11 pass48_0_11)))
 (add_spans (sweep 48 0 1) 12 2 3
 (add_spans (sweep 48 0 1) 12 1 1
 (start_point (sweep 48 0 1) 12 pass48_0_12)
 (start_point (sweep 48 0 1) 13 pass48_0_13))
 (add_spans (sweep 48 0 1) 14 1 2
 (start_point (sweep 48 0 1) 14 pass48_0_14)
 (add_spans (sweep 48 0 1) 15 1 1
 (start_point (sweep 48 0 1) 15 pass48_0_15)
 (start_point (sweep 48 0 1) 16 pass48_0_16))))))
private theorem ready48_1 : Cover 48 1 := single (by decide +kernel)
private theorem ready48_2 : Cover 48 2 := single (by decide +kernel)
private theorem ready48_3 : Cover 48 3 := single (by decide +kernel)
private theorem ready48_4 : Cover 48 4 := single (by decide +kernel)
private theorem ready48_5 : Cover 48 5 := single (by decide +kernel)
private theorem ready48_6 : Cover 48 6 := single (by decide +kernel)
private theorem ready48_7 : Cover 48 7 := single (by decide +kernel)
private theorem ready48_8 : Cover 48 8 := single (by decide +kernel)
private theorem ready48_9 : Cover 48 9 := single (by decide +kernel)
private theorem ready48_10 : Cover 48 10 := single (by decide +kernel)
private theorem pass48_11_0 : sweep 48 11 1 0 = true := by decide +kernel
private theorem pass48_11_1 : sweep 48 11 1 1 = true := by decide +kernel
private theorem pass48_11_2 : sweep 48 11 1 2 = true := by decide +kernel
private theorem pass48_11_3 : sweep 48 11 1 3 = true := by decide +kernel
private theorem pass48_11_4 : sweep 48 11 1 4 = true := by decide +kernel
private theorem pass48_11_5 : sweep 48 11 1 5 = true := by decide +kernel
private theorem pass48_11_6 : sweep 48 11 1 6 = true := by decide +kernel
private theorem pass48_11_7 : sweep 48 11 1 7 = true := by decide +kernel
private theorem pass48_11_8 : sweep 48 11 1 8 = true := by decide +kernel
private theorem pass48_11_9 : sweep 48 11 1 9 = true := by decide +kernel
private theorem pass48_11_10 : sweep 48 11 1 10 = true := by decide +kernel
private theorem pass48_11_11 : sweep 48 11 1 11 = true := by decide +kernel
private theorem pass48_11_12 : sweep 48 11 1 12 = true := by decide +kernel
private theorem pass48_11_13 : sweep 48 11 1 13 = true := by decide +kernel
private theorem pass48_11_14 : sweep 48 11 1 14 = true := by decide +kernel
private theorem pass48_11_15 : sweep 48 11 1 15 = true := by decide +kernel
private theorem pass48_11_16 : sweep 48 11 1 16 = true := by decide +kernel
private theorem ready48_11 : Cover 48 11 :=
  Or.inr (add_spans (sweep 48 11 1) 0 8 9
 (add_spans (sweep 48 11 1) 0 4 4
 (add_spans (sweep 48 11 1) 0 2 2
 (add_spans (sweep 48 11 1) 0 1 1
 (start_point (sweep 48 11 1) 0 pass48_11_0)
 (start_point (sweep 48 11 1) 1 pass48_11_1))
 (add_spans (sweep 48 11 1) 2 1 1
 (start_point (sweep 48 11 1) 2 pass48_11_2)
 (start_point (sweep 48 11 1) 3 pass48_11_3)))
 (add_spans (sweep 48 11 1) 4 2 2
 (add_spans (sweep 48 11 1) 4 1 1
 (start_point (sweep 48 11 1) 4 pass48_11_4)
 (start_point (sweep 48 11 1) 5 pass48_11_5))
 (add_spans (sweep 48 11 1) 6 1 1
 (start_point (sweep 48 11 1) 6 pass48_11_6)
 (start_point (sweep 48 11 1) 7 pass48_11_7))))
 (add_spans (sweep 48 11 1) 8 4 5
 (add_spans (sweep 48 11 1) 8 2 2
 (add_spans (sweep 48 11 1) 8 1 1
 (start_point (sweep 48 11 1) 8 pass48_11_8)
 (start_point (sweep 48 11 1) 9 pass48_11_9))
 (add_spans (sweep 48 11 1) 10 1 1
 (start_point (sweep 48 11 1) 10 pass48_11_10)
 (start_point (sweep 48 11 1) 11 pass48_11_11)))
 (add_spans (sweep 48 11 1) 12 2 3
 (add_spans (sweep 48 11 1) 12 1 1
 (start_point (sweep 48 11 1) 12 pass48_11_12)
 (start_point (sweep 48 11 1) 13 pass48_11_13))
 (add_spans (sweep 48 11 1) 14 1 2
 (start_point (sweep 48 11 1) 14 pass48_11_14)
 (add_spans (sweep 48 11 1) 15 1 1
 (start_point (sweep 48 11 1) 15 pass48_11_15)
 (start_point (sweep 48 11 1) 16 pass48_11_16))))))
private theorem ready48_12 : Cover 48 12 := single (by decide +kernel)
private theorem ready48_13 : Cover 48 13 := single (by decide +kernel)
private theorem ready48_14 : Cover 48 14 := single (by decide +kernel)
private theorem ready48_15 : Cover 48 15 := single (by decide +kernel)
private theorem pass48_16_0 : sweep 48 16 1 0 = true := by decide +kernel
private theorem pass48_16_1 : sweep 48 16 1 1 = true := by decide +kernel
private theorem pass48_16_2 : sweep 48 16 1 2 = true := by decide +kernel
private theorem pass48_16_3 : sweep 48 16 1 3 = true := by decide +kernel
private theorem pass48_16_4 : sweep 48 16 1 4 = true := by decide +kernel
private theorem pass48_16_5 : sweep 48 16 1 5 = true := by decide +kernel
private theorem pass48_16_6 : sweep 48 16 1 6 = true := by decide +kernel
private theorem pass48_16_7 : sweep 48 16 1 7 = true := by decide +kernel
private theorem pass48_16_8 : sweep 48 16 1 8 = true := by decide +kernel
private theorem pass48_16_9 : sweep 48 16 1 9 = true := by decide +kernel
private theorem pass48_16_10 : sweep 48 16 1 10 = true := by decide +kernel
private theorem pass48_16_11 : sweep 48 16 1 11 = true := by decide +kernel
private theorem pass48_16_12 : sweep 48 16 1 12 = true := by decide +kernel
private theorem pass48_16_13 : sweep 48 16 1 13 = true := by decide +kernel
private theorem pass48_16_14 : sweep 48 16 1 14 = true := by decide +kernel
private theorem pass48_16_15 : sweep 48 16 1 15 = true := by decide +kernel
private theorem pass48_16_16 : sweep 48 16 1 16 = true := by decide +kernel
private theorem ready48_16 : Cover 48 16 :=
  Or.inr (add_spans (sweep 48 16 1) 0 8 9
 (add_spans (sweep 48 16 1) 0 4 4
 (add_spans (sweep 48 16 1) 0 2 2
 (add_spans (sweep 48 16 1) 0 1 1
 (start_point (sweep 48 16 1) 0 pass48_16_0)
 (start_point (sweep 48 16 1) 1 pass48_16_1))
 (add_spans (sweep 48 16 1) 2 1 1
 (start_point (sweep 48 16 1) 2 pass48_16_2)
 (start_point (sweep 48 16 1) 3 pass48_16_3)))
 (add_spans (sweep 48 16 1) 4 2 2
 (add_spans (sweep 48 16 1) 4 1 1
 (start_point (sweep 48 16 1) 4 pass48_16_4)
 (start_point (sweep 48 16 1) 5 pass48_16_5))
 (add_spans (sweep 48 16 1) 6 1 1
 (start_point (sweep 48 16 1) 6 pass48_16_6)
 (start_point (sweep 48 16 1) 7 pass48_16_7))))
 (add_spans (sweep 48 16 1) 8 4 5
 (add_spans (sweep 48 16 1) 8 2 2
 (add_spans (sweep 48 16 1) 8 1 1
 (start_point (sweep 48 16 1) 8 pass48_16_8)
 (start_point (sweep 48 16 1) 9 pass48_16_9))
 (add_spans (sweep 48 16 1) 10 1 1
 (start_point (sweep 48 16 1) 10 pass48_16_10)
 (start_point (sweep 48 16 1) 11 pass48_16_11)))
 (add_spans (sweep 48 16 1) 12 2 3
 (add_spans (sweep 48 16 1) 12 1 1
 (start_point (sweep 48 16 1) 12 pass48_16_12)
 (start_point (sweep 48 16 1) 13 pass48_16_13))
 (add_spans (sweep 48 16 1) 14 1 2
 (start_point (sweep 48 16 1) 14 pass48_16_14)
 (add_spans (sweep 48 16 1) 15 1 1
 (start_point (sweep 48 16 1) 15 pass48_16_15)
 (start_point (sweep 48 16 1) 16 pass48_16_16))))))
private theorem ready48_17 : Cover 48 17 := single (by decide +kernel)
private theorem ready48_18 : Cover 48 18 := single (by decide +kernel)
private theorem pass48_19_0 : sweep 48 19 1 0 = true := by decide +kernel
private theorem pass48_19_1 : sweep 48 19 1 1 = true := by decide +kernel
private theorem pass48_19_2 : sweep 48 19 1 2 = true := by decide +kernel
private theorem pass48_19_3 : sweep 48 19 1 3 = true := by decide +kernel
private theorem pass48_19_4 : sweep 48 19 1 4 = true := by decide +kernel
private theorem pass48_19_5 : sweep 48 19 1 5 = true := by decide +kernel
private theorem pass48_19_6 : sweep 48 19 1 6 = true := by decide +kernel
private theorem pass48_19_7 : sweep 48 19 1 7 = true := by decide +kernel
private theorem pass48_19_8 : sweep 48 19 1 8 = true := by decide +kernel
private theorem pass48_19_9 : sweep 48 19 1 9 = true := by decide +kernel
private theorem pass48_19_10 : sweep 48 19 1 10 = true := by decide +kernel
private theorem pass48_19_11 : sweep 48 19 1 11 = true := by decide +kernel
private theorem pass48_19_12 : sweep 48 19 1 12 = true := by decide +kernel
private theorem pass48_19_13 : sweep 48 19 1 13 = true := by decide +kernel
private theorem pass48_19_14 : sweep 48 19 1 14 = true := by decide +kernel
private theorem pass48_19_15 : sweep 48 19 1 15 = true := by decide +kernel
private theorem pass48_19_16 : sweep 48 19 1 16 = true := by decide +kernel
private theorem ready48_19 : Cover 48 19 :=
  Or.inr (add_spans (sweep 48 19 1) 0 8 9
 (add_spans (sweep 48 19 1) 0 4 4
 (add_spans (sweep 48 19 1) 0 2 2
 (add_spans (sweep 48 19 1) 0 1 1
 (start_point (sweep 48 19 1) 0 pass48_19_0)
 (start_point (sweep 48 19 1) 1 pass48_19_1))
 (add_spans (sweep 48 19 1) 2 1 1
 (start_point (sweep 48 19 1) 2 pass48_19_2)
 (start_point (sweep 48 19 1) 3 pass48_19_3)))
 (add_spans (sweep 48 19 1) 4 2 2
 (add_spans (sweep 48 19 1) 4 1 1
 (start_point (sweep 48 19 1) 4 pass48_19_4)
 (start_point (sweep 48 19 1) 5 pass48_19_5))
 (add_spans (sweep 48 19 1) 6 1 1
 (start_point (sweep 48 19 1) 6 pass48_19_6)
 (start_point (sweep 48 19 1) 7 pass48_19_7))))
 (add_spans (sweep 48 19 1) 8 4 5
 (add_spans (sweep 48 19 1) 8 2 2
 (add_spans (sweep 48 19 1) 8 1 1
 (start_point (sweep 48 19 1) 8 pass48_19_8)
 (start_point (sweep 48 19 1) 9 pass48_19_9))
 (add_spans (sweep 48 19 1) 10 1 1
 (start_point (sweep 48 19 1) 10 pass48_19_10)
 (start_point (sweep 48 19 1) 11 pass48_19_11)))
 (add_spans (sweep 48 19 1) 12 2 3
 (add_spans (sweep 48 19 1) 12 1 1
 (start_point (sweep 48 19 1) 12 pass48_19_12)
 (start_point (sweep 48 19 1) 13 pass48_19_13))
 (add_spans (sweep 48 19 1) 14 1 2
 (start_point (sweep 48 19 1) 14 pass48_19_14)
 (add_spans (sweep 48 19 1) 15 1 1
 (start_point (sweep 48 19 1) 15 pass48_19_15)
 (start_point (sweep 48 19 1) 16 pass48_19_16))))))
private theorem ready48_20 : Cover 48 20 := single (by decide +kernel)
private theorem ready48_21 : Cover 48 21 := single (by decide +kernel)
private theorem ready48_22 : Cover 48 22 := single (by decide +kernel)
private theorem ready48_23 : Cover 48 23 := single (by decide +kernel)
private theorem pass48_24_0 : sweep 48 24 1 0 = true := by decide +kernel
private theorem pass48_24_1 : sweep 48 24 1 1 = true := by decide +kernel
private theorem pass48_24_2 : sweep 48 24 1 2 = true := by decide +kernel
private theorem pass48_24_3 : sweep 48 24 1 3 = true := by decide +kernel
private theorem pass48_24_4 : sweep 48 24 1 4 = true := by decide +kernel
private theorem pass48_24_5 : sweep 48 24 1 5 = true := by decide +kernel
private theorem pass48_24_6 : sweep 48 24 1 6 = true := by decide +kernel
private theorem pass48_24_7 : sweep 48 24 1 7 = true := by decide +kernel
private theorem pass48_24_8 : sweep 48 24 1 8 = true := by decide +kernel
private theorem pass48_24_9 : sweep 48 24 1 9 = true := by decide +kernel
private theorem pass48_24_10 : sweep 48 24 1 10 = true := by decide +kernel
private theorem pass48_24_11 : sweep 48 24 1 11 = true := by decide +kernel
private theorem pass48_24_12 : sweep 48 24 1 12 = true := by decide +kernel
private theorem pass48_24_13 : sweep 48 24 1 13 = true := by decide +kernel
private theorem pass48_24_14 : sweep 48 24 1 14 = true := by decide +kernel
private theorem pass48_24_15 : sweep 48 24 1 15 = true := by decide +kernel
private theorem pass48_24_16 : sweep 48 24 1 16 = true := by decide +kernel
private theorem ready48_24 : Cover 48 24 :=
  Or.inr (add_spans (sweep 48 24 1) 0 8 9
 (add_spans (sweep 48 24 1) 0 4 4
 (add_spans (sweep 48 24 1) 0 2 2
 (add_spans (sweep 48 24 1) 0 1 1
 (start_point (sweep 48 24 1) 0 pass48_24_0)
 (start_point (sweep 48 24 1) 1 pass48_24_1))
 (add_spans (sweep 48 24 1) 2 1 1
 (start_point (sweep 48 24 1) 2 pass48_24_2)
 (start_point (sweep 48 24 1) 3 pass48_24_3)))
 (add_spans (sweep 48 24 1) 4 2 2
 (add_spans (sweep 48 24 1) 4 1 1
 (start_point (sweep 48 24 1) 4 pass48_24_4)
 (start_point (sweep 48 24 1) 5 pass48_24_5))
 (add_spans (sweep 48 24 1) 6 1 1
 (start_point (sweep 48 24 1) 6 pass48_24_6)
 (start_point (sweep 48 24 1) 7 pass48_24_7))))
 (add_spans (sweep 48 24 1) 8 4 5
 (add_spans (sweep 48 24 1) 8 2 2
 (add_spans (sweep 48 24 1) 8 1 1
 (start_point (sweep 48 24 1) 8 pass48_24_8)
 (start_point (sweep 48 24 1) 9 pass48_24_9))
 (add_spans (sweep 48 24 1) 10 1 1
 (start_point (sweep 48 24 1) 10 pass48_24_10)
 (start_point (sweep 48 24 1) 11 pass48_24_11)))
 (add_spans (sweep 48 24 1) 12 2 3
 (add_spans (sweep 48 24 1) 12 1 1
 (start_point (sweep 48 24 1) 12 pass48_24_12)
 (start_point (sweep 48 24 1) 13 pass48_24_13))
 (add_spans (sweep 48 24 1) 14 1 2
 (start_point (sweep 48 24 1) 14 pass48_24_14)
 (add_spans (sweep 48 24 1) 15 1 1
 (start_point (sweep 48 24 1) 15 pass48_24_15)
 (start_point (sweep 48 24 1) 16 pass48_24_16))))))
private theorem ready48_25 : Cover 48 25 := single (by decide +kernel)
private theorem ready48_26 : Cover 48 26 := single (by decide +kernel)
private theorem pass48_27_0 : sweep 48 27 1 0 = true := by decide +kernel
private theorem pass48_27_1 : sweep 48 27 1 1 = true := by decide +kernel
private theorem pass48_27_2 : sweep 48 27 1 2 = true := by decide +kernel
private theorem pass48_27_3 : sweep 48 27 1 3 = true := by decide +kernel
private theorem pass48_27_4 : sweep 48 27 1 4 = true := by decide +kernel
private theorem pass48_27_5 : sweep 48 27 1 5 = true := by decide +kernel
private theorem pass48_27_6 : sweep 48 27 1 6 = true := by decide +kernel
private theorem pass48_27_7 : sweep 48 27 1 7 = true := by decide +kernel
private theorem pass48_27_8 : sweep 48 27 1 8 = true := by decide +kernel
private theorem pass48_27_9 : sweep 48 27 1 9 = true := by decide +kernel
private theorem pass48_27_10 : sweep 48 27 1 10 = true := by decide +kernel
private theorem pass48_27_11 : sweep 48 27 1 11 = true := by decide +kernel
private theorem pass48_27_12 : sweep 48 27 1 12 = true := by decide +kernel
private theorem pass48_27_13 : sweep 48 27 1 13 = true := by decide +kernel
private theorem pass48_27_14 : sweep 48 27 1 14 = true := by decide +kernel
private theorem pass48_27_15 : sweep 48 27 1 15 = true := by decide +kernel
private theorem pass48_27_16 : sweep 48 27 1 16 = true := by decide +kernel
private theorem ready48_27 : Cover 48 27 :=
  Or.inr (add_spans (sweep 48 27 1) 0 8 9
 (add_spans (sweep 48 27 1) 0 4 4
 (add_spans (sweep 48 27 1) 0 2 2
 (add_spans (sweep 48 27 1) 0 1 1
 (start_point (sweep 48 27 1) 0 pass48_27_0)
 (start_point (sweep 48 27 1) 1 pass48_27_1))
 (add_spans (sweep 48 27 1) 2 1 1
 (start_point (sweep 48 27 1) 2 pass48_27_2)
 (start_point (sweep 48 27 1) 3 pass48_27_3)))
 (add_spans (sweep 48 27 1) 4 2 2
 (add_spans (sweep 48 27 1) 4 1 1
 (start_point (sweep 48 27 1) 4 pass48_27_4)
 (start_point (sweep 48 27 1) 5 pass48_27_5))
 (add_spans (sweep 48 27 1) 6 1 1
 (start_point (sweep 48 27 1) 6 pass48_27_6)
 (start_point (sweep 48 27 1) 7 pass48_27_7))))
 (add_spans (sweep 48 27 1) 8 4 5
 (add_spans (sweep 48 27 1) 8 2 2
 (add_spans (sweep 48 27 1) 8 1 1
 (start_point (sweep 48 27 1) 8 pass48_27_8)
 (start_point (sweep 48 27 1) 9 pass48_27_9))
 (add_spans (sweep 48 27 1) 10 1 1
 (start_point (sweep 48 27 1) 10 pass48_27_10)
 (start_point (sweep 48 27 1) 11 pass48_27_11)))
 (add_spans (sweep 48 27 1) 12 2 3
 (add_spans (sweep 48 27 1) 12 1 1
 (start_point (sweep 48 27 1) 12 pass48_27_12)
 (start_point (sweep 48 27 1) 13 pass48_27_13))
 (add_spans (sweep 48 27 1) 14 1 2
 (start_point (sweep 48 27 1) 14 pass48_27_14)
 (add_spans (sweep 48 27 1) 15 1 1
 (start_point (sweep 48 27 1) 15 pass48_27_15)
 (start_point (sweep 48 27 1) 16 pass48_27_16))))))
private theorem ready48_28 : Cover 48 28 := single (by decide +kernel)
private theorem ready48_29 : Cover 48 29 := single (by decide +kernel)
private theorem ready48_30 : Cover 48 30 := single (by decide +kernel)
private theorem ready48_31 : Cover 48 31 := single (by decide +kernel)
theorem keySet48 : AllKeys 48 := by
  intro v hv
  interval_cases v
  · exact ready48_0
  · exact ready48_1
  · exact ready48_2
  · exact ready48_3
  · exact ready48_4
  · exact ready48_5
  · exact ready48_6
  · exact ready48_7
  · exact ready48_8
  · exact ready48_9
  · exact ready48_10
  · exact ready48_11
  · exact ready48_12
  · exact ready48_13
  · exact ready48_14
  · exact ready48_15
  · exact ready48_16
  · exact ready48_17
  · exact ready48_18
  · exact ready48_19
  · exact ready48_20
  · exact ready48_21
  · exact ready48_22
  · exact ready48_23
  · exact ready48_24
  · exact ready48_25
  · exact ready48_26
  · exact ready48_27
  · exact ready48_28
  · exact ready48_29
  · exact ready48_30
  · exact ready48_31
#print axioms keySet48

end SparsePowers.FrontJoin.Triangle.Direct
