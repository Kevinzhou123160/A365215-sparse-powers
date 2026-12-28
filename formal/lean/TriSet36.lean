import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready36_0 : Cover 36 0 := single (by decide +kernel)
private theorem ready36_1 : Cover 36 1 := single (by decide +kernel)
private theorem ready36_2 : Cover 36 2 := single (by decide +kernel)
private theorem ready36_3 : Cover 36 3 := single (by decide +kernel)
private theorem ready36_4 : Cover 36 4 := single (by decide +kernel)
private theorem ready36_5 : Cover 36 5 := single (by decide +kernel)
private theorem ready36_6 : Cover 36 6 := single (by decide +kernel)
private theorem ready36_7 : Cover 36 7 := single (by decide +kernel)
private theorem ready36_8 : Cover 36 8 := single (by decide +kernel)
private theorem ready36_9 : Cover 36 9 := single (by decide +kernel)
private theorem ready36_10 : Cover 36 10 := single (by decide +kernel)
private theorem ready36_11 : Cover 36 11 := single (by decide +kernel)
private theorem ready36_12 : Cover 36 12 := single (by decide +kernel)
private theorem ready36_13 : Cover 36 13 := single (by decide +kernel)
private theorem pass36_14_0 : sweep 36 14 1 0 = true := by decide +kernel
private theorem pass36_14_1 : sweep 36 14 1 1 = true := by decide +kernel
private theorem pass36_14_2 : sweep 36 14 1 2 = true := by decide +kernel
private theorem pass36_14_3 : sweep 36 14 1 3 = true := by decide +kernel
private theorem pass36_14_4 : sweep 36 14 1 4 = true := by decide +kernel
private theorem pass36_14_5 : sweep 36 14 1 5 = true := by decide +kernel
private theorem pass36_14_6 : sweep 36 14 1 6 = true := by decide +kernel
private theorem pass36_14_7 : sweep 36 14 1 7 = true := by decide +kernel
private theorem pass36_14_8 : sweep 36 14 1 8 = true := by decide +kernel
private theorem pass36_14_9 : sweep 36 14 1 9 = true := by decide +kernel
private theorem pass36_14_10 : sweep 36 14 1 10 = true := by decide +kernel
private theorem pass36_14_11 : sweep 36 14 1 11 = true := by decide +kernel
private theorem pass36_14_12 : sweep 36 14 1 12 = true := by decide +kernel
private theorem pass36_14_13 : sweep 36 14 1 13 = true := by decide +kernel
private theorem pass36_14_14 : sweep 36 14 1 14 = true := by decide +kernel
private theorem pass36_14_15 : sweep 36 14 1 15 = true := by decide +kernel
private theorem pass36_14_16 : sweep 36 14 1 16 = true := by decide +kernel
private theorem ready36_14 : Cover 36 14 :=
  Or.inr (add_spans (sweep 36 14 1) 0 8 9
 (add_spans (sweep 36 14 1) 0 4 4
 (add_spans (sweep 36 14 1) 0 2 2
 (add_spans (sweep 36 14 1) 0 1 1
 (start_point (sweep 36 14 1) 0 pass36_14_0)
 (start_point (sweep 36 14 1) 1 pass36_14_1))
 (add_spans (sweep 36 14 1) 2 1 1
 (start_point (sweep 36 14 1) 2 pass36_14_2)
 (start_point (sweep 36 14 1) 3 pass36_14_3)))
 (add_spans (sweep 36 14 1) 4 2 2
 (add_spans (sweep 36 14 1) 4 1 1
 (start_point (sweep 36 14 1) 4 pass36_14_4)
 (start_point (sweep 36 14 1) 5 pass36_14_5))
 (add_spans (sweep 36 14 1) 6 1 1
 (start_point (sweep 36 14 1) 6 pass36_14_6)
 (start_point (sweep 36 14 1) 7 pass36_14_7))))
 (add_spans (sweep 36 14 1) 8 4 5
 (add_spans (sweep 36 14 1) 8 2 2
 (add_spans (sweep 36 14 1) 8 1 1
 (start_point (sweep 36 14 1) 8 pass36_14_8)
 (start_point (sweep 36 14 1) 9 pass36_14_9))
 (add_spans (sweep 36 14 1) 10 1 1
 (start_point (sweep 36 14 1) 10 pass36_14_10)
 (start_point (sweep 36 14 1) 11 pass36_14_11)))
 (add_spans (sweep 36 14 1) 12 2 3
 (add_spans (sweep 36 14 1) 12 1 1
 (start_point (sweep 36 14 1) 12 pass36_14_12)
 (start_point (sweep 36 14 1) 13 pass36_14_13))
 (add_spans (sweep 36 14 1) 14 1 2
 (start_point (sweep 36 14 1) 14 pass36_14_14)
 (add_spans (sweep 36 14 1) 15 1 1
 (start_point (sweep 36 14 1) 15 pass36_14_15)
 (start_point (sweep 36 14 1) 16 pass36_14_16))))))
private theorem ready36_15 : Cover 36 15 := single (by decide +kernel)
private theorem ready36_16 : Cover 36 16 := single (by decide +kernel)
private theorem ready36_17 : Cover 36 17 := single (by decide +kernel)
private theorem ready36_18 : Cover 36 18 := single (by decide +kernel)
private theorem ready36_19 : Cover 36 19 := single (by decide +kernel)
private theorem ready36_20 : Cover 36 20 := single (by decide +kernel)
private theorem ready36_21 : Cover 36 21 := single (by decide +kernel)
private theorem ready36_22 : Cover 36 22 := single (by decide +kernel)
private theorem ready36_23 : Cover 36 23 := single (by decide +kernel)
private theorem ready36_24 : Cover 36 24 := single (by decide +kernel)
private theorem pass36_25_0 : sweep 36 25 1 0 = true := by decide +kernel
private theorem pass36_25_1 : sweep 36 25 1 1 = true := by decide +kernel
private theorem pass36_25_2 : sweep 36 25 1 2 = true := by decide +kernel
private theorem pass36_25_3 : sweep 36 25 1 3 = true := by decide +kernel
private theorem pass36_25_4 : sweep 36 25 1 4 = true := by decide +kernel
private theorem pass36_25_5 : sweep 36 25 1 5 = true := by decide +kernel
private theorem pass36_25_6 : sweep 36 25 1 6 = true := by decide +kernel
private theorem pass36_25_7 : sweep 36 25 1 7 = true := by decide +kernel
private theorem pass36_25_8 : sweep 36 25 1 8 = true := by decide +kernel
private theorem pass36_25_9 : sweep 36 25 1 9 = true := by decide +kernel
private theorem pass36_25_10 : sweep 36 25 1 10 = true := by decide +kernel
private theorem pass36_25_11 : sweep 36 25 1 11 = true := by decide +kernel
private theorem pass36_25_12 : sweep 36 25 1 12 = true := by decide +kernel
private theorem pass36_25_13 : sweep 36 25 1 13 = true := by decide +kernel
private theorem pass36_25_14 : sweep 36 25 1 14 = true := by decide +kernel
private theorem pass36_25_15 : sweep 36 25 1 15 = true := by decide +kernel
private theorem pass36_25_16 : sweep 36 25 1 16 = true := by decide +kernel
private theorem ready36_25 : Cover 36 25 :=
  Or.inr (add_spans (sweep 36 25 1) 0 8 9
 (add_spans (sweep 36 25 1) 0 4 4
 (add_spans (sweep 36 25 1) 0 2 2
 (add_spans (sweep 36 25 1) 0 1 1
 (start_point (sweep 36 25 1) 0 pass36_25_0)
 (start_point (sweep 36 25 1) 1 pass36_25_1))
 (add_spans (sweep 36 25 1) 2 1 1
 (start_point (sweep 36 25 1) 2 pass36_25_2)
 (start_point (sweep 36 25 1) 3 pass36_25_3)))
 (add_spans (sweep 36 25 1) 4 2 2
 (add_spans (sweep 36 25 1) 4 1 1
 (start_point (sweep 36 25 1) 4 pass36_25_4)
 (start_point (sweep 36 25 1) 5 pass36_25_5))
 (add_spans (sweep 36 25 1) 6 1 1
 (start_point (sweep 36 25 1) 6 pass36_25_6)
 (start_point (sweep 36 25 1) 7 pass36_25_7))))
 (add_spans (sweep 36 25 1) 8 4 5
 (add_spans (sweep 36 25 1) 8 2 2
 (add_spans (sweep 36 25 1) 8 1 1
 (start_point (sweep 36 25 1) 8 pass36_25_8)
 (start_point (sweep 36 25 1) 9 pass36_25_9))
 (add_spans (sweep 36 25 1) 10 1 1
 (start_point (sweep 36 25 1) 10 pass36_25_10)
 (start_point (sweep 36 25 1) 11 pass36_25_11)))
 (add_spans (sweep 36 25 1) 12 2 3
 (add_spans (sweep 36 25 1) 12 1 1
 (start_point (sweep 36 25 1) 12 pass36_25_12)
 (start_point (sweep 36 25 1) 13 pass36_25_13))
 (add_spans (sweep 36 25 1) 14 1 2
 (start_point (sweep 36 25 1) 14 pass36_25_14)
 (add_spans (sweep 36 25 1) 15 1 1
 (start_point (sweep 36 25 1) 15 pass36_25_15)
 (start_point (sweep 36 25 1) 16 pass36_25_16))))))
private theorem pass36_26_0 : sweep 36 26 1 0 = true := by decide +kernel
private theorem pass36_26_1 : sweep 36 26 1 1 = true := by decide +kernel
private theorem pass36_26_2 : sweep 36 26 1 2 = true := by decide +kernel
private theorem pass36_26_3 : sweep 36 26 1 3 = true := by decide +kernel
private theorem pass36_26_4 : sweep 36 26 1 4 = true := by decide +kernel
private theorem pass36_26_5 : sweep 36 26 1 5 = true := by decide +kernel
private theorem pass36_26_6 : sweep 36 26 1 6 = true := by decide +kernel
private theorem pass36_26_7 : sweep 36 26 1 7 = true := by decide +kernel
private theorem pass36_26_8 : sweep 36 26 1 8 = true := by decide +kernel
private theorem pass36_26_9 : sweep 36 26 1 9 = true := by decide +kernel
private theorem pass36_26_10 : sweep 36 26 1 10 = true := by decide +kernel
private theorem pass36_26_11 : sweep 36 26 1 11 = true := by decide +kernel
private theorem pass36_26_12 : sweep 36 26 1 12 = true := by decide +kernel
private theorem pass36_26_13 : sweep 36 26 1 13 = true := by decide +kernel
private theorem pass36_26_14 : sweep 36 26 1 14 = true := by decide +kernel
private theorem pass36_26_15 : sweep 36 26 1 15 = true := by decide +kernel
private theorem pass36_26_16 : sweep 36 26 1 16 = true := by decide +kernel
private theorem ready36_26 : Cover 36 26 :=
  Or.inr (add_spans (sweep 36 26 1) 0 8 9
 (add_spans (sweep 36 26 1) 0 4 4
 (add_spans (sweep 36 26 1) 0 2 2
 (add_spans (sweep 36 26 1) 0 1 1
 (start_point (sweep 36 26 1) 0 pass36_26_0)
 (start_point (sweep 36 26 1) 1 pass36_26_1))
 (add_spans (sweep 36 26 1) 2 1 1
 (start_point (sweep 36 26 1) 2 pass36_26_2)
 (start_point (sweep 36 26 1) 3 pass36_26_3)))
 (add_spans (sweep 36 26 1) 4 2 2
 (add_spans (sweep 36 26 1) 4 1 1
 (start_point (sweep 36 26 1) 4 pass36_26_4)
 (start_point (sweep 36 26 1) 5 pass36_26_5))
 (add_spans (sweep 36 26 1) 6 1 1
 (start_point (sweep 36 26 1) 6 pass36_26_6)
 (start_point (sweep 36 26 1) 7 pass36_26_7))))
 (add_spans (sweep 36 26 1) 8 4 5
 (add_spans (sweep 36 26 1) 8 2 2
 (add_spans (sweep 36 26 1) 8 1 1
 (start_point (sweep 36 26 1) 8 pass36_26_8)
 (start_point (sweep 36 26 1) 9 pass36_26_9))
 (add_spans (sweep 36 26 1) 10 1 1
 (start_point (sweep 36 26 1) 10 pass36_26_10)
 (start_point (sweep 36 26 1) 11 pass36_26_11)))
 (add_spans (sweep 36 26 1) 12 2 3
 (add_spans (sweep 36 26 1) 12 1 1
 (start_point (sweep 36 26 1) 12 pass36_26_12)
 (start_point (sweep 36 26 1) 13 pass36_26_13))
 (add_spans (sweep 36 26 1) 14 1 2
 (start_point (sweep 36 26 1) 14 pass36_26_14)
 (add_spans (sweep 36 26 1) 15 1 1
 (start_point (sweep 36 26 1) 15 pass36_26_15)
 (start_point (sweep 36 26 1) 16 pass36_26_16))))))
private theorem ready36_27 : Cover 36 27 := single (by decide +kernel)
private theorem ready36_28 : Cover 36 28 := single (by decide +kernel)
private theorem ready36_29 : Cover 36 29 := single (by decide +kernel)
private theorem pass36_30_0 : sweep 36 30 1 0 = true := by decide +kernel
private theorem pass36_30_1 : sweep 36 30 1 1 = true := by decide +kernel
private theorem pass36_30_2 : sweep 36 30 1 2 = true := by decide +kernel
private theorem pass36_30_3 : sweep 36 30 1 3 = true := by decide +kernel
private theorem pass36_30_4 : sweep 36 30 1 4 = true := by decide +kernel
private theorem pass36_30_5 : sweep 36 30 1 5 = true := by decide +kernel
private theorem pass36_30_6 : sweep 36 30 1 6 = true := by decide +kernel
private theorem pass36_30_7 : sweep 36 30 1 7 = true := by decide +kernel
private theorem pass36_30_8 : sweep 36 30 1 8 = true := by decide +kernel
private theorem pass36_30_9 : sweep 36 30 1 9 = true := by decide +kernel
private theorem pass36_30_10 : sweep 36 30 1 10 = true := by decide +kernel
private theorem pass36_30_11 : sweep 36 30 1 11 = true := by decide +kernel
private theorem pass36_30_12 : sweep 36 30 1 12 = true := by decide +kernel
private theorem pass36_30_13 : sweep 36 30 1 13 = true := by decide +kernel
private theorem pass36_30_14 : sweep 36 30 1 14 = true := by decide +kernel
private theorem pass36_30_15 : sweep 36 30 1 15 = true := by decide +kernel
private theorem pass36_30_16 : sweep 36 30 1 16 = true := by decide +kernel
private theorem ready36_30 : Cover 36 30 :=
  Or.inr (add_spans (sweep 36 30 1) 0 8 9
 (add_spans (sweep 36 30 1) 0 4 4
 (add_spans (sweep 36 30 1) 0 2 2
 (add_spans (sweep 36 30 1) 0 1 1
 (start_point (sweep 36 30 1) 0 pass36_30_0)
 (start_point (sweep 36 30 1) 1 pass36_30_1))
 (add_spans (sweep 36 30 1) 2 1 1
 (start_point (sweep 36 30 1) 2 pass36_30_2)
 (start_point (sweep 36 30 1) 3 pass36_30_3)))
 (add_spans (sweep 36 30 1) 4 2 2
 (add_spans (sweep 36 30 1) 4 1 1
 (start_point (sweep 36 30 1) 4 pass36_30_4)
 (start_point (sweep 36 30 1) 5 pass36_30_5))
 (add_spans (sweep 36 30 1) 6 1 1
 (start_point (sweep 36 30 1) 6 pass36_30_6)
 (start_point (sweep 36 30 1) 7 pass36_30_7))))
 (add_spans (sweep 36 30 1) 8 4 5
 (add_spans (sweep 36 30 1) 8 2 2
 (add_spans (sweep 36 30 1) 8 1 1
 (start_point (sweep 36 30 1) 8 pass36_30_8)
 (start_point (sweep 36 30 1) 9 pass36_30_9))
 (add_spans (sweep 36 30 1) 10 1 1
 (start_point (sweep 36 30 1) 10 pass36_30_10)
 (start_point (sweep 36 30 1) 11 pass36_30_11)))
 (add_spans (sweep 36 30 1) 12 2 3
 (add_spans (sweep 36 30 1) 12 1 1
 (start_point (sweep 36 30 1) 12 pass36_30_12)
 (start_point (sweep 36 30 1) 13 pass36_30_13))
 (add_spans (sweep 36 30 1) 14 1 2
 (start_point (sweep 36 30 1) 14 pass36_30_14)
 (add_spans (sweep 36 30 1) 15 1 1
 (start_point (sweep 36 30 1) 15 pass36_30_15)
 (start_point (sweep 36 30 1) 16 pass36_30_16))))))
private theorem ready36_31 : Cover 36 31 := single (by decide +kernel)
theorem keySet36 : AllKeys 36 := by
  intro v hv
  interval_cases v
  · exact ready36_0
  · exact ready36_1
  · exact ready36_2
  · exact ready36_3
  · exact ready36_4
  · exact ready36_5
  · exact ready36_6
  · exact ready36_7
  · exact ready36_8
  · exact ready36_9
  · exact ready36_10
  · exact ready36_11
  · exact ready36_12
  · exact ready36_13
  · exact ready36_14
  · exact ready36_15
  · exact ready36_16
  · exact ready36_17
  · exact ready36_18
  · exact ready36_19
  · exact ready36_20
  · exact ready36_21
  · exact ready36_22
  · exact ready36_23
  · exact ready36_24
  · exact ready36_25
  · exact ready36_26
  · exact ready36_27
  · exact ready36_28
  · exact ready36_29
  · exact ready36_30
  · exact ready36_31
#print axioms keySet36

end SparsePowers.FrontJoin.Triangle.Direct
