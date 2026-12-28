import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready12_0 : Cover 12 0 := single (by decide +kernel)
private theorem ready12_1 : Cover 12 1 := single (by decide +kernel)
private theorem ready12_2 : Cover 12 2 := single (by decide +kernel)
private theorem ready12_3 : Cover 12 3 := single (by decide +kernel)
private theorem ready12_4 : Cover 12 4 := single (by decide +kernel)
private theorem ready12_5 : Cover 12 5 := single (by decide +kernel)
private theorem ready12_6 : Cover 12 6 := single (by decide +kernel)
private theorem ready12_7 : Cover 12 7 := single (by decide +kernel)
private theorem ready12_8 : Cover 12 8 := single (by decide +kernel)
private theorem ready12_9 : Cover 12 9 := single (by decide +kernel)
private theorem ready12_10 : Cover 12 10 := single (by decide +kernel)
private theorem ready12_11 : Cover 12 11 := single (by decide +kernel)
private theorem ready12_12 : Cover 12 12 := single (by decide +kernel)
private theorem ready12_13 : Cover 12 13 := single (by decide +kernel)
private theorem ready12_14 : Cover 12 14 := single (by decide +kernel)
private theorem ready12_15 : Cover 12 15 := single (by decide +kernel)
private theorem ready12_16 : Cover 12 16 := single (by decide +kernel)
private theorem ready12_17 : Cover 12 17 := single (by decide +kernel)
private theorem ready12_18 : Cover 12 18 := single (by decide +kernel)
private theorem ready12_19 : Cover 12 19 := single (by decide +kernel)
private theorem ready12_20 : Cover 12 20 := single (by decide +kernel)
private theorem ready12_21 : Cover 12 21 := single (by decide +kernel)
private theorem ready12_22 : Cover 12 22 := single (by decide +kernel)
private theorem ready12_23 : Cover 12 23 := single (by decide +kernel)
private theorem ready12_24 : Cover 12 24 := single (by decide +kernel)
private theorem ready12_25 : Cover 12 25 := single (by decide +kernel)
private theorem ready12_26 : Cover 12 26 := single (by decide +kernel)
private theorem ready12_27 : Cover 12 27 := single (by decide +kernel)
private theorem ready12_28 : Cover 12 28 := single (by decide +kernel)
private theorem ready12_29 : Cover 12 29 := single (by decide +kernel)
private theorem ready12_30 : Cover 12 30 := single (by decide +kernel)
private theorem ready12_31 : Cover 12 31 := single (by decide +kernel)
theorem keySet12 : AllKeys 12 := by
  intro v hv
  interval_cases v
  · exact ready12_0
  · exact ready12_1
  · exact ready12_2
  · exact ready12_3
  · exact ready12_4
  · exact ready12_5
  · exact ready12_6
  · exact ready12_7
  · exact ready12_8
  · exact ready12_9
  · exact ready12_10
  · exact ready12_11
  · exact ready12_12
  · exact ready12_13
  · exact ready12_14
  · exact ready12_15
  · exact ready12_16
  · exact ready12_17
  · exact ready12_18
  · exact ready12_19
  · exact ready12_20
  · exact ready12_21
  · exact ready12_22
  · exact ready12_23
  · exact ready12_24
  · exact ready12_25
  · exact ready12_26
  · exact ready12_27
  · exact ready12_28
  · exact ready12_29
  · exact ready12_30
  · exact ready12_31
#print axioms keySet12

private theorem ready13_0 : Cover 13 0 := single (by decide +kernel)
private theorem ready13_1 : Cover 13 1 := single (by decide +kernel)
private theorem ready13_2 : Cover 13 2 := single (by decide +kernel)
private theorem ready13_3 : Cover 13 3 := single (by decide +kernel)
private theorem ready13_4 : Cover 13 4 := single (by decide +kernel)
private theorem ready13_5 : Cover 13 5 := single (by decide +kernel)
private theorem ready13_6 : Cover 13 6 := single (by decide +kernel)
private theorem ready13_7 : Cover 13 7 := single (by decide +kernel)
private theorem ready13_8 : Cover 13 8 := single (by decide +kernel)
private theorem ready13_9 : Cover 13 9 := single (by decide +kernel)
private theorem ready13_10 : Cover 13 10 := single (by decide +kernel)
private theorem ready13_11 : Cover 13 11 := single (by decide +kernel)
private theorem ready13_12 : Cover 13 12 := single (by decide +kernel)
private theorem ready13_13 : Cover 13 13 := single (by decide +kernel)
private theorem ready13_14 : Cover 13 14 := single (by decide +kernel)
private theorem ready13_15 : Cover 13 15 := single (by decide +kernel)
private theorem ready13_16 : Cover 13 16 := single (by decide +kernel)
private theorem ready13_17 : Cover 13 17 := single (by decide +kernel)
private theorem ready13_18 : Cover 13 18 := single (by decide +kernel)
private theorem ready13_19 : Cover 13 19 := single (by decide +kernel)
private theorem ready13_20 : Cover 13 20 := single (by decide +kernel)
private theorem ready13_21 : Cover 13 21 := single (by decide +kernel)
private theorem ready13_22 : Cover 13 22 := single (by decide +kernel)
private theorem ready13_23 : Cover 13 23 := single (by decide +kernel)
private theorem ready13_24 : Cover 13 24 := single (by decide +kernel)
private theorem ready13_25 : Cover 13 25 := single (by decide +kernel)
private theorem ready13_26 : Cover 13 26 := single (by decide +kernel)
private theorem ready13_27 : Cover 13 27 := single (by decide +kernel)
private theorem ready13_28 : Cover 13 28 := single (by decide +kernel)
private theorem ready13_29 : Cover 13 29 := single (by decide +kernel)
private theorem ready13_30 : Cover 13 30 := single (by decide +kernel)
private theorem ready13_31 : Cover 13 31 := single (by decide +kernel)
theorem keySet13 : AllKeys 13 := by
  intro v hv
  interval_cases v
  · exact ready13_0
  · exact ready13_1
  · exact ready13_2
  · exact ready13_3
  · exact ready13_4
  · exact ready13_5
  · exact ready13_6
  · exact ready13_7
  · exact ready13_8
  · exact ready13_9
  · exact ready13_10
  · exact ready13_11
  · exact ready13_12
  · exact ready13_13
  · exact ready13_14
  · exact ready13_15
  · exact ready13_16
  · exact ready13_17
  · exact ready13_18
  · exact ready13_19
  · exact ready13_20
  · exact ready13_21
  · exact ready13_22
  · exact ready13_23
  · exact ready13_24
  · exact ready13_25
  · exact ready13_26
  · exact ready13_27
  · exact ready13_28
  · exact ready13_29
  · exact ready13_30
  · exact ready13_31
#print axioms keySet13

private theorem ready14_0 : Cover 14 0 := single (by decide +kernel)
private theorem ready14_1 : Cover 14 1 := single (by decide +kernel)
private theorem ready14_2 : Cover 14 2 := single (by decide +kernel)
private theorem ready14_3 : Cover 14 3 := single (by decide +kernel)
private theorem ready14_4 : Cover 14 4 := single (by decide +kernel)
private theorem ready14_5 : Cover 14 5 := single (by decide +kernel)
private theorem ready14_6 : Cover 14 6 := single (by decide +kernel)
private theorem ready14_7 : Cover 14 7 := single (by decide +kernel)
private theorem ready14_8 : Cover 14 8 := single (by decide +kernel)
private theorem ready14_9 : Cover 14 9 := single (by decide +kernel)
private theorem ready14_10 : Cover 14 10 := single (by decide +kernel)
private theorem ready14_11 : Cover 14 11 := single (by decide +kernel)
private theorem ready14_12 : Cover 14 12 := single (by decide +kernel)
private theorem ready14_13 : Cover 14 13 := single (by decide +kernel)
private theorem ready14_14 : Cover 14 14 := single (by decide +kernel)
private theorem ready14_15 : Cover 14 15 := single (by decide +kernel)
private theorem ready14_16 : Cover 14 16 := single (by decide +kernel)
private theorem ready14_17 : Cover 14 17 := single (by decide +kernel)
private theorem ready14_18 : Cover 14 18 := single (by decide +kernel)
private theorem ready14_19 : Cover 14 19 := single (by decide +kernel)
private theorem ready14_20 : Cover 14 20 := single (by decide +kernel)
private theorem ready14_21 : Cover 14 21 := single (by decide +kernel)
private theorem ready14_22 : Cover 14 22 := single (by decide +kernel)
private theorem ready14_23 : Cover 14 23 := single (by decide +kernel)
private theorem ready14_24 : Cover 14 24 := single (by decide +kernel)
private theorem ready14_25 : Cover 14 25 := single (by decide +kernel)
private theorem ready14_26 : Cover 14 26 := single (by decide +kernel)
private theorem ready14_27 : Cover 14 27 := single (by decide +kernel)
private theorem ready14_28 : Cover 14 28 := single (by decide +kernel)
private theorem ready14_29 : Cover 14 29 := single (by decide +kernel)
private theorem ready14_30 : Cover 14 30 := single (by decide +kernel)
private theorem ready14_31 : Cover 14 31 := single (by decide +kernel)
theorem keySet14 : AllKeys 14 := by
  intro v hv
  interval_cases v
  · exact ready14_0
  · exact ready14_1
  · exact ready14_2
  · exact ready14_3
  · exact ready14_4
  · exact ready14_5
  · exact ready14_6
  · exact ready14_7
  · exact ready14_8
  · exact ready14_9
  · exact ready14_10
  · exact ready14_11
  · exact ready14_12
  · exact ready14_13
  · exact ready14_14
  · exact ready14_15
  · exact ready14_16
  · exact ready14_17
  · exact ready14_18
  · exact ready14_19
  · exact ready14_20
  · exact ready14_21
  · exact ready14_22
  · exact ready14_23
  · exact ready14_24
  · exact ready14_25
  · exact ready14_26
  · exact ready14_27
  · exact ready14_28
  · exact ready14_29
  · exact ready14_30
  · exact ready14_31
#print axioms keySet14

private theorem ready15_0 : Cover 15 0 := single (by decide +kernel)
private theorem ready15_1 : Cover 15 1 := single (by decide +kernel)
private theorem ready15_2 : Cover 15 2 := single (by decide +kernel)
private theorem ready15_3 : Cover 15 3 := single (by decide +kernel)
private theorem ready15_4 : Cover 15 4 := single (by decide +kernel)
private theorem ready15_5 : Cover 15 5 := single (by decide +kernel)
private theorem ready15_6 : Cover 15 6 := single (by decide +kernel)
private theorem ready15_7 : Cover 15 7 := single (by decide +kernel)
private theorem ready15_8 : Cover 15 8 := single (by decide +kernel)
private theorem ready15_9 : Cover 15 9 := single (by decide +kernel)
private theorem ready15_10 : Cover 15 10 := single (by decide +kernel)
private theorem ready15_11 : Cover 15 11 := single (by decide +kernel)
private theorem ready15_12 : Cover 15 12 := single (by decide +kernel)
private theorem ready15_13 : Cover 15 13 := single (by decide +kernel)
private theorem ready15_14 : Cover 15 14 := single (by decide +kernel)
private theorem ready15_15 : Cover 15 15 := single (by decide +kernel)
private theorem ready15_16 : Cover 15 16 := single (by decide +kernel)
private theorem ready15_17 : Cover 15 17 := single (by decide +kernel)
private theorem ready15_18 : Cover 15 18 := single (by decide +kernel)
private theorem ready15_19 : Cover 15 19 := single (by decide +kernel)
private theorem ready15_20 : Cover 15 20 := single (by decide +kernel)
private theorem ready15_21 : Cover 15 21 := single (by decide +kernel)
private theorem ready15_22 : Cover 15 22 := single (by decide +kernel)
private theorem ready15_23 : Cover 15 23 := single (by decide +kernel)
private theorem ready15_24 : Cover 15 24 := single (by decide +kernel)
private theorem ready15_25 : Cover 15 25 := single (by decide +kernel)
private theorem ready15_26 : Cover 15 26 := single (by decide +kernel)
private theorem ready15_27 : Cover 15 27 := single (by decide +kernel)
private theorem ready15_28 : Cover 15 28 := single (by decide +kernel)
private theorem ready15_29 : Cover 15 29 := single (by decide +kernel)
private theorem ready15_30 : Cover 15 30 := single (by decide +kernel)
private theorem ready15_31 : Cover 15 31 := single (by decide +kernel)
theorem keySet15 : AllKeys 15 := by
  intro v hv
  interval_cases v
  · exact ready15_0
  · exact ready15_1
  · exact ready15_2
  · exact ready15_3
  · exact ready15_4
  · exact ready15_5
  · exact ready15_6
  · exact ready15_7
  · exact ready15_8
  · exact ready15_9
  · exact ready15_10
  · exact ready15_11
  · exact ready15_12
  · exact ready15_13
  · exact ready15_14
  · exact ready15_15
  · exact ready15_16
  · exact ready15_17
  · exact ready15_18
  · exact ready15_19
  · exact ready15_20
  · exact ready15_21
  · exact ready15_22
  · exact ready15_23
  · exact ready15_24
  · exact ready15_25
  · exact ready15_26
  · exact ready15_27
  · exact ready15_28
  · exact ready15_29
  · exact ready15_30
  · exact ready15_31
#print axioms keySet15

end SparsePowers.FrontJoin.Triangle.Direct
