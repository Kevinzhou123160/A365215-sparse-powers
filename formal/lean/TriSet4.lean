import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready4_0 : Cover 4 0 := single (by decide +kernel)
private theorem ready4_1 : Cover 4 1 := single (by decide +kernel)
private theorem ready4_2 : Cover 4 2 := single (by decide +kernel)
private theorem ready4_3 : Cover 4 3 := single (by decide +kernel)
private theorem ready4_4 : Cover 4 4 := single (by decide +kernel)
private theorem ready4_5 : Cover 4 5 := single (by decide +kernel)
private theorem ready4_6 : Cover 4 6 := single (by decide +kernel)
private theorem ready4_7 : Cover 4 7 := single (by decide +kernel)
private theorem ready4_8 : Cover 4 8 := single (by decide +kernel)
private theorem ready4_9 : Cover 4 9 := single (by decide +kernel)
private theorem ready4_10 : Cover 4 10 := single (by decide +kernel)
private theorem ready4_11 : Cover 4 11 := single (by decide +kernel)
private theorem ready4_12 : Cover 4 12 := single (by decide +kernel)
private theorem ready4_13 : Cover 4 13 := single (by decide +kernel)
private theorem ready4_14 : Cover 4 14 := single (by decide +kernel)
private theorem ready4_15 : Cover 4 15 := single (by decide +kernel)
private theorem ready4_16 : Cover 4 16 := single (by decide +kernel)
private theorem ready4_17 : Cover 4 17 := single (by decide +kernel)
private theorem ready4_18 : Cover 4 18 := single (by decide +kernel)
private theorem ready4_19 : Cover 4 19 := single (by decide +kernel)
private theorem ready4_20 : Cover 4 20 := single (by decide +kernel)
private theorem ready4_21 : Cover 4 21 := single (by decide +kernel)
private theorem ready4_22 : Cover 4 22 := single (by decide +kernel)
private theorem ready4_23 : Cover 4 23 := single (by decide +kernel)
private theorem ready4_24 : Cover 4 24 := single (by decide +kernel)
private theorem ready4_25 : Cover 4 25 := single (by decide +kernel)
private theorem ready4_26 : Cover 4 26 := single (by decide +kernel)
private theorem ready4_27 : Cover 4 27 := single (by decide +kernel)
private theorem ready4_28 : Cover 4 28 := single (by decide +kernel)
private theorem ready4_29 : Cover 4 29 := single (by decide +kernel)
private theorem ready4_30 : Cover 4 30 := single (by decide +kernel)
private theorem ready4_31 : Cover 4 31 := single (by decide +kernel)
theorem keySet4 : AllKeys 4 := by
  intro v hv
  interval_cases v
  · exact ready4_0
  · exact ready4_1
  · exact ready4_2
  · exact ready4_3
  · exact ready4_4
  · exact ready4_5
  · exact ready4_6
  · exact ready4_7
  · exact ready4_8
  · exact ready4_9
  · exact ready4_10
  · exact ready4_11
  · exact ready4_12
  · exact ready4_13
  · exact ready4_14
  · exact ready4_15
  · exact ready4_16
  · exact ready4_17
  · exact ready4_18
  · exact ready4_19
  · exact ready4_20
  · exact ready4_21
  · exact ready4_22
  · exact ready4_23
  · exact ready4_24
  · exact ready4_25
  · exact ready4_26
  · exact ready4_27
  · exact ready4_28
  · exact ready4_29
  · exact ready4_30
  · exact ready4_31
#print axioms keySet4

private theorem ready5_0 : Cover 5 0 := single (by decide +kernel)
private theorem ready5_1 : Cover 5 1 := single (by decide +kernel)
private theorem ready5_2 : Cover 5 2 := single (by decide +kernel)
private theorem ready5_3 : Cover 5 3 := single (by decide +kernel)
private theorem ready5_4 : Cover 5 4 := single (by decide +kernel)
private theorem ready5_5 : Cover 5 5 := single (by decide +kernel)
private theorem ready5_6 : Cover 5 6 := single (by decide +kernel)
private theorem ready5_7 : Cover 5 7 := single (by decide +kernel)
private theorem ready5_8 : Cover 5 8 := single (by decide +kernel)
private theorem ready5_9 : Cover 5 9 := single (by decide +kernel)
private theorem ready5_10 : Cover 5 10 := single (by decide +kernel)
private theorem ready5_11 : Cover 5 11 := single (by decide +kernel)
private theorem ready5_12 : Cover 5 12 := single (by decide +kernel)
private theorem ready5_13 : Cover 5 13 := single (by decide +kernel)
private theorem ready5_14 : Cover 5 14 := single (by decide +kernel)
private theorem ready5_15 : Cover 5 15 := single (by decide +kernel)
private theorem ready5_16 : Cover 5 16 := single (by decide +kernel)
private theorem ready5_17 : Cover 5 17 := single (by decide +kernel)
private theorem ready5_18 : Cover 5 18 := single (by decide +kernel)
private theorem ready5_19 : Cover 5 19 := single (by decide +kernel)
private theorem ready5_20 : Cover 5 20 := single (by decide +kernel)
private theorem ready5_21 : Cover 5 21 := single (by decide +kernel)
private theorem ready5_22 : Cover 5 22 := single (by decide +kernel)
private theorem ready5_23 : Cover 5 23 := single (by decide +kernel)
private theorem ready5_24 : Cover 5 24 := single (by decide +kernel)
private theorem ready5_25 : Cover 5 25 := single (by decide +kernel)
private theorem ready5_26 : Cover 5 26 := single (by decide +kernel)
private theorem ready5_27 : Cover 5 27 := single (by decide +kernel)
private theorem ready5_28 : Cover 5 28 := single (by decide +kernel)
private theorem ready5_29 : Cover 5 29 := single (by decide +kernel)
private theorem ready5_30 : Cover 5 30 := single (by decide +kernel)
private theorem ready5_31 : Cover 5 31 := single (by decide +kernel)
theorem keySet5 : AllKeys 5 := by
  intro v hv
  interval_cases v
  · exact ready5_0
  · exact ready5_1
  · exact ready5_2
  · exact ready5_3
  · exact ready5_4
  · exact ready5_5
  · exact ready5_6
  · exact ready5_7
  · exact ready5_8
  · exact ready5_9
  · exact ready5_10
  · exact ready5_11
  · exact ready5_12
  · exact ready5_13
  · exact ready5_14
  · exact ready5_15
  · exact ready5_16
  · exact ready5_17
  · exact ready5_18
  · exact ready5_19
  · exact ready5_20
  · exact ready5_21
  · exact ready5_22
  · exact ready5_23
  · exact ready5_24
  · exact ready5_25
  · exact ready5_26
  · exact ready5_27
  · exact ready5_28
  · exact ready5_29
  · exact ready5_30
  · exact ready5_31
#print axioms keySet5

private theorem ready6_0 : Cover 6 0 := single (by decide +kernel)
private theorem ready6_1 : Cover 6 1 := single (by decide +kernel)
private theorem ready6_2 : Cover 6 2 := single (by decide +kernel)
private theorem ready6_3 : Cover 6 3 := single (by decide +kernel)
private theorem ready6_4 : Cover 6 4 := single (by decide +kernel)
private theorem ready6_5 : Cover 6 5 := single (by decide +kernel)
private theorem ready6_6 : Cover 6 6 := single (by decide +kernel)
private theorem ready6_7 : Cover 6 7 := single (by decide +kernel)
private theorem ready6_8 : Cover 6 8 := single (by decide +kernel)
private theorem ready6_9 : Cover 6 9 := single (by decide +kernel)
private theorem ready6_10 : Cover 6 10 := single (by decide +kernel)
private theorem ready6_11 : Cover 6 11 := single (by decide +kernel)
private theorem ready6_12 : Cover 6 12 := single (by decide +kernel)
private theorem ready6_13 : Cover 6 13 := single (by decide +kernel)
private theorem ready6_14 : Cover 6 14 := single (by decide +kernel)
private theorem ready6_15 : Cover 6 15 := single (by decide +kernel)
private theorem ready6_16 : Cover 6 16 := single (by decide +kernel)
private theorem ready6_17 : Cover 6 17 := single (by decide +kernel)
private theorem ready6_18 : Cover 6 18 := single (by decide +kernel)
private theorem ready6_19 : Cover 6 19 := single (by decide +kernel)
private theorem ready6_20 : Cover 6 20 := single (by decide +kernel)
private theorem ready6_21 : Cover 6 21 := single (by decide +kernel)
private theorem ready6_22 : Cover 6 22 := single (by decide +kernel)
private theorem ready6_23 : Cover 6 23 := single (by decide +kernel)
private theorem ready6_24 : Cover 6 24 := single (by decide +kernel)
private theorem ready6_25 : Cover 6 25 := single (by decide +kernel)
private theorem ready6_26 : Cover 6 26 := single (by decide +kernel)
private theorem ready6_27 : Cover 6 27 := single (by decide +kernel)
private theorem ready6_28 : Cover 6 28 := single (by decide +kernel)
private theorem ready6_29 : Cover 6 29 := single (by decide +kernel)
private theorem ready6_30 : Cover 6 30 := single (by decide +kernel)
private theorem ready6_31 : Cover 6 31 := single (by decide +kernel)
theorem keySet6 : AllKeys 6 := by
  intro v hv
  interval_cases v
  · exact ready6_0
  · exact ready6_1
  · exact ready6_2
  · exact ready6_3
  · exact ready6_4
  · exact ready6_5
  · exact ready6_6
  · exact ready6_7
  · exact ready6_8
  · exact ready6_9
  · exact ready6_10
  · exact ready6_11
  · exact ready6_12
  · exact ready6_13
  · exact ready6_14
  · exact ready6_15
  · exact ready6_16
  · exact ready6_17
  · exact ready6_18
  · exact ready6_19
  · exact ready6_20
  · exact ready6_21
  · exact ready6_22
  · exact ready6_23
  · exact ready6_24
  · exact ready6_25
  · exact ready6_26
  · exact ready6_27
  · exact ready6_28
  · exact ready6_29
  · exact ready6_30
  · exact ready6_31
#print axioms keySet6

private theorem ready7_0 : Cover 7 0 := single (by decide +kernel)
private theorem ready7_1 : Cover 7 1 := single (by decide +kernel)
private theorem ready7_2 : Cover 7 2 := single (by decide +kernel)
private theorem ready7_3 : Cover 7 3 := single (by decide +kernel)
private theorem ready7_4 : Cover 7 4 := single (by decide +kernel)
private theorem ready7_5 : Cover 7 5 := single (by decide +kernel)
private theorem ready7_6 : Cover 7 6 := single (by decide +kernel)
private theorem ready7_7 : Cover 7 7 := single (by decide +kernel)
private theorem ready7_8 : Cover 7 8 := single (by decide +kernel)
private theorem ready7_9 : Cover 7 9 := single (by decide +kernel)
private theorem ready7_10 : Cover 7 10 := single (by decide +kernel)
private theorem ready7_11 : Cover 7 11 := single (by decide +kernel)
private theorem ready7_12 : Cover 7 12 := single (by decide +kernel)
private theorem ready7_13 : Cover 7 13 := single (by decide +kernel)
private theorem ready7_14 : Cover 7 14 := single (by decide +kernel)
private theorem ready7_15 : Cover 7 15 := single (by decide +kernel)
private theorem ready7_16 : Cover 7 16 := single (by decide +kernel)
private theorem ready7_17 : Cover 7 17 := single (by decide +kernel)
private theorem ready7_18 : Cover 7 18 := single (by decide +kernel)
private theorem ready7_19 : Cover 7 19 := single (by decide +kernel)
private theorem ready7_20 : Cover 7 20 := single (by decide +kernel)
private theorem ready7_21 : Cover 7 21 := single (by decide +kernel)
private theorem ready7_22 : Cover 7 22 := single (by decide +kernel)
private theorem ready7_23 : Cover 7 23 := single (by decide +kernel)
private theorem ready7_24 : Cover 7 24 := single (by decide +kernel)
private theorem ready7_25 : Cover 7 25 := single (by decide +kernel)
private theorem ready7_26 : Cover 7 26 := single (by decide +kernel)
private theorem ready7_27 : Cover 7 27 := single (by decide +kernel)
private theorem ready7_28 : Cover 7 28 := single (by decide +kernel)
private theorem ready7_29 : Cover 7 29 := single (by decide +kernel)
private theorem ready7_30 : Cover 7 30 := single (by decide +kernel)
private theorem ready7_31 : Cover 7 31 := single (by decide +kernel)
theorem keySet7 : AllKeys 7 := by
  intro v hv
  interval_cases v
  · exact ready7_0
  · exact ready7_1
  · exact ready7_2
  · exact ready7_3
  · exact ready7_4
  · exact ready7_5
  · exact ready7_6
  · exact ready7_7
  · exact ready7_8
  · exact ready7_9
  · exact ready7_10
  · exact ready7_11
  · exact ready7_12
  · exact ready7_13
  · exact ready7_14
  · exact ready7_15
  · exact ready7_16
  · exact ready7_17
  · exact ready7_18
  · exact ready7_19
  · exact ready7_20
  · exact ready7_21
  · exact ready7_22
  · exact ready7_23
  · exact ready7_24
  · exact ready7_25
  · exact ready7_26
  · exact ready7_27
  · exact ready7_28
  · exact ready7_29
  · exact ready7_30
  · exact ready7_31
#print axioms keySet7

end SparsePowers.FrontJoin.Triangle.Direct
