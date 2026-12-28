import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready45_0 : Cover 45 0 := single (by decide +kernel)
private theorem ready45_1 : Cover 45 1 := single (by decide +kernel)
private theorem ready45_2 : Cover 45 2 := single (by decide +kernel)
private theorem ready45_3 : Cover 45 3 := single (by decide +kernel)
private theorem ready45_4 : Cover 45 4 := single (by decide +kernel)
private theorem ready45_5 : Cover 45 5 := single (by decide +kernel)
private theorem ready45_6 : Cover 45 6 := single (by decide +kernel)
private theorem ready45_7 : Cover 45 7 := single (by decide +kernel)
private theorem ready45_8 : Cover 45 8 := single (by decide +kernel)
private theorem ready45_9 : Cover 45 9 := single (by decide +kernel)
private theorem ready45_10 : Cover 45 10 := single (by decide +kernel)
private theorem ready45_11 : Cover 45 11 := single (by decide +kernel)
private theorem ready45_12 : Cover 45 12 := single (by decide +kernel)
private theorem ready45_13 : Cover 45 13 := single (by decide +kernel)
private theorem ready45_14 : Cover 45 14 := single (by decide +kernel)
private theorem ready45_15 : Cover 45 15 := single (by decide +kernel)
private theorem ready45_16 : Cover 45 16 := single (by decide +kernel)
private theorem ready45_17 : Cover 45 17 := single (by decide +kernel)
private theorem ready45_18 : Cover 45 18 := single (by decide +kernel)
private theorem ready45_19 : Cover 45 19 := single (by decide +kernel)
private theorem ready45_20 : Cover 45 20 := single (by decide +kernel)
private theorem ready45_21 : Cover 45 21 := single (by decide +kernel)
private theorem ready45_22 : Cover 45 22 := single (by decide +kernel)
private theorem ready45_23 : Cover 45 23 := single (by decide +kernel)
private theorem ready45_24 : Cover 45 24 := single (by decide +kernel)
private theorem ready45_25 : Cover 45 25 := single (by decide +kernel)
private theorem ready45_26 : Cover 45 26 := single (by decide +kernel)
private theorem ready45_27 : Cover 45 27 := single (by decide +kernel)
private theorem ready45_28 : Cover 45 28 := single (by decide +kernel)
private theorem ready45_29 : Cover 45 29 := single (by decide +kernel)
private theorem ready45_30 : Cover 45 30 := single (by decide +kernel)
private theorem ready45_31 : Cover 45 31 := single (by decide +kernel)
theorem keySet45 : AllKeys 45 := by
  intro v hv
  interval_cases v
  · exact ready45_0
  · exact ready45_1
  · exact ready45_2
  · exact ready45_3
  · exact ready45_4
  · exact ready45_5
  · exact ready45_6
  · exact ready45_7
  · exact ready45_8
  · exact ready45_9
  · exact ready45_10
  · exact ready45_11
  · exact ready45_12
  · exact ready45_13
  · exact ready45_14
  · exact ready45_15
  · exact ready45_16
  · exact ready45_17
  · exact ready45_18
  · exact ready45_19
  · exact ready45_20
  · exact ready45_21
  · exact ready45_22
  · exact ready45_23
  · exact ready45_24
  · exact ready45_25
  · exact ready45_26
  · exact ready45_27
  · exact ready45_28
  · exact ready45_29
  · exact ready45_30
  · exact ready45_31
#print axioms keySet45

private theorem ready49_0 : Cover 49 0 := single (by decide +kernel)
private theorem ready49_1 : Cover 49 1 := single (by decide +kernel)
private theorem ready49_2 : Cover 49 2 := single (by decide +kernel)
private theorem ready49_3 : Cover 49 3 := single (by decide +kernel)
private theorem ready49_4 : Cover 49 4 := single (by decide +kernel)
private theorem ready49_5 : Cover 49 5 := single (by decide +kernel)
private theorem ready49_6 : Cover 49 6 := single (by decide +kernel)
private theorem ready49_7 : Cover 49 7 := single (by decide +kernel)
private theorem ready49_8 : Cover 49 8 := single (by decide +kernel)
private theorem ready49_9 : Cover 49 9 := single (by decide +kernel)
private theorem ready49_10 : Cover 49 10 := single (by decide +kernel)
private theorem ready49_11 : Cover 49 11 := single (by decide +kernel)
private theorem ready49_12 : Cover 49 12 := single (by decide +kernel)
private theorem ready49_13 : Cover 49 13 := single (by decide +kernel)
private theorem ready49_14 : Cover 49 14 := single (by decide +kernel)
private theorem ready49_15 : Cover 49 15 := single (by decide +kernel)
private theorem ready49_16 : Cover 49 16 := single (by decide +kernel)
private theorem ready49_17 : Cover 49 17 := single (by decide +kernel)
private theorem ready49_18 : Cover 49 18 := single (by decide +kernel)
private theorem ready49_19 : Cover 49 19 := single (by decide +kernel)
private theorem ready49_20 : Cover 49 20 := single (by decide +kernel)
private theorem ready49_21 : Cover 49 21 := single (by decide +kernel)
private theorem ready49_22 : Cover 49 22 := single (by decide +kernel)
private theorem ready49_23 : Cover 49 23 := single (by decide +kernel)
private theorem ready49_24 : Cover 49 24 := single (by decide +kernel)
private theorem ready49_25 : Cover 49 25 := single (by decide +kernel)
private theorem ready49_26 : Cover 49 26 := single (by decide +kernel)
private theorem ready49_27 : Cover 49 27 := single (by decide +kernel)
private theorem ready49_28 : Cover 49 28 := single (by decide +kernel)
private theorem ready49_29 : Cover 49 29 := single (by decide +kernel)
private theorem ready49_30 : Cover 49 30 := single (by decide +kernel)
private theorem ready49_31 : Cover 49 31 := single (by decide +kernel)
theorem keySet49 : AllKeys 49 := by
  intro v hv
  interval_cases v
  · exact ready49_0
  · exact ready49_1
  · exact ready49_2
  · exact ready49_3
  · exact ready49_4
  · exact ready49_5
  · exact ready49_6
  · exact ready49_7
  · exact ready49_8
  · exact ready49_9
  · exact ready49_10
  · exact ready49_11
  · exact ready49_12
  · exact ready49_13
  · exact ready49_14
  · exact ready49_15
  · exact ready49_16
  · exact ready49_17
  · exact ready49_18
  · exact ready49_19
  · exact ready49_20
  · exact ready49_21
  · exact ready49_22
  · exact ready49_23
  · exact ready49_24
  · exact ready49_25
  · exact ready49_26
  · exact ready49_27
  · exact ready49_28
  · exact ready49_29
  · exact ready49_30
  · exact ready49_31
#print axioms keySet49

private theorem ready53_0 : Cover 53 0 := single (by decide +kernel)
private theorem ready53_1 : Cover 53 1 := single (by decide +kernel)
private theorem ready53_2 : Cover 53 2 := single (by decide +kernel)
private theorem ready53_3 : Cover 53 3 := single (by decide +kernel)
private theorem ready53_4 : Cover 53 4 := single (by decide +kernel)
private theorem ready53_5 : Cover 53 5 := single (by decide +kernel)
private theorem ready53_6 : Cover 53 6 := single (by decide +kernel)
private theorem ready53_7 : Cover 53 7 := single (by decide +kernel)
private theorem ready53_8 : Cover 53 8 := single (by decide +kernel)
private theorem ready53_9 : Cover 53 9 := single (by decide +kernel)
private theorem ready53_10 : Cover 53 10 := single (by decide +kernel)
private theorem ready53_11 : Cover 53 11 := single (by decide +kernel)
private theorem ready53_12 : Cover 53 12 := single (by decide +kernel)
private theorem ready53_13 : Cover 53 13 := single (by decide +kernel)
private theorem ready53_14 : Cover 53 14 := single (by decide +kernel)
private theorem ready53_15 : Cover 53 15 := single (by decide +kernel)
private theorem ready53_16 : Cover 53 16 := single (by decide +kernel)
private theorem ready53_17 : Cover 53 17 := single (by decide +kernel)
private theorem ready53_18 : Cover 53 18 := single (by decide +kernel)
private theorem ready53_19 : Cover 53 19 := single (by decide +kernel)
private theorem ready53_20 : Cover 53 20 := single (by decide +kernel)
private theorem ready53_21 : Cover 53 21 := single (by decide +kernel)
private theorem ready53_22 : Cover 53 22 := single (by decide +kernel)
private theorem ready53_23 : Cover 53 23 := single (by decide +kernel)
private theorem ready53_24 : Cover 53 24 := single (by decide +kernel)
private theorem ready53_25 : Cover 53 25 := single (by decide +kernel)
private theorem ready53_26 : Cover 53 26 := single (by decide +kernel)
private theorem ready53_27 : Cover 53 27 := single (by decide +kernel)
private theorem ready53_28 : Cover 53 28 := single (by decide +kernel)
private theorem ready53_29 : Cover 53 29 := single (by decide +kernel)
private theorem ready53_30 : Cover 53 30 := single (by decide +kernel)
private theorem ready53_31 : Cover 53 31 := single (by decide +kernel)
theorem keySet53 : AllKeys 53 := by
  intro v hv
  interval_cases v
  · exact ready53_0
  · exact ready53_1
  · exact ready53_2
  · exact ready53_3
  · exact ready53_4
  · exact ready53_5
  · exact ready53_6
  · exact ready53_7
  · exact ready53_8
  · exact ready53_9
  · exact ready53_10
  · exact ready53_11
  · exact ready53_12
  · exact ready53_13
  · exact ready53_14
  · exact ready53_15
  · exact ready53_16
  · exact ready53_17
  · exact ready53_18
  · exact ready53_19
  · exact ready53_20
  · exact ready53_21
  · exact ready53_22
  · exact ready53_23
  · exact ready53_24
  · exact ready53_25
  · exact ready53_26
  · exact ready53_27
  · exact ready53_28
  · exact ready53_29
  · exact ready53_30
  · exact ready53_31
#print axioms keySet53

private theorem ready54_0 : Cover 54 0 := single (by decide +kernel)
private theorem ready54_1 : Cover 54 1 := single (by decide +kernel)
private theorem ready54_2 : Cover 54 2 := single (by decide +kernel)
private theorem ready54_3 : Cover 54 3 := single (by decide +kernel)
private theorem ready54_4 : Cover 54 4 := single (by decide +kernel)
private theorem ready54_5 : Cover 54 5 := single (by decide +kernel)
private theorem ready54_6 : Cover 54 6 := single (by decide +kernel)
private theorem ready54_7 : Cover 54 7 := single (by decide +kernel)
private theorem ready54_8 : Cover 54 8 := single (by decide +kernel)
private theorem ready54_9 : Cover 54 9 := single (by decide +kernel)
private theorem ready54_10 : Cover 54 10 := single (by decide +kernel)
private theorem ready54_11 : Cover 54 11 := single (by decide +kernel)
private theorem ready54_12 : Cover 54 12 := single (by decide +kernel)
private theorem ready54_13 : Cover 54 13 := single (by decide +kernel)
private theorem ready54_14 : Cover 54 14 := single (by decide +kernel)
private theorem ready54_15 : Cover 54 15 := single (by decide +kernel)
private theorem ready54_16 : Cover 54 16 := single (by decide +kernel)
private theorem ready54_17 : Cover 54 17 := single (by decide +kernel)
private theorem ready54_18 : Cover 54 18 := single (by decide +kernel)
private theorem ready54_19 : Cover 54 19 := single (by decide +kernel)
private theorem ready54_20 : Cover 54 20 := single (by decide +kernel)
private theorem ready54_21 : Cover 54 21 := single (by decide +kernel)
private theorem ready54_22 : Cover 54 22 := single (by decide +kernel)
private theorem ready54_23 : Cover 54 23 := single (by decide +kernel)
private theorem ready54_24 : Cover 54 24 := single (by decide +kernel)
private theorem ready54_25 : Cover 54 25 := single (by decide +kernel)
private theorem ready54_26 : Cover 54 26 := single (by decide +kernel)
private theorem ready54_27 : Cover 54 27 := single (by decide +kernel)
private theorem ready54_28 : Cover 54 28 := single (by decide +kernel)
private theorem ready54_29 : Cover 54 29 := single (by decide +kernel)
private theorem ready54_30 : Cover 54 30 := single (by decide +kernel)
private theorem ready54_31 : Cover 54 31 := single (by decide +kernel)
theorem keySet54 : AllKeys 54 := by
  intro v hv
  interval_cases v
  · exact ready54_0
  · exact ready54_1
  · exact ready54_2
  · exact ready54_3
  · exact ready54_4
  · exact ready54_5
  · exact ready54_6
  · exact ready54_7
  · exact ready54_8
  · exact ready54_9
  · exact ready54_10
  · exact ready54_11
  · exact ready54_12
  · exact ready54_13
  · exact ready54_14
  · exact ready54_15
  · exact ready54_16
  · exact ready54_17
  · exact ready54_18
  · exact ready54_19
  · exact ready54_20
  · exact ready54_21
  · exact ready54_22
  · exact ready54_23
  · exact ready54_24
  · exact ready54_25
  · exact ready54_26
  · exact ready54_27
  · exact ready54_28
  · exact ready54_29
  · exact ready54_30
  · exact ready54_31
#print axioms keySet54

end SparsePowers.FrontJoin.Triangle.Direct
