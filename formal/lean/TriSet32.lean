import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready32_0 : Cover 32 0 := single (by decide +kernel)
private theorem ready32_1 : Cover 32 1 := single (by decide +kernel)
private theorem ready32_2 : Cover 32 2 := single (by decide +kernel)
private theorem ready32_3 : Cover 32 3 := single (by decide +kernel)
private theorem ready32_4 : Cover 32 4 := single (by decide +kernel)
private theorem ready32_5 : Cover 32 5 := single (by decide +kernel)
private theorem ready32_6 : Cover 32 6 := single (by decide +kernel)
private theorem ready32_7 : Cover 32 7 := single (by decide +kernel)
private theorem ready32_8 : Cover 32 8 := single (by decide +kernel)
private theorem ready32_9 : Cover 32 9 := single (by decide +kernel)
private theorem ready32_10 : Cover 32 10 := single (by decide +kernel)
private theorem ready32_11 : Cover 32 11 := single (by decide +kernel)
private theorem ready32_12 : Cover 32 12 := single (by decide +kernel)
private theorem ready32_13 : Cover 32 13 := single (by decide +kernel)
private theorem ready32_14 : Cover 32 14 := single (by decide +kernel)
private theorem ready32_15 : Cover 32 15 := single (by decide +kernel)
private theorem ready32_16 : Cover 32 16 := single (by decide +kernel)
private theorem ready32_17 : Cover 32 17 := single (by decide +kernel)
private theorem ready32_18 : Cover 32 18 := single (by decide +kernel)
private theorem ready32_19 : Cover 32 19 := single (by decide +kernel)
private theorem ready32_20 : Cover 32 20 := single (by decide +kernel)
private theorem ready32_21 : Cover 32 21 := single (by decide +kernel)
private theorem ready32_22 : Cover 32 22 := single (by decide +kernel)
private theorem ready32_23 : Cover 32 23 := single (by decide +kernel)
private theorem ready32_24 : Cover 32 24 := single (by decide +kernel)
private theorem ready32_25 : Cover 32 25 := single (by decide +kernel)
private theorem ready32_26 : Cover 32 26 := single (by decide +kernel)
private theorem ready32_27 : Cover 32 27 := single (by decide +kernel)
private theorem ready32_28 : Cover 32 28 := single (by decide +kernel)
private theorem ready32_29 : Cover 32 29 := single (by decide +kernel)
private theorem ready32_30 : Cover 32 30 := single (by decide +kernel)
private theorem ready32_31 : Cover 32 31 := single (by decide +kernel)
theorem keySet32 : AllKeys 32 := by
  intro v hv
  interval_cases v
  · exact ready32_0
  · exact ready32_1
  · exact ready32_2
  · exact ready32_3
  · exact ready32_4
  · exact ready32_5
  · exact ready32_6
  · exact ready32_7
  · exact ready32_8
  · exact ready32_9
  · exact ready32_10
  · exact ready32_11
  · exact ready32_12
  · exact ready32_13
  · exact ready32_14
  · exact ready32_15
  · exact ready32_16
  · exact ready32_17
  · exact ready32_18
  · exact ready32_19
  · exact ready32_20
  · exact ready32_21
  · exact ready32_22
  · exact ready32_23
  · exact ready32_24
  · exact ready32_25
  · exact ready32_26
  · exact ready32_27
  · exact ready32_28
  · exact ready32_29
  · exact ready32_30
  · exact ready32_31
#print axioms keySet32

private theorem ready33_0 : Cover 33 0 := single (by decide +kernel)
private theorem ready33_1 : Cover 33 1 := single (by decide +kernel)
private theorem ready33_2 : Cover 33 2 := single (by decide +kernel)
private theorem ready33_3 : Cover 33 3 := single (by decide +kernel)
private theorem ready33_4 : Cover 33 4 := single (by decide +kernel)
private theorem ready33_5 : Cover 33 5 := single (by decide +kernel)
private theorem ready33_6 : Cover 33 6 := single (by decide +kernel)
private theorem ready33_7 : Cover 33 7 := single (by decide +kernel)
private theorem ready33_8 : Cover 33 8 := single (by decide +kernel)
private theorem ready33_9 : Cover 33 9 := single (by decide +kernel)
private theorem ready33_10 : Cover 33 10 := single (by decide +kernel)
private theorem ready33_11 : Cover 33 11 := single (by decide +kernel)
private theorem ready33_12 : Cover 33 12 := single (by decide +kernel)
private theorem ready33_13 : Cover 33 13 := single (by decide +kernel)
private theorem ready33_14 : Cover 33 14 := single (by decide +kernel)
private theorem ready33_15 : Cover 33 15 := single (by decide +kernel)
private theorem ready33_16 : Cover 33 16 := single (by decide +kernel)
private theorem ready33_17 : Cover 33 17 := single (by decide +kernel)
private theorem ready33_18 : Cover 33 18 := single (by decide +kernel)
private theorem ready33_19 : Cover 33 19 := single (by decide +kernel)
private theorem ready33_20 : Cover 33 20 := single (by decide +kernel)
private theorem ready33_21 : Cover 33 21 := single (by decide +kernel)
private theorem ready33_22 : Cover 33 22 := single (by decide +kernel)
private theorem ready33_23 : Cover 33 23 := single (by decide +kernel)
private theorem ready33_24 : Cover 33 24 := single (by decide +kernel)
private theorem ready33_25 : Cover 33 25 := single (by decide +kernel)
private theorem ready33_26 : Cover 33 26 := single (by decide +kernel)
private theorem ready33_27 : Cover 33 27 := single (by decide +kernel)
private theorem ready33_28 : Cover 33 28 := single (by decide +kernel)
private theorem ready33_29 : Cover 33 29 := single (by decide +kernel)
private theorem ready33_30 : Cover 33 30 := single (by decide +kernel)
private theorem ready33_31 : Cover 33 31 := single (by decide +kernel)
theorem keySet33 : AllKeys 33 := by
  intro v hv
  interval_cases v
  · exact ready33_0
  · exact ready33_1
  · exact ready33_2
  · exact ready33_3
  · exact ready33_4
  · exact ready33_5
  · exact ready33_6
  · exact ready33_7
  · exact ready33_8
  · exact ready33_9
  · exact ready33_10
  · exact ready33_11
  · exact ready33_12
  · exact ready33_13
  · exact ready33_14
  · exact ready33_15
  · exact ready33_16
  · exact ready33_17
  · exact ready33_18
  · exact ready33_19
  · exact ready33_20
  · exact ready33_21
  · exact ready33_22
  · exact ready33_23
  · exact ready33_24
  · exact ready33_25
  · exact ready33_26
  · exact ready33_27
  · exact ready33_28
  · exact ready33_29
  · exact ready33_30
  · exact ready33_31
#print axioms keySet33

private theorem ready34_0 : Cover 34 0 := single (by decide +kernel)
private theorem ready34_1 : Cover 34 1 := single (by decide +kernel)
private theorem ready34_2 : Cover 34 2 := single (by decide +kernel)
private theorem ready34_3 : Cover 34 3 := single (by decide +kernel)
private theorem ready34_4 : Cover 34 4 := single (by decide +kernel)
private theorem ready34_5 : Cover 34 5 := single (by decide +kernel)
private theorem ready34_6 : Cover 34 6 := single (by decide +kernel)
private theorem ready34_7 : Cover 34 7 := single (by decide +kernel)
private theorem ready34_8 : Cover 34 8 := single (by decide +kernel)
private theorem ready34_9 : Cover 34 9 := single (by decide +kernel)
private theorem ready34_10 : Cover 34 10 := single (by decide +kernel)
private theorem ready34_11 : Cover 34 11 := single (by decide +kernel)
private theorem ready34_12 : Cover 34 12 := single (by decide +kernel)
private theorem ready34_13 : Cover 34 13 := single (by decide +kernel)
private theorem ready34_14 : Cover 34 14 := single (by decide +kernel)
private theorem ready34_15 : Cover 34 15 := single (by decide +kernel)
private theorem ready34_16 : Cover 34 16 := single (by decide +kernel)
private theorem ready34_17 : Cover 34 17 := single (by decide +kernel)
private theorem ready34_18 : Cover 34 18 := single (by decide +kernel)
private theorem ready34_19 : Cover 34 19 := single (by decide +kernel)
private theorem ready34_20 : Cover 34 20 := single (by decide +kernel)
private theorem ready34_21 : Cover 34 21 := single (by decide +kernel)
private theorem ready34_22 : Cover 34 22 := single (by decide +kernel)
private theorem ready34_23 : Cover 34 23 := single (by decide +kernel)
private theorem ready34_24 : Cover 34 24 := single (by decide +kernel)
private theorem ready34_25 : Cover 34 25 := single (by decide +kernel)
private theorem ready34_26 : Cover 34 26 := single (by decide +kernel)
private theorem ready34_27 : Cover 34 27 := single (by decide +kernel)
private theorem ready34_28 : Cover 34 28 := single (by decide +kernel)
private theorem ready34_29 : Cover 34 29 := single (by decide +kernel)
private theorem ready34_30 : Cover 34 30 := single (by decide +kernel)
private theorem ready34_31 : Cover 34 31 := single (by decide +kernel)
theorem keySet34 : AllKeys 34 := by
  intro v hv
  interval_cases v
  · exact ready34_0
  · exact ready34_1
  · exact ready34_2
  · exact ready34_3
  · exact ready34_4
  · exact ready34_5
  · exact ready34_6
  · exact ready34_7
  · exact ready34_8
  · exact ready34_9
  · exact ready34_10
  · exact ready34_11
  · exact ready34_12
  · exact ready34_13
  · exact ready34_14
  · exact ready34_15
  · exact ready34_16
  · exact ready34_17
  · exact ready34_18
  · exact ready34_19
  · exact ready34_20
  · exact ready34_21
  · exact ready34_22
  · exact ready34_23
  · exact ready34_24
  · exact ready34_25
  · exact ready34_26
  · exact ready34_27
  · exact ready34_28
  · exact ready34_29
  · exact ready34_30
  · exact ready34_31
#print axioms keySet34

private theorem ready35_0 : Cover 35 0 := single (by decide +kernel)
private theorem ready35_1 : Cover 35 1 := single (by decide +kernel)
private theorem ready35_2 : Cover 35 2 := single (by decide +kernel)
private theorem ready35_3 : Cover 35 3 := single (by decide +kernel)
private theorem ready35_4 : Cover 35 4 := single (by decide +kernel)
private theorem ready35_5 : Cover 35 5 := single (by decide +kernel)
private theorem ready35_6 : Cover 35 6 := single (by decide +kernel)
private theorem ready35_7 : Cover 35 7 := single (by decide +kernel)
private theorem ready35_8 : Cover 35 8 := single (by decide +kernel)
private theorem ready35_9 : Cover 35 9 := single (by decide +kernel)
private theorem ready35_10 : Cover 35 10 := single (by decide +kernel)
private theorem ready35_11 : Cover 35 11 := single (by decide +kernel)
private theorem ready35_12 : Cover 35 12 := single (by decide +kernel)
private theorem ready35_13 : Cover 35 13 := single (by decide +kernel)
private theorem ready35_14 : Cover 35 14 := single (by decide +kernel)
private theorem ready35_15 : Cover 35 15 := single (by decide +kernel)
private theorem ready35_16 : Cover 35 16 := single (by decide +kernel)
private theorem ready35_17 : Cover 35 17 := single (by decide +kernel)
private theorem ready35_18 : Cover 35 18 := single (by decide +kernel)
private theorem ready35_19 : Cover 35 19 := single (by decide +kernel)
private theorem ready35_20 : Cover 35 20 := single (by decide +kernel)
private theorem ready35_21 : Cover 35 21 := single (by decide +kernel)
private theorem ready35_22 : Cover 35 22 := single (by decide +kernel)
private theorem ready35_23 : Cover 35 23 := single (by decide +kernel)
private theorem ready35_24 : Cover 35 24 := single (by decide +kernel)
private theorem ready35_25 : Cover 35 25 := single (by decide +kernel)
private theorem ready35_26 : Cover 35 26 := single (by decide +kernel)
private theorem ready35_27 : Cover 35 27 := single (by decide +kernel)
private theorem ready35_28 : Cover 35 28 := single (by decide +kernel)
private theorem ready35_29 : Cover 35 29 := single (by decide +kernel)
private theorem ready35_30 : Cover 35 30 := single (by decide +kernel)
private theorem ready35_31 : Cover 35 31 := single (by decide +kernel)
theorem keySet35 : AllKeys 35 := by
  intro v hv
  interval_cases v
  · exact ready35_0
  · exact ready35_1
  · exact ready35_2
  · exact ready35_3
  · exact ready35_4
  · exact ready35_5
  · exact ready35_6
  · exact ready35_7
  · exact ready35_8
  · exact ready35_9
  · exact ready35_10
  · exact ready35_11
  · exact ready35_12
  · exact ready35_13
  · exact ready35_14
  · exact ready35_15
  · exact ready35_16
  · exact ready35_17
  · exact ready35_18
  · exact ready35_19
  · exact ready35_20
  · exact ready35_21
  · exact ready35_22
  · exact ready35_23
  · exact ready35_24
  · exact ready35_25
  · exact ready35_26
  · exact ready35_27
  · exact ready35_28
  · exact ready35_29
  · exact ready35_30
  · exact ready35_31
#print axioms keySet35

end SparsePowers.FrontJoin.Triangle.Direct
