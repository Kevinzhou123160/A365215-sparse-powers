import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready24_0 : Cover 24 0 := single (by decide +kernel)
private theorem ready24_1 : Cover 24 1 := single (by decide +kernel)
private theorem ready24_2 : Cover 24 2 := single (by decide +kernel)
private theorem ready24_3 : Cover 24 3 := single (by decide +kernel)
private theorem ready24_4 : Cover 24 4 := single (by decide +kernel)
private theorem ready24_5 : Cover 24 5 := single (by decide +kernel)
private theorem ready24_6 : Cover 24 6 := single (by decide +kernel)
private theorem ready24_7 : Cover 24 7 := single (by decide +kernel)
private theorem ready24_8 : Cover 24 8 := single (by decide +kernel)
private theorem ready24_9 : Cover 24 9 := single (by decide +kernel)
private theorem ready24_10 : Cover 24 10 := single (by decide +kernel)
private theorem ready24_11 : Cover 24 11 := single (by decide +kernel)
private theorem ready24_12 : Cover 24 12 := single (by decide +kernel)
private theorem ready24_13 : Cover 24 13 := single (by decide +kernel)
private theorem ready24_14 : Cover 24 14 := single (by decide +kernel)
private theorem ready24_15 : Cover 24 15 := single (by decide +kernel)
private theorem ready24_16 : Cover 24 16 := single (by decide +kernel)
private theorem ready24_17 : Cover 24 17 := single (by decide +kernel)
private theorem ready24_18 : Cover 24 18 := single (by decide +kernel)
private theorem ready24_19 : Cover 24 19 := single (by decide +kernel)
private theorem ready24_20 : Cover 24 20 := single (by decide +kernel)
private theorem ready24_21 : Cover 24 21 := single (by decide +kernel)
private theorem ready24_22 : Cover 24 22 := single (by decide +kernel)
private theorem ready24_23 : Cover 24 23 := single (by decide +kernel)
private theorem ready24_24 : Cover 24 24 := single (by decide +kernel)
private theorem ready24_25 : Cover 24 25 := single (by decide +kernel)
private theorem ready24_26 : Cover 24 26 := single (by decide +kernel)
private theorem ready24_27 : Cover 24 27 := single (by decide +kernel)
private theorem ready24_28 : Cover 24 28 := single (by decide +kernel)
private theorem ready24_29 : Cover 24 29 := single (by decide +kernel)
private theorem ready24_30 : Cover 24 30 := single (by decide +kernel)
private theorem ready24_31 : Cover 24 31 := single (by decide +kernel)
theorem keySet24 : AllKeys 24 := by
  intro v hv
  interval_cases v
  · exact ready24_0
  · exact ready24_1
  · exact ready24_2
  · exact ready24_3
  · exact ready24_4
  · exact ready24_5
  · exact ready24_6
  · exact ready24_7
  · exact ready24_8
  · exact ready24_9
  · exact ready24_10
  · exact ready24_11
  · exact ready24_12
  · exact ready24_13
  · exact ready24_14
  · exact ready24_15
  · exact ready24_16
  · exact ready24_17
  · exact ready24_18
  · exact ready24_19
  · exact ready24_20
  · exact ready24_21
  · exact ready24_22
  · exact ready24_23
  · exact ready24_24
  · exact ready24_25
  · exact ready24_26
  · exact ready24_27
  · exact ready24_28
  · exact ready24_29
  · exact ready24_30
  · exact ready24_31
#print axioms keySet24

private theorem ready25_0 : Cover 25 0 := single (by decide +kernel)
private theorem ready25_1 : Cover 25 1 := single (by decide +kernel)
private theorem ready25_2 : Cover 25 2 := single (by decide +kernel)
private theorem ready25_3 : Cover 25 3 := single (by decide +kernel)
private theorem ready25_4 : Cover 25 4 := single (by decide +kernel)
private theorem ready25_5 : Cover 25 5 := single (by decide +kernel)
private theorem ready25_6 : Cover 25 6 := single (by decide +kernel)
private theorem ready25_7 : Cover 25 7 := single (by decide +kernel)
private theorem ready25_8 : Cover 25 8 := single (by decide +kernel)
private theorem ready25_9 : Cover 25 9 := single (by decide +kernel)
private theorem ready25_10 : Cover 25 10 := single (by decide +kernel)
private theorem ready25_11 : Cover 25 11 := single (by decide +kernel)
private theorem ready25_12 : Cover 25 12 := single (by decide +kernel)
private theorem ready25_13 : Cover 25 13 := single (by decide +kernel)
private theorem ready25_14 : Cover 25 14 := single (by decide +kernel)
private theorem ready25_15 : Cover 25 15 := single (by decide +kernel)
private theorem ready25_16 : Cover 25 16 := single (by decide +kernel)
private theorem ready25_17 : Cover 25 17 := single (by decide +kernel)
private theorem ready25_18 : Cover 25 18 := single (by decide +kernel)
private theorem ready25_19 : Cover 25 19 := single (by decide +kernel)
private theorem ready25_20 : Cover 25 20 := single (by decide +kernel)
private theorem ready25_21 : Cover 25 21 := single (by decide +kernel)
private theorem ready25_22 : Cover 25 22 := single (by decide +kernel)
private theorem ready25_23 : Cover 25 23 := single (by decide +kernel)
private theorem ready25_24 : Cover 25 24 := single (by decide +kernel)
private theorem ready25_25 : Cover 25 25 := single (by decide +kernel)
private theorem ready25_26 : Cover 25 26 := single (by decide +kernel)
private theorem ready25_27 : Cover 25 27 := single (by decide +kernel)
private theorem ready25_28 : Cover 25 28 := single (by decide +kernel)
private theorem ready25_29 : Cover 25 29 := single (by decide +kernel)
private theorem ready25_30 : Cover 25 30 := single (by decide +kernel)
private theorem ready25_31 : Cover 25 31 := single (by decide +kernel)
theorem keySet25 : AllKeys 25 := by
  intro v hv
  interval_cases v
  · exact ready25_0
  · exact ready25_1
  · exact ready25_2
  · exact ready25_3
  · exact ready25_4
  · exact ready25_5
  · exact ready25_6
  · exact ready25_7
  · exact ready25_8
  · exact ready25_9
  · exact ready25_10
  · exact ready25_11
  · exact ready25_12
  · exact ready25_13
  · exact ready25_14
  · exact ready25_15
  · exact ready25_16
  · exact ready25_17
  · exact ready25_18
  · exact ready25_19
  · exact ready25_20
  · exact ready25_21
  · exact ready25_22
  · exact ready25_23
  · exact ready25_24
  · exact ready25_25
  · exact ready25_26
  · exact ready25_27
  · exact ready25_28
  · exact ready25_29
  · exact ready25_30
  · exact ready25_31
#print axioms keySet25

private theorem ready26_0 : Cover 26 0 := single (by decide +kernel)
private theorem ready26_1 : Cover 26 1 := single (by decide +kernel)
private theorem ready26_2 : Cover 26 2 := single (by decide +kernel)
private theorem ready26_3 : Cover 26 3 := single (by decide +kernel)
private theorem ready26_4 : Cover 26 4 := single (by decide +kernel)
private theorem ready26_5 : Cover 26 5 := single (by decide +kernel)
private theorem ready26_6 : Cover 26 6 := single (by decide +kernel)
private theorem ready26_7 : Cover 26 7 := single (by decide +kernel)
private theorem ready26_8 : Cover 26 8 := single (by decide +kernel)
private theorem ready26_9 : Cover 26 9 := single (by decide +kernel)
private theorem ready26_10 : Cover 26 10 := single (by decide +kernel)
private theorem ready26_11 : Cover 26 11 := single (by decide +kernel)
private theorem ready26_12 : Cover 26 12 := single (by decide +kernel)
private theorem ready26_13 : Cover 26 13 := single (by decide +kernel)
private theorem ready26_14 : Cover 26 14 := single (by decide +kernel)
private theorem ready26_15 : Cover 26 15 := single (by decide +kernel)
private theorem ready26_16 : Cover 26 16 := single (by decide +kernel)
private theorem ready26_17 : Cover 26 17 := single (by decide +kernel)
private theorem ready26_18 : Cover 26 18 := single (by decide +kernel)
private theorem ready26_19 : Cover 26 19 := single (by decide +kernel)
private theorem ready26_20 : Cover 26 20 := single (by decide +kernel)
private theorem ready26_21 : Cover 26 21 := single (by decide +kernel)
private theorem ready26_22 : Cover 26 22 := single (by decide +kernel)
private theorem ready26_23 : Cover 26 23 := single (by decide +kernel)
private theorem ready26_24 : Cover 26 24 := single (by decide +kernel)
private theorem ready26_25 : Cover 26 25 := single (by decide +kernel)
private theorem ready26_26 : Cover 26 26 := single (by decide +kernel)
private theorem ready26_27 : Cover 26 27 := single (by decide +kernel)
private theorem ready26_28 : Cover 26 28 := single (by decide +kernel)
private theorem ready26_29 : Cover 26 29 := single (by decide +kernel)
private theorem ready26_30 : Cover 26 30 := single (by decide +kernel)
private theorem ready26_31 : Cover 26 31 := single (by decide +kernel)
theorem keySet26 : AllKeys 26 := by
  intro v hv
  interval_cases v
  · exact ready26_0
  · exact ready26_1
  · exact ready26_2
  · exact ready26_3
  · exact ready26_4
  · exact ready26_5
  · exact ready26_6
  · exact ready26_7
  · exact ready26_8
  · exact ready26_9
  · exact ready26_10
  · exact ready26_11
  · exact ready26_12
  · exact ready26_13
  · exact ready26_14
  · exact ready26_15
  · exact ready26_16
  · exact ready26_17
  · exact ready26_18
  · exact ready26_19
  · exact ready26_20
  · exact ready26_21
  · exact ready26_22
  · exact ready26_23
  · exact ready26_24
  · exact ready26_25
  · exact ready26_26
  · exact ready26_27
  · exact ready26_28
  · exact ready26_29
  · exact ready26_30
  · exact ready26_31
#print axioms keySet26

private theorem ready27_0 : Cover 27 0 := single (by decide +kernel)
private theorem ready27_1 : Cover 27 1 := single (by decide +kernel)
private theorem ready27_2 : Cover 27 2 := single (by decide +kernel)
private theorem ready27_3 : Cover 27 3 := single (by decide +kernel)
private theorem ready27_4 : Cover 27 4 := single (by decide +kernel)
private theorem ready27_5 : Cover 27 5 := single (by decide +kernel)
private theorem ready27_6 : Cover 27 6 := single (by decide +kernel)
private theorem ready27_7 : Cover 27 7 := single (by decide +kernel)
private theorem ready27_8 : Cover 27 8 := single (by decide +kernel)
private theorem ready27_9 : Cover 27 9 := single (by decide +kernel)
private theorem ready27_10 : Cover 27 10 := single (by decide +kernel)
private theorem ready27_11 : Cover 27 11 := single (by decide +kernel)
private theorem ready27_12 : Cover 27 12 := single (by decide +kernel)
private theorem ready27_13 : Cover 27 13 := single (by decide +kernel)
private theorem ready27_14 : Cover 27 14 := single (by decide +kernel)
private theorem ready27_15 : Cover 27 15 := single (by decide +kernel)
private theorem ready27_16 : Cover 27 16 := single (by decide +kernel)
private theorem ready27_17 : Cover 27 17 := single (by decide +kernel)
private theorem ready27_18 : Cover 27 18 := single (by decide +kernel)
private theorem ready27_19 : Cover 27 19 := single (by decide +kernel)
private theorem ready27_20 : Cover 27 20 := single (by decide +kernel)
private theorem ready27_21 : Cover 27 21 := single (by decide +kernel)
private theorem ready27_22 : Cover 27 22 := single (by decide +kernel)
private theorem ready27_23 : Cover 27 23 := single (by decide +kernel)
private theorem ready27_24 : Cover 27 24 := single (by decide +kernel)
private theorem ready27_25 : Cover 27 25 := single (by decide +kernel)
private theorem ready27_26 : Cover 27 26 := single (by decide +kernel)
private theorem ready27_27 : Cover 27 27 := single (by decide +kernel)
private theorem ready27_28 : Cover 27 28 := single (by decide +kernel)
private theorem ready27_29 : Cover 27 29 := single (by decide +kernel)
private theorem ready27_30 : Cover 27 30 := single (by decide +kernel)
private theorem ready27_31 : Cover 27 31 := single (by decide +kernel)
theorem keySet27 : AllKeys 27 := by
  intro v hv
  interval_cases v
  · exact ready27_0
  · exact ready27_1
  · exact ready27_2
  · exact ready27_3
  · exact ready27_4
  · exact ready27_5
  · exact ready27_6
  · exact ready27_7
  · exact ready27_8
  · exact ready27_9
  · exact ready27_10
  · exact ready27_11
  · exact ready27_12
  · exact ready27_13
  · exact ready27_14
  · exact ready27_15
  · exact ready27_16
  · exact ready27_17
  · exact ready27_18
  · exact ready27_19
  · exact ready27_20
  · exact ready27_21
  · exact ready27_22
  · exact ready27_23
  · exact ready27_24
  · exact ready27_25
  · exact ready27_26
  · exact ready27_27
  · exact ready27_28
  · exact ready27_29
  · exact ready27_30
  · exact ready27_31
#print axioms keySet27

end SparsePowers.FrontJoin.Triangle.Direct
