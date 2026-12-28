import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready20_0 : Cover 20 0 := single (by decide +kernel)
private theorem ready20_1 : Cover 20 1 := single (by decide +kernel)
private theorem ready20_2 : Cover 20 2 := single (by decide +kernel)
private theorem ready20_3 : Cover 20 3 := single (by decide +kernel)
private theorem ready20_4 : Cover 20 4 := single (by decide +kernel)
private theorem ready20_5 : Cover 20 5 := single (by decide +kernel)
private theorem ready20_6 : Cover 20 6 := single (by decide +kernel)
private theorem ready20_7 : Cover 20 7 := single (by decide +kernel)
private theorem ready20_8 : Cover 20 8 := single (by decide +kernel)
private theorem ready20_9 : Cover 20 9 := single (by decide +kernel)
private theorem ready20_10 : Cover 20 10 := single (by decide +kernel)
private theorem ready20_11 : Cover 20 11 := single (by decide +kernel)
private theorem ready20_12 : Cover 20 12 := single (by decide +kernel)
private theorem ready20_13 : Cover 20 13 := single (by decide +kernel)
private theorem ready20_14 : Cover 20 14 := single (by decide +kernel)
private theorem ready20_15 : Cover 20 15 := single (by decide +kernel)
private theorem ready20_16 : Cover 20 16 := single (by decide +kernel)
private theorem ready20_17 : Cover 20 17 := single (by decide +kernel)
private theorem ready20_18 : Cover 20 18 := single (by decide +kernel)
private theorem ready20_19 : Cover 20 19 := single (by decide +kernel)
private theorem ready20_20 : Cover 20 20 := single (by decide +kernel)
private theorem ready20_21 : Cover 20 21 := single (by decide +kernel)
private theorem ready20_22 : Cover 20 22 := single (by decide +kernel)
private theorem ready20_23 : Cover 20 23 := single (by decide +kernel)
private theorem ready20_24 : Cover 20 24 := single (by decide +kernel)
private theorem ready20_25 : Cover 20 25 := single (by decide +kernel)
private theorem ready20_26 : Cover 20 26 := single (by decide +kernel)
private theorem ready20_27 : Cover 20 27 := single (by decide +kernel)
private theorem ready20_28 : Cover 20 28 := single (by decide +kernel)
private theorem ready20_29 : Cover 20 29 := single (by decide +kernel)
private theorem ready20_30 : Cover 20 30 := single (by decide +kernel)
private theorem ready20_31 : Cover 20 31 := single (by decide +kernel)
theorem keySet20 : AllKeys 20 := by
  intro v hv
  interval_cases v
  · exact ready20_0
  · exact ready20_1
  · exact ready20_2
  · exact ready20_3
  · exact ready20_4
  · exact ready20_5
  · exact ready20_6
  · exact ready20_7
  · exact ready20_8
  · exact ready20_9
  · exact ready20_10
  · exact ready20_11
  · exact ready20_12
  · exact ready20_13
  · exact ready20_14
  · exact ready20_15
  · exact ready20_16
  · exact ready20_17
  · exact ready20_18
  · exact ready20_19
  · exact ready20_20
  · exact ready20_21
  · exact ready20_22
  · exact ready20_23
  · exact ready20_24
  · exact ready20_25
  · exact ready20_26
  · exact ready20_27
  · exact ready20_28
  · exact ready20_29
  · exact ready20_30
  · exact ready20_31
#print axioms keySet20

private theorem ready21_0 : Cover 21 0 := single (by decide +kernel)
private theorem ready21_1 : Cover 21 1 := single (by decide +kernel)
private theorem ready21_2 : Cover 21 2 := single (by decide +kernel)
private theorem ready21_3 : Cover 21 3 := single (by decide +kernel)
private theorem ready21_4 : Cover 21 4 := single (by decide +kernel)
private theorem ready21_5 : Cover 21 5 := single (by decide +kernel)
private theorem ready21_6 : Cover 21 6 := single (by decide +kernel)
private theorem ready21_7 : Cover 21 7 := single (by decide +kernel)
private theorem ready21_8 : Cover 21 8 := single (by decide +kernel)
private theorem ready21_9 : Cover 21 9 := single (by decide +kernel)
private theorem ready21_10 : Cover 21 10 := single (by decide +kernel)
private theorem ready21_11 : Cover 21 11 := single (by decide +kernel)
private theorem ready21_12 : Cover 21 12 := single (by decide +kernel)
private theorem ready21_13 : Cover 21 13 := single (by decide +kernel)
private theorem ready21_14 : Cover 21 14 := single (by decide +kernel)
private theorem ready21_15 : Cover 21 15 := single (by decide +kernel)
private theorem ready21_16 : Cover 21 16 := single (by decide +kernel)
private theorem ready21_17 : Cover 21 17 := single (by decide +kernel)
private theorem ready21_18 : Cover 21 18 := single (by decide +kernel)
private theorem ready21_19 : Cover 21 19 := single (by decide +kernel)
private theorem ready21_20 : Cover 21 20 := single (by decide +kernel)
private theorem ready21_21 : Cover 21 21 := single (by decide +kernel)
private theorem ready21_22 : Cover 21 22 := single (by decide +kernel)
private theorem ready21_23 : Cover 21 23 := single (by decide +kernel)
private theorem ready21_24 : Cover 21 24 := single (by decide +kernel)
private theorem ready21_25 : Cover 21 25 := single (by decide +kernel)
private theorem ready21_26 : Cover 21 26 := single (by decide +kernel)
private theorem ready21_27 : Cover 21 27 := single (by decide +kernel)
private theorem ready21_28 : Cover 21 28 := single (by decide +kernel)
private theorem ready21_29 : Cover 21 29 := single (by decide +kernel)
private theorem ready21_30 : Cover 21 30 := single (by decide +kernel)
private theorem ready21_31 : Cover 21 31 := single (by decide +kernel)
theorem keySet21 : AllKeys 21 := by
  intro v hv
  interval_cases v
  · exact ready21_0
  · exact ready21_1
  · exact ready21_2
  · exact ready21_3
  · exact ready21_4
  · exact ready21_5
  · exact ready21_6
  · exact ready21_7
  · exact ready21_8
  · exact ready21_9
  · exact ready21_10
  · exact ready21_11
  · exact ready21_12
  · exact ready21_13
  · exact ready21_14
  · exact ready21_15
  · exact ready21_16
  · exact ready21_17
  · exact ready21_18
  · exact ready21_19
  · exact ready21_20
  · exact ready21_21
  · exact ready21_22
  · exact ready21_23
  · exact ready21_24
  · exact ready21_25
  · exact ready21_26
  · exact ready21_27
  · exact ready21_28
  · exact ready21_29
  · exact ready21_30
  · exact ready21_31
#print axioms keySet21

private theorem ready22_0 : Cover 22 0 := single (by decide +kernel)
private theorem ready22_1 : Cover 22 1 := single (by decide +kernel)
private theorem ready22_2 : Cover 22 2 := single (by decide +kernel)
private theorem ready22_3 : Cover 22 3 := single (by decide +kernel)
private theorem ready22_4 : Cover 22 4 := single (by decide +kernel)
private theorem ready22_5 : Cover 22 5 := single (by decide +kernel)
private theorem ready22_6 : Cover 22 6 := single (by decide +kernel)
private theorem ready22_7 : Cover 22 7 := single (by decide +kernel)
private theorem ready22_8 : Cover 22 8 := single (by decide +kernel)
private theorem ready22_9 : Cover 22 9 := single (by decide +kernel)
private theorem ready22_10 : Cover 22 10 := single (by decide +kernel)
private theorem ready22_11 : Cover 22 11 := single (by decide +kernel)
private theorem ready22_12 : Cover 22 12 := single (by decide +kernel)
private theorem ready22_13 : Cover 22 13 := single (by decide +kernel)
private theorem ready22_14 : Cover 22 14 := single (by decide +kernel)
private theorem ready22_15 : Cover 22 15 := single (by decide +kernel)
private theorem ready22_16 : Cover 22 16 := single (by decide +kernel)
private theorem ready22_17 : Cover 22 17 := single (by decide +kernel)
private theorem ready22_18 : Cover 22 18 := single (by decide +kernel)
private theorem ready22_19 : Cover 22 19 := single (by decide +kernel)
private theorem ready22_20 : Cover 22 20 := single (by decide +kernel)
private theorem ready22_21 : Cover 22 21 := single (by decide +kernel)
private theorem ready22_22 : Cover 22 22 := single (by decide +kernel)
private theorem ready22_23 : Cover 22 23 := single (by decide +kernel)
private theorem ready22_24 : Cover 22 24 := single (by decide +kernel)
private theorem ready22_25 : Cover 22 25 := single (by decide +kernel)
private theorem ready22_26 : Cover 22 26 := single (by decide +kernel)
private theorem ready22_27 : Cover 22 27 := single (by decide +kernel)
private theorem ready22_28 : Cover 22 28 := single (by decide +kernel)
private theorem ready22_29 : Cover 22 29 := single (by decide +kernel)
private theorem ready22_30 : Cover 22 30 := single (by decide +kernel)
private theorem ready22_31 : Cover 22 31 := single (by decide +kernel)
theorem keySet22 : AllKeys 22 := by
  intro v hv
  interval_cases v
  · exact ready22_0
  · exact ready22_1
  · exact ready22_2
  · exact ready22_3
  · exact ready22_4
  · exact ready22_5
  · exact ready22_6
  · exact ready22_7
  · exact ready22_8
  · exact ready22_9
  · exact ready22_10
  · exact ready22_11
  · exact ready22_12
  · exact ready22_13
  · exact ready22_14
  · exact ready22_15
  · exact ready22_16
  · exact ready22_17
  · exact ready22_18
  · exact ready22_19
  · exact ready22_20
  · exact ready22_21
  · exact ready22_22
  · exact ready22_23
  · exact ready22_24
  · exact ready22_25
  · exact ready22_26
  · exact ready22_27
  · exact ready22_28
  · exact ready22_29
  · exact ready22_30
  · exact ready22_31
#print axioms keySet22

private theorem ready23_0 : Cover 23 0 := single (by decide +kernel)
private theorem ready23_1 : Cover 23 1 := single (by decide +kernel)
private theorem ready23_2 : Cover 23 2 := single (by decide +kernel)
private theorem ready23_3 : Cover 23 3 := single (by decide +kernel)
private theorem ready23_4 : Cover 23 4 := single (by decide +kernel)
private theorem ready23_5 : Cover 23 5 := single (by decide +kernel)
private theorem ready23_6 : Cover 23 6 := single (by decide +kernel)
private theorem ready23_7 : Cover 23 7 := single (by decide +kernel)
private theorem ready23_8 : Cover 23 8 := single (by decide +kernel)
private theorem ready23_9 : Cover 23 9 := single (by decide +kernel)
private theorem ready23_10 : Cover 23 10 := single (by decide +kernel)
private theorem ready23_11 : Cover 23 11 := single (by decide +kernel)
private theorem ready23_12 : Cover 23 12 := single (by decide +kernel)
private theorem ready23_13 : Cover 23 13 := single (by decide +kernel)
private theorem ready23_14 : Cover 23 14 := single (by decide +kernel)
private theorem ready23_15 : Cover 23 15 := single (by decide +kernel)
private theorem ready23_16 : Cover 23 16 := single (by decide +kernel)
private theorem ready23_17 : Cover 23 17 := single (by decide +kernel)
private theorem ready23_18 : Cover 23 18 := single (by decide +kernel)
private theorem ready23_19 : Cover 23 19 := single (by decide +kernel)
private theorem ready23_20 : Cover 23 20 := single (by decide +kernel)
private theorem ready23_21 : Cover 23 21 := single (by decide +kernel)
private theorem ready23_22 : Cover 23 22 := single (by decide +kernel)
private theorem ready23_23 : Cover 23 23 := single (by decide +kernel)
private theorem ready23_24 : Cover 23 24 := single (by decide +kernel)
private theorem ready23_25 : Cover 23 25 := single (by decide +kernel)
private theorem ready23_26 : Cover 23 26 := single (by decide +kernel)
private theorem ready23_27 : Cover 23 27 := single (by decide +kernel)
private theorem ready23_28 : Cover 23 28 := single (by decide +kernel)
private theorem ready23_29 : Cover 23 29 := single (by decide +kernel)
private theorem ready23_30 : Cover 23 30 := single (by decide +kernel)
private theorem ready23_31 : Cover 23 31 := single (by decide +kernel)
theorem keySet23 : AllKeys 23 := by
  intro v hv
  interval_cases v
  · exact ready23_0
  · exact ready23_1
  · exact ready23_2
  · exact ready23_3
  · exact ready23_4
  · exact ready23_5
  · exact ready23_6
  · exact ready23_7
  · exact ready23_8
  · exact ready23_9
  · exact ready23_10
  · exact ready23_11
  · exact ready23_12
  · exact ready23_13
  · exact ready23_14
  · exact ready23_15
  · exact ready23_16
  · exact ready23_17
  · exact ready23_18
  · exact ready23_19
  · exact ready23_20
  · exact ready23_21
  · exact ready23_22
  · exact ready23_23
  · exact ready23_24
  · exact ready23_25
  · exact ready23_26
  · exact ready23_27
  · exact ready23_28
  · exact ready23_29
  · exact ready23_30
  · exact ready23_31
#print axioms keySet23

end SparsePowers.FrontJoin.Triangle.Direct
