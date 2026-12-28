import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready8_0 : Cover 8 0 := single (by decide +kernel)
private theorem ready8_1 : Cover 8 1 := single (by decide +kernel)
private theorem ready8_2 : Cover 8 2 := single (by decide +kernel)
private theorem ready8_3 : Cover 8 3 := single (by decide +kernel)
private theorem ready8_4 : Cover 8 4 := single (by decide +kernel)
private theorem ready8_5 : Cover 8 5 := single (by decide +kernel)
private theorem ready8_6 : Cover 8 6 := single (by decide +kernel)
private theorem ready8_7 : Cover 8 7 := single (by decide +kernel)
private theorem ready8_8 : Cover 8 8 := single (by decide +kernel)
private theorem ready8_9 : Cover 8 9 := single (by decide +kernel)
private theorem ready8_10 : Cover 8 10 := single (by decide +kernel)
private theorem ready8_11 : Cover 8 11 := single (by decide +kernel)
private theorem ready8_12 : Cover 8 12 := single (by decide +kernel)
private theorem ready8_13 : Cover 8 13 := single (by decide +kernel)
private theorem ready8_14 : Cover 8 14 := single (by decide +kernel)
private theorem ready8_15 : Cover 8 15 := single (by decide +kernel)
private theorem ready8_16 : Cover 8 16 := single (by decide +kernel)
private theorem ready8_17 : Cover 8 17 := single (by decide +kernel)
private theorem ready8_18 : Cover 8 18 := single (by decide +kernel)
private theorem ready8_19 : Cover 8 19 := single (by decide +kernel)
private theorem ready8_20 : Cover 8 20 := single (by decide +kernel)
private theorem ready8_21 : Cover 8 21 := single (by decide +kernel)
private theorem ready8_22 : Cover 8 22 := single (by decide +kernel)
private theorem ready8_23 : Cover 8 23 := single (by decide +kernel)
private theorem ready8_24 : Cover 8 24 := single (by decide +kernel)
private theorem ready8_25 : Cover 8 25 := single (by decide +kernel)
private theorem ready8_26 : Cover 8 26 := single (by decide +kernel)
private theorem ready8_27 : Cover 8 27 := single (by decide +kernel)
private theorem ready8_28 : Cover 8 28 := single (by decide +kernel)
private theorem ready8_29 : Cover 8 29 := single (by decide +kernel)
private theorem ready8_30 : Cover 8 30 := single (by decide +kernel)
private theorem ready8_31 : Cover 8 31 := single (by decide +kernel)
theorem keySet8 : AllKeys 8 := by
  intro v hv
  interval_cases v
  · exact ready8_0
  · exact ready8_1
  · exact ready8_2
  · exact ready8_3
  · exact ready8_4
  · exact ready8_5
  · exact ready8_6
  · exact ready8_7
  · exact ready8_8
  · exact ready8_9
  · exact ready8_10
  · exact ready8_11
  · exact ready8_12
  · exact ready8_13
  · exact ready8_14
  · exact ready8_15
  · exact ready8_16
  · exact ready8_17
  · exact ready8_18
  · exact ready8_19
  · exact ready8_20
  · exact ready8_21
  · exact ready8_22
  · exact ready8_23
  · exact ready8_24
  · exact ready8_25
  · exact ready8_26
  · exact ready8_27
  · exact ready8_28
  · exact ready8_29
  · exact ready8_30
  · exact ready8_31
#print axioms keySet8

private theorem ready9_0 : Cover 9 0 := single (by decide +kernel)
private theorem ready9_1 : Cover 9 1 := single (by decide +kernel)
private theorem ready9_2 : Cover 9 2 := single (by decide +kernel)
private theorem ready9_3 : Cover 9 3 := single (by decide +kernel)
private theorem ready9_4 : Cover 9 4 := single (by decide +kernel)
private theorem ready9_5 : Cover 9 5 := single (by decide +kernel)
private theorem ready9_6 : Cover 9 6 := single (by decide +kernel)
private theorem ready9_7 : Cover 9 7 := single (by decide +kernel)
private theorem ready9_8 : Cover 9 8 := single (by decide +kernel)
private theorem ready9_9 : Cover 9 9 := single (by decide +kernel)
private theorem ready9_10 : Cover 9 10 := single (by decide +kernel)
private theorem ready9_11 : Cover 9 11 := single (by decide +kernel)
private theorem ready9_12 : Cover 9 12 := single (by decide +kernel)
private theorem ready9_13 : Cover 9 13 := single (by decide +kernel)
private theorem ready9_14 : Cover 9 14 := single (by decide +kernel)
private theorem ready9_15 : Cover 9 15 := single (by decide +kernel)
private theorem ready9_16 : Cover 9 16 := single (by decide +kernel)
private theorem ready9_17 : Cover 9 17 := single (by decide +kernel)
private theorem ready9_18 : Cover 9 18 := single (by decide +kernel)
private theorem ready9_19 : Cover 9 19 := single (by decide +kernel)
private theorem ready9_20 : Cover 9 20 := single (by decide +kernel)
private theorem ready9_21 : Cover 9 21 := single (by decide +kernel)
private theorem ready9_22 : Cover 9 22 := single (by decide +kernel)
private theorem ready9_23 : Cover 9 23 := single (by decide +kernel)
private theorem ready9_24 : Cover 9 24 := single (by decide +kernel)
private theorem ready9_25 : Cover 9 25 := single (by decide +kernel)
private theorem ready9_26 : Cover 9 26 := single (by decide +kernel)
private theorem ready9_27 : Cover 9 27 := single (by decide +kernel)
private theorem ready9_28 : Cover 9 28 := single (by decide +kernel)
private theorem ready9_29 : Cover 9 29 := single (by decide +kernel)
private theorem ready9_30 : Cover 9 30 := single (by decide +kernel)
private theorem ready9_31 : Cover 9 31 := single (by decide +kernel)
theorem keySet9 : AllKeys 9 := by
  intro v hv
  interval_cases v
  · exact ready9_0
  · exact ready9_1
  · exact ready9_2
  · exact ready9_3
  · exact ready9_4
  · exact ready9_5
  · exact ready9_6
  · exact ready9_7
  · exact ready9_8
  · exact ready9_9
  · exact ready9_10
  · exact ready9_11
  · exact ready9_12
  · exact ready9_13
  · exact ready9_14
  · exact ready9_15
  · exact ready9_16
  · exact ready9_17
  · exact ready9_18
  · exact ready9_19
  · exact ready9_20
  · exact ready9_21
  · exact ready9_22
  · exact ready9_23
  · exact ready9_24
  · exact ready9_25
  · exact ready9_26
  · exact ready9_27
  · exact ready9_28
  · exact ready9_29
  · exact ready9_30
  · exact ready9_31
#print axioms keySet9

private theorem ready10_0 : Cover 10 0 := single (by decide +kernel)
private theorem ready10_1 : Cover 10 1 := single (by decide +kernel)
private theorem ready10_2 : Cover 10 2 := single (by decide +kernel)
private theorem ready10_3 : Cover 10 3 := single (by decide +kernel)
private theorem ready10_4 : Cover 10 4 := single (by decide +kernel)
private theorem ready10_5 : Cover 10 5 := single (by decide +kernel)
private theorem ready10_6 : Cover 10 6 := single (by decide +kernel)
private theorem ready10_7 : Cover 10 7 := single (by decide +kernel)
private theorem ready10_8 : Cover 10 8 := single (by decide +kernel)
private theorem ready10_9 : Cover 10 9 := single (by decide +kernel)
private theorem ready10_10 : Cover 10 10 := single (by decide +kernel)
private theorem ready10_11 : Cover 10 11 := single (by decide +kernel)
private theorem ready10_12 : Cover 10 12 := single (by decide +kernel)
private theorem ready10_13 : Cover 10 13 := single (by decide +kernel)
private theorem ready10_14 : Cover 10 14 := single (by decide +kernel)
private theorem ready10_15 : Cover 10 15 := single (by decide +kernel)
private theorem ready10_16 : Cover 10 16 := single (by decide +kernel)
private theorem ready10_17 : Cover 10 17 := single (by decide +kernel)
private theorem ready10_18 : Cover 10 18 := single (by decide +kernel)
private theorem ready10_19 : Cover 10 19 := single (by decide +kernel)
private theorem ready10_20 : Cover 10 20 := single (by decide +kernel)
private theorem ready10_21 : Cover 10 21 := single (by decide +kernel)
private theorem ready10_22 : Cover 10 22 := single (by decide +kernel)
private theorem ready10_23 : Cover 10 23 := single (by decide +kernel)
private theorem ready10_24 : Cover 10 24 := single (by decide +kernel)
private theorem ready10_25 : Cover 10 25 := single (by decide +kernel)
private theorem ready10_26 : Cover 10 26 := single (by decide +kernel)
private theorem ready10_27 : Cover 10 27 := single (by decide +kernel)
private theorem ready10_28 : Cover 10 28 := single (by decide +kernel)
private theorem ready10_29 : Cover 10 29 := single (by decide +kernel)
private theorem ready10_30 : Cover 10 30 := single (by decide +kernel)
private theorem ready10_31 : Cover 10 31 := single (by decide +kernel)
theorem keySet10 : AllKeys 10 := by
  intro v hv
  interval_cases v
  · exact ready10_0
  · exact ready10_1
  · exact ready10_2
  · exact ready10_3
  · exact ready10_4
  · exact ready10_5
  · exact ready10_6
  · exact ready10_7
  · exact ready10_8
  · exact ready10_9
  · exact ready10_10
  · exact ready10_11
  · exact ready10_12
  · exact ready10_13
  · exact ready10_14
  · exact ready10_15
  · exact ready10_16
  · exact ready10_17
  · exact ready10_18
  · exact ready10_19
  · exact ready10_20
  · exact ready10_21
  · exact ready10_22
  · exact ready10_23
  · exact ready10_24
  · exact ready10_25
  · exact ready10_26
  · exact ready10_27
  · exact ready10_28
  · exact ready10_29
  · exact ready10_30
  · exact ready10_31
#print axioms keySet10

private theorem ready11_0 : Cover 11 0 := single (by decide +kernel)
private theorem ready11_1 : Cover 11 1 := single (by decide +kernel)
private theorem ready11_2 : Cover 11 2 := single (by decide +kernel)
private theorem ready11_3 : Cover 11 3 := single (by decide +kernel)
private theorem ready11_4 : Cover 11 4 := single (by decide +kernel)
private theorem ready11_5 : Cover 11 5 := single (by decide +kernel)
private theorem ready11_6 : Cover 11 6 := single (by decide +kernel)
private theorem ready11_7 : Cover 11 7 := single (by decide +kernel)
private theorem ready11_8 : Cover 11 8 := single (by decide +kernel)
private theorem ready11_9 : Cover 11 9 := single (by decide +kernel)
private theorem ready11_10 : Cover 11 10 := single (by decide +kernel)
private theorem ready11_11 : Cover 11 11 := single (by decide +kernel)
private theorem ready11_12 : Cover 11 12 := single (by decide +kernel)
private theorem ready11_13 : Cover 11 13 := single (by decide +kernel)
private theorem ready11_14 : Cover 11 14 := single (by decide +kernel)
private theorem ready11_15 : Cover 11 15 := single (by decide +kernel)
private theorem ready11_16 : Cover 11 16 := single (by decide +kernel)
private theorem ready11_17 : Cover 11 17 := single (by decide +kernel)
private theorem ready11_18 : Cover 11 18 := single (by decide +kernel)
private theorem ready11_19 : Cover 11 19 := single (by decide +kernel)
private theorem ready11_20 : Cover 11 20 := single (by decide +kernel)
private theorem ready11_21 : Cover 11 21 := single (by decide +kernel)
private theorem ready11_22 : Cover 11 22 := single (by decide +kernel)
private theorem ready11_23 : Cover 11 23 := single (by decide +kernel)
private theorem ready11_24 : Cover 11 24 := single (by decide +kernel)
private theorem ready11_25 : Cover 11 25 := single (by decide +kernel)
private theorem ready11_26 : Cover 11 26 := single (by decide +kernel)
private theorem ready11_27 : Cover 11 27 := single (by decide +kernel)
private theorem ready11_28 : Cover 11 28 := single (by decide +kernel)
private theorem ready11_29 : Cover 11 29 := single (by decide +kernel)
private theorem ready11_30 : Cover 11 30 := single (by decide +kernel)
private theorem ready11_31 : Cover 11 31 := single (by decide +kernel)
theorem keySet11 : AllKeys 11 := by
  intro v hv
  interval_cases v
  · exact ready11_0
  · exact ready11_1
  · exact ready11_2
  · exact ready11_3
  · exact ready11_4
  · exact ready11_5
  · exact ready11_6
  · exact ready11_7
  · exact ready11_8
  · exact ready11_9
  · exact ready11_10
  · exact ready11_11
  · exact ready11_12
  · exact ready11_13
  · exact ready11_14
  · exact ready11_15
  · exact ready11_16
  · exact ready11_17
  · exact ready11_18
  · exact ready11_19
  · exact ready11_20
  · exact ready11_21
  · exact ready11_22
  · exact ready11_23
  · exact ready11_24
  · exact ready11_25
  · exact ready11_26
  · exact ready11_27
  · exact ready11_28
  · exact ready11_29
  · exact ready11_30
  · exact ready11_31
#print axioms keySet11

end SparsePowers.FrontJoin.Triangle.Direct
