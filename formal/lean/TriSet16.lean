import TriSlices
import Mathlib.Tactic.IntervalCases

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
private theorem ready16_0 : Cover 16 0 := single (by decide +kernel)
private theorem ready16_1 : Cover 16 1 := single (by decide +kernel)
private theorem ready16_2 : Cover 16 2 := single (by decide +kernel)
private theorem ready16_3 : Cover 16 3 := single (by decide +kernel)
private theorem ready16_4 : Cover 16 4 := single (by decide +kernel)
private theorem ready16_5 : Cover 16 5 := single (by decide +kernel)
private theorem ready16_6 : Cover 16 6 := single (by decide +kernel)
private theorem ready16_7 : Cover 16 7 := single (by decide +kernel)
private theorem ready16_8 : Cover 16 8 := single (by decide +kernel)
private theorem ready16_9 : Cover 16 9 := single (by decide +kernel)
private theorem ready16_10 : Cover 16 10 := single (by decide +kernel)
private theorem ready16_11 : Cover 16 11 := single (by decide +kernel)
private theorem ready16_12 : Cover 16 12 := single (by decide +kernel)
private theorem ready16_13 : Cover 16 13 := single (by decide +kernel)
private theorem ready16_14 : Cover 16 14 := single (by decide +kernel)
private theorem ready16_15 : Cover 16 15 := single (by decide +kernel)
private theorem ready16_16 : Cover 16 16 := single (by decide +kernel)
private theorem ready16_17 : Cover 16 17 := single (by decide +kernel)
private theorem ready16_18 : Cover 16 18 := single (by decide +kernel)
private theorem ready16_19 : Cover 16 19 := single (by decide +kernel)
private theorem ready16_20 : Cover 16 20 := single (by decide +kernel)
private theorem ready16_21 : Cover 16 21 := single (by decide +kernel)
private theorem ready16_22 : Cover 16 22 := single (by decide +kernel)
private theorem ready16_23 : Cover 16 23 := single (by decide +kernel)
private theorem ready16_24 : Cover 16 24 := single (by decide +kernel)
private theorem ready16_25 : Cover 16 25 := single (by decide +kernel)
private theorem ready16_26 : Cover 16 26 := single (by decide +kernel)
private theorem ready16_27 : Cover 16 27 := single (by decide +kernel)
private theorem ready16_28 : Cover 16 28 := single (by decide +kernel)
private theorem ready16_29 : Cover 16 29 := single (by decide +kernel)
private theorem ready16_30 : Cover 16 30 := single (by decide +kernel)
private theorem ready16_31 : Cover 16 31 := single (by decide +kernel)
theorem keySet16 : AllKeys 16 := by
  intro v hv
  interval_cases v
  · exact ready16_0
  · exact ready16_1
  · exact ready16_2
  · exact ready16_3
  · exact ready16_4
  · exact ready16_5
  · exact ready16_6
  · exact ready16_7
  · exact ready16_8
  · exact ready16_9
  · exact ready16_10
  · exact ready16_11
  · exact ready16_12
  · exact ready16_13
  · exact ready16_14
  · exact ready16_15
  · exact ready16_16
  · exact ready16_17
  · exact ready16_18
  · exact ready16_19
  · exact ready16_20
  · exact ready16_21
  · exact ready16_22
  · exact ready16_23
  · exact ready16_24
  · exact ready16_25
  · exact ready16_26
  · exact ready16_27
  · exact ready16_28
  · exact ready16_29
  · exact ready16_30
  · exact ready16_31
#print axioms keySet16

private theorem ready17_0 : Cover 17 0 := single (by decide +kernel)
private theorem ready17_1 : Cover 17 1 := single (by decide +kernel)
private theorem ready17_2 : Cover 17 2 := single (by decide +kernel)
private theorem ready17_3 : Cover 17 3 := single (by decide +kernel)
private theorem ready17_4 : Cover 17 4 := single (by decide +kernel)
private theorem ready17_5 : Cover 17 5 := single (by decide +kernel)
private theorem ready17_6 : Cover 17 6 := single (by decide +kernel)
private theorem ready17_7 : Cover 17 7 := single (by decide +kernel)
private theorem ready17_8 : Cover 17 8 := single (by decide +kernel)
private theorem ready17_9 : Cover 17 9 := single (by decide +kernel)
private theorem ready17_10 : Cover 17 10 := single (by decide +kernel)
private theorem ready17_11 : Cover 17 11 := single (by decide +kernel)
private theorem ready17_12 : Cover 17 12 := single (by decide +kernel)
private theorem ready17_13 : Cover 17 13 := single (by decide +kernel)
private theorem ready17_14 : Cover 17 14 := single (by decide +kernel)
private theorem ready17_15 : Cover 17 15 := single (by decide +kernel)
private theorem ready17_16 : Cover 17 16 := single (by decide +kernel)
private theorem ready17_17 : Cover 17 17 := single (by decide +kernel)
private theorem ready17_18 : Cover 17 18 := single (by decide +kernel)
private theorem ready17_19 : Cover 17 19 := single (by decide +kernel)
private theorem ready17_20 : Cover 17 20 := single (by decide +kernel)
private theorem ready17_21 : Cover 17 21 := single (by decide +kernel)
private theorem ready17_22 : Cover 17 22 := single (by decide +kernel)
private theorem ready17_23 : Cover 17 23 := single (by decide +kernel)
private theorem ready17_24 : Cover 17 24 := single (by decide +kernel)
private theorem ready17_25 : Cover 17 25 := single (by decide +kernel)
private theorem ready17_26 : Cover 17 26 := single (by decide +kernel)
private theorem ready17_27 : Cover 17 27 := single (by decide +kernel)
private theorem ready17_28 : Cover 17 28 := single (by decide +kernel)
private theorem ready17_29 : Cover 17 29 := single (by decide +kernel)
private theorem ready17_30 : Cover 17 30 := single (by decide +kernel)
private theorem ready17_31 : Cover 17 31 := single (by decide +kernel)
theorem keySet17 : AllKeys 17 := by
  intro v hv
  interval_cases v
  · exact ready17_0
  · exact ready17_1
  · exact ready17_2
  · exact ready17_3
  · exact ready17_4
  · exact ready17_5
  · exact ready17_6
  · exact ready17_7
  · exact ready17_8
  · exact ready17_9
  · exact ready17_10
  · exact ready17_11
  · exact ready17_12
  · exact ready17_13
  · exact ready17_14
  · exact ready17_15
  · exact ready17_16
  · exact ready17_17
  · exact ready17_18
  · exact ready17_19
  · exact ready17_20
  · exact ready17_21
  · exact ready17_22
  · exact ready17_23
  · exact ready17_24
  · exact ready17_25
  · exact ready17_26
  · exact ready17_27
  · exact ready17_28
  · exact ready17_29
  · exact ready17_30
  · exact ready17_31
#print axioms keySet17

private theorem ready18_0 : Cover 18 0 := single (by decide +kernel)
private theorem ready18_1 : Cover 18 1 := single (by decide +kernel)
private theorem ready18_2 : Cover 18 2 := single (by decide +kernel)
private theorem ready18_3 : Cover 18 3 := single (by decide +kernel)
private theorem ready18_4 : Cover 18 4 := single (by decide +kernel)
private theorem ready18_5 : Cover 18 5 := single (by decide +kernel)
private theorem ready18_6 : Cover 18 6 := single (by decide +kernel)
private theorem ready18_7 : Cover 18 7 := single (by decide +kernel)
private theorem ready18_8 : Cover 18 8 := single (by decide +kernel)
private theorem ready18_9 : Cover 18 9 := single (by decide +kernel)
private theorem ready18_10 : Cover 18 10 := single (by decide +kernel)
private theorem ready18_11 : Cover 18 11 := single (by decide +kernel)
private theorem ready18_12 : Cover 18 12 := single (by decide +kernel)
private theorem ready18_13 : Cover 18 13 := single (by decide +kernel)
private theorem ready18_14 : Cover 18 14 := single (by decide +kernel)
private theorem ready18_15 : Cover 18 15 := single (by decide +kernel)
private theorem ready18_16 : Cover 18 16 := single (by decide +kernel)
private theorem ready18_17 : Cover 18 17 := single (by decide +kernel)
private theorem ready18_18 : Cover 18 18 := single (by decide +kernel)
private theorem ready18_19 : Cover 18 19 := single (by decide +kernel)
private theorem ready18_20 : Cover 18 20 := single (by decide +kernel)
private theorem ready18_21 : Cover 18 21 := single (by decide +kernel)
private theorem ready18_22 : Cover 18 22 := single (by decide +kernel)
private theorem ready18_23 : Cover 18 23 := single (by decide +kernel)
private theorem ready18_24 : Cover 18 24 := single (by decide +kernel)
private theorem ready18_25 : Cover 18 25 := single (by decide +kernel)
private theorem ready18_26 : Cover 18 26 := single (by decide +kernel)
private theorem ready18_27 : Cover 18 27 := single (by decide +kernel)
private theorem ready18_28 : Cover 18 28 := single (by decide +kernel)
private theorem ready18_29 : Cover 18 29 := single (by decide +kernel)
private theorem ready18_30 : Cover 18 30 := single (by decide +kernel)
private theorem ready18_31 : Cover 18 31 := single (by decide +kernel)
theorem keySet18 : AllKeys 18 := by
  intro v hv
  interval_cases v
  · exact ready18_0
  · exact ready18_1
  · exact ready18_2
  · exact ready18_3
  · exact ready18_4
  · exact ready18_5
  · exact ready18_6
  · exact ready18_7
  · exact ready18_8
  · exact ready18_9
  · exact ready18_10
  · exact ready18_11
  · exact ready18_12
  · exact ready18_13
  · exact ready18_14
  · exact ready18_15
  · exact ready18_16
  · exact ready18_17
  · exact ready18_18
  · exact ready18_19
  · exact ready18_20
  · exact ready18_21
  · exact ready18_22
  · exact ready18_23
  · exact ready18_24
  · exact ready18_25
  · exact ready18_26
  · exact ready18_27
  · exact ready18_28
  · exact ready18_29
  · exact ready18_30
  · exact ready18_31
#print axioms keySet18

private theorem ready19_0 : Cover 19 0 := single (by decide +kernel)
private theorem ready19_1 : Cover 19 1 := single (by decide +kernel)
private theorem ready19_2 : Cover 19 2 := single (by decide +kernel)
private theorem ready19_3 : Cover 19 3 := single (by decide +kernel)
private theorem ready19_4 : Cover 19 4 := single (by decide +kernel)
private theorem ready19_5 : Cover 19 5 := single (by decide +kernel)
private theorem ready19_6 : Cover 19 6 := single (by decide +kernel)
private theorem ready19_7 : Cover 19 7 := single (by decide +kernel)
private theorem ready19_8 : Cover 19 8 := single (by decide +kernel)
private theorem ready19_9 : Cover 19 9 := single (by decide +kernel)
private theorem ready19_10 : Cover 19 10 := single (by decide +kernel)
private theorem ready19_11 : Cover 19 11 := single (by decide +kernel)
private theorem ready19_12 : Cover 19 12 := single (by decide +kernel)
private theorem ready19_13 : Cover 19 13 := single (by decide +kernel)
private theorem ready19_14 : Cover 19 14 := single (by decide +kernel)
private theorem ready19_15 : Cover 19 15 := single (by decide +kernel)
private theorem ready19_16 : Cover 19 16 := single (by decide +kernel)
private theorem ready19_17 : Cover 19 17 := single (by decide +kernel)
private theorem ready19_18 : Cover 19 18 := single (by decide +kernel)
private theorem ready19_19 : Cover 19 19 := single (by decide +kernel)
private theorem ready19_20 : Cover 19 20 := single (by decide +kernel)
private theorem ready19_21 : Cover 19 21 := single (by decide +kernel)
private theorem ready19_22 : Cover 19 22 := single (by decide +kernel)
private theorem ready19_23 : Cover 19 23 := single (by decide +kernel)
private theorem ready19_24 : Cover 19 24 := single (by decide +kernel)
private theorem ready19_25 : Cover 19 25 := single (by decide +kernel)
private theorem ready19_26 : Cover 19 26 := single (by decide +kernel)
private theorem ready19_27 : Cover 19 27 := single (by decide +kernel)
private theorem ready19_28 : Cover 19 28 := single (by decide +kernel)
private theorem ready19_29 : Cover 19 29 := single (by decide +kernel)
private theorem ready19_30 : Cover 19 30 := single (by decide +kernel)
private theorem ready19_31 : Cover 19 31 := single (by decide +kernel)
theorem keySet19 : AllKeys 19 := by
  intro v hv
  interval_cases v
  · exact ready19_0
  · exact ready19_1
  · exact ready19_2
  · exact ready19_3
  · exact ready19_4
  · exact ready19_5
  · exact ready19_6
  · exact ready19_7
  · exact ready19_8
  · exact ready19_9
  · exact ready19_10
  · exact ready19_11
  · exact ready19_12
  · exact ready19_13
  · exact ready19_14
  · exact ready19_15
  · exact ready19_16
  · exact ready19_17
  · exact ready19_18
  · exact ready19_19
  · exact ready19_20
  · exact ready19_21
  · exact ready19_22
  · exact ready19_23
  · exact ready19_24
  · exact ready19_25
  · exact ready19_26
  · exact ready19_27
  · exact ready19_28
  · exact ready19_29
  · exact ready19_30
  · exact ready19_31
#print axioms keySet19

end SparsePowers.FrontJoin.Triangle.Direct
