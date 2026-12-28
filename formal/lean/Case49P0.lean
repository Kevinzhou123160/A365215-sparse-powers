import Book49

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit49_0 : test49 0 = true := by decide +kernel
private theorem hit49_1 : test49 1 = true := by decide +kernel
private theorem hit49_2 : test49 2 = true := by decide +kernel
private theorem hit49_3 : test49 3 = true := by decide +kernel
private theorem hit49_4 : test49 4 = true := by decide +kernel
private theorem hit49_5 : test49 5 = true := by decide +kernel
private theorem hit49_6 : test49 6 = true := by decide +kernel
private theorem hit49_7 : test49 7 = true := by decide +kernel
private theorem hit49_8 : test49 8 = true := by decide +kernel
private theorem hit49_9 : test49 9 = true := by decide +kernel
private theorem hit49_10 : test49 10 = true := by decide +kernel
private theorem hit49_11 : test49 11 = true := by decide +kernel
private theorem hit49_12 : test49 12 = true := by decide +kernel
private theorem hit49_13 : test49 13 = true := by decide +kernel
private theorem hit49_14 : test49 14 = true := by decide +kernel
private theorem hit49_15 : test49 15 = true := by decide +kernel
private theorem hit49_16 : test49 16 = true := by decide +kernel
private theorem hit49_17 : test49 17 = true := by decide +kernel
private theorem hit49_18 : test49 18 = true := by decide +kernel
private theorem hit49_19 : test49 19 = true := by decide +kernel
private theorem hit49_20 : test49 20 = true := by decide +kernel
private theorem hit49_21 : test49 21 = true := by decide +kernel
private theorem hit49_22 : test49 22 = true := by decide +kernel
private theorem hit49_23 : test49 23 = true := by decide +kernel
private theorem hit49_24 : test49 24 = true := by decide +kernel
private theorem hit49_25 : test49 25 = true := by decide +kernel
private theorem hit49_26 : test49 26 = true := by decide +kernel
private theorem hit49_27 : test49 27 = true := by decide +kernel
private theorem hit49_28 : test49 28 = true := by decide +kernel
private theorem hit49_29 : test49 29 = true := by decide +kernel
private theorem hit49_30 : test49 30 = true := by decide +kernel
private theorem hit49_31 : test49 31 = true := by decide +kernel
theorem batch49_0 : span test49 0 32 :=
  (add_spans test49 0 16 16
 (add_spans test49 0 8 8
 (add_spans test49 0 4 4
 (add_spans test49 0 2 2
 (add_spans test49 0 1 1
 (start_point test49 0 hit49_0)
 (start_point test49 1 hit49_1))
 (add_spans test49 2 1 1
 (start_point test49 2 hit49_2)
 (start_point test49 3 hit49_3)))
 (add_spans test49 4 2 2
 (add_spans test49 4 1 1
 (start_point test49 4 hit49_4)
 (start_point test49 5 hit49_5))
 (add_spans test49 6 1 1
 (start_point test49 6 hit49_6)
 (start_point test49 7 hit49_7))))
 (add_spans test49 8 4 4
 (add_spans test49 8 2 2
 (add_spans test49 8 1 1
 (start_point test49 8 hit49_8)
 (start_point test49 9 hit49_9))
 (add_spans test49 10 1 1
 (start_point test49 10 hit49_10)
 (start_point test49 11 hit49_11)))
 (add_spans test49 12 2 2
 (add_spans test49 12 1 1
 (start_point test49 12 hit49_12)
 (start_point test49 13 hit49_13))
 (add_spans test49 14 1 1
 (start_point test49 14 hit49_14)
 (start_point test49 15 hit49_15)))))
 (add_spans test49 16 8 8
 (add_spans test49 16 4 4
 (add_spans test49 16 2 2
 (add_spans test49 16 1 1
 (start_point test49 16 hit49_16)
 (start_point test49 17 hit49_17))
 (add_spans test49 18 1 1
 (start_point test49 18 hit49_18)
 (start_point test49 19 hit49_19)))
 (add_spans test49 20 2 2
 (add_spans test49 20 1 1
 (start_point test49 20 hit49_20)
 (start_point test49 21 hit49_21))
 (add_spans test49 22 1 1
 (start_point test49 22 hit49_22)
 (start_point test49 23 hit49_23))))
 (add_spans test49 24 4 4
 (add_spans test49 24 2 2
 (add_spans test49 24 1 1
 (start_point test49 24 hit49_24)
 (start_point test49 25 hit49_25))
 (add_spans test49 26 1 1
 (start_point test49 26 hit49_26)
 (start_point test49 27 hit49_27)))
 (add_spans test49 28 2 2
 (add_spans test49 28 1 1
 (start_point test49 28 hit49_28)
 (start_point test49 29 hit49_29))
 (add_spans test49 30 1 1
 (start_point test49 30 hit49_30)
 (start_point test49 31 hit49_31))))))
#print axioms batch49_0
end SparsePowers.Certificate.Sieve
