import Book62

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit62_0 : test62 0 = true := by decide +kernel
private theorem hit62_1 : test62 1 = true := by decide +kernel
private theorem hit62_2 : test62 2 = true := by decide +kernel
private theorem hit62_3 : test62 3 = true := by decide +kernel
private theorem hit62_4 : test62 4 = true := by decide +kernel
private theorem hit62_5 : test62 5 = true := by decide +kernel
private theorem hit62_6 : test62 6 = true := by decide +kernel
private theorem hit62_7 : test62 7 = true := by decide +kernel
private theorem hit62_8 : test62 8 = true := by decide +kernel
private theorem hit62_9 : test62 9 = true := by decide +kernel
private theorem hit62_10 : test62 10 = true := by decide +kernel
private theorem hit62_11 : test62 11 = true := by decide +kernel
private theorem hit62_12 : test62 12 = true := by decide +kernel
private theorem hit62_13 : test62 13 = true := by decide +kernel
private theorem hit62_14 : test62 14 = true := by decide +kernel
private theorem hit62_15 : test62 15 = true := by decide +kernel
private theorem hit62_16 : test62 16 = true := by decide +kernel
private theorem hit62_17 : test62 17 = true := by decide +kernel
private theorem hit62_18 : test62 18 = true := by decide +kernel
private theorem hit62_19 : test62 19 = true := by decide +kernel
private theorem hit62_20 : test62 20 = true := by decide +kernel
private theorem hit62_21 : test62 21 = true := by decide +kernel
private theorem hit62_22 : test62 22 = true := by decide +kernel
private theorem hit62_23 : test62 23 = true := by decide +kernel
private theorem hit62_24 : test62 24 = true := by decide +kernel
private theorem hit62_25 : test62 25 = true := by decide +kernel
private theorem hit62_26 : test62 26 = true := by decide +kernel
private theorem hit62_27 : test62 27 = true := by decide +kernel
private theorem hit62_28 : test62 28 = true := by decide +kernel
private theorem hit62_29 : test62 29 = true := by decide +kernel
private theorem hit62_30 : test62 30 = true := by decide +kernel
private theorem hit62_31 : test62 31 = true := by decide +kernel
theorem batch62_0 : span test62 0 32 :=
  (add_spans test62 0 16 16
 (add_spans test62 0 8 8
 (add_spans test62 0 4 4
 (add_spans test62 0 2 2
 (add_spans test62 0 1 1
 (start_point test62 0 hit62_0)
 (start_point test62 1 hit62_1))
 (add_spans test62 2 1 1
 (start_point test62 2 hit62_2)
 (start_point test62 3 hit62_3)))
 (add_spans test62 4 2 2
 (add_spans test62 4 1 1
 (start_point test62 4 hit62_4)
 (start_point test62 5 hit62_5))
 (add_spans test62 6 1 1
 (start_point test62 6 hit62_6)
 (start_point test62 7 hit62_7))))
 (add_spans test62 8 4 4
 (add_spans test62 8 2 2
 (add_spans test62 8 1 1
 (start_point test62 8 hit62_8)
 (start_point test62 9 hit62_9))
 (add_spans test62 10 1 1
 (start_point test62 10 hit62_10)
 (start_point test62 11 hit62_11)))
 (add_spans test62 12 2 2
 (add_spans test62 12 1 1
 (start_point test62 12 hit62_12)
 (start_point test62 13 hit62_13))
 (add_spans test62 14 1 1
 (start_point test62 14 hit62_14)
 (start_point test62 15 hit62_15)))))
 (add_spans test62 16 8 8
 (add_spans test62 16 4 4
 (add_spans test62 16 2 2
 (add_spans test62 16 1 1
 (start_point test62 16 hit62_16)
 (start_point test62 17 hit62_17))
 (add_spans test62 18 1 1
 (start_point test62 18 hit62_18)
 (start_point test62 19 hit62_19)))
 (add_spans test62 20 2 2
 (add_spans test62 20 1 1
 (start_point test62 20 hit62_20)
 (start_point test62 21 hit62_21))
 (add_spans test62 22 1 1
 (start_point test62 22 hit62_22)
 (start_point test62 23 hit62_23))))
 (add_spans test62 24 4 4
 (add_spans test62 24 2 2
 (add_spans test62 24 1 1
 (start_point test62 24 hit62_24)
 (start_point test62 25 hit62_25))
 (add_spans test62 26 1 1
 (start_point test62 26 hit62_26)
 (start_point test62 27 hit62_27)))
 (add_spans test62 28 2 2
 (add_spans test62 28 1 1
 (start_point test62 28 hit62_28)
 (start_point test62 29 hit62_29))
 (add_spans test62 30 1 1
 (start_point test62 30 hit62_30)
 (start_point test62 31 hit62_31))))))
#print axioms batch62_0
end SparsePowers.Certificate.Sieve
