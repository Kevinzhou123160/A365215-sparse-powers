import Book53

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit53_0 : test53 0 = true := by decide +kernel
private theorem hit53_1 : test53 1 = true := by decide +kernel
private theorem hit53_2 : test53 2 = true := by decide +kernel
private theorem hit53_3 : test53 3 = true := by decide +kernel
private theorem hit53_4 : test53 4 = true := by decide +kernel
private theorem hit53_5 : test53 5 = true := by decide +kernel
private theorem hit53_6 : test53 6 = true := by decide +kernel
private theorem hit53_7 : test53 7 = true := by decide +kernel
private theorem hit53_8 : test53 8 = true := by decide +kernel
private theorem hit53_9 : test53 9 = true := by decide +kernel
private theorem hit53_10 : test53 10 = true := by decide +kernel
private theorem hit53_11 : test53 11 = true := by decide +kernel
private theorem hit53_12 : test53 12 = true := by decide +kernel
private theorem hit53_13 : test53 13 = true := by decide +kernel
private theorem hit53_14 : test53 14 = true := by decide +kernel
private theorem hit53_15 : test53 15 = true := by decide +kernel
private theorem hit53_16 : test53 16 = true := by decide +kernel
private theorem hit53_17 : test53 17 = true := by decide +kernel
private theorem hit53_18 : test53 18 = true := by decide +kernel
private theorem hit53_19 : test53 19 = true := by decide +kernel
private theorem hit53_20 : test53 20 = true := by decide +kernel
private theorem hit53_21 : test53 21 = true := by decide +kernel
private theorem hit53_22 : test53 22 = true := by decide +kernel
private theorem hit53_23 : test53 23 = true := by decide +kernel
private theorem hit53_24 : test53 24 = true := by decide +kernel
private theorem hit53_25 : test53 25 = true := by decide +kernel
private theorem hit53_26 : test53 26 = true := by decide +kernel
private theorem hit53_27 : test53 27 = true := by decide +kernel
private theorem hit53_28 : test53 28 = true := by decide +kernel
private theorem hit53_29 : test53 29 = true := by decide +kernel
private theorem hit53_30 : test53 30 = true := by decide +kernel
private theorem hit53_31 : test53 31 = true := by decide +kernel
theorem batch53_0 : span test53 0 32 :=
  (add_spans test53 0 16 16
 (add_spans test53 0 8 8
 (add_spans test53 0 4 4
 (add_spans test53 0 2 2
 (add_spans test53 0 1 1
 (start_point test53 0 hit53_0)
 (start_point test53 1 hit53_1))
 (add_spans test53 2 1 1
 (start_point test53 2 hit53_2)
 (start_point test53 3 hit53_3)))
 (add_spans test53 4 2 2
 (add_spans test53 4 1 1
 (start_point test53 4 hit53_4)
 (start_point test53 5 hit53_5))
 (add_spans test53 6 1 1
 (start_point test53 6 hit53_6)
 (start_point test53 7 hit53_7))))
 (add_spans test53 8 4 4
 (add_spans test53 8 2 2
 (add_spans test53 8 1 1
 (start_point test53 8 hit53_8)
 (start_point test53 9 hit53_9))
 (add_spans test53 10 1 1
 (start_point test53 10 hit53_10)
 (start_point test53 11 hit53_11)))
 (add_spans test53 12 2 2
 (add_spans test53 12 1 1
 (start_point test53 12 hit53_12)
 (start_point test53 13 hit53_13))
 (add_spans test53 14 1 1
 (start_point test53 14 hit53_14)
 (start_point test53 15 hit53_15)))))
 (add_spans test53 16 8 8
 (add_spans test53 16 4 4
 (add_spans test53 16 2 2
 (add_spans test53 16 1 1
 (start_point test53 16 hit53_16)
 (start_point test53 17 hit53_17))
 (add_spans test53 18 1 1
 (start_point test53 18 hit53_18)
 (start_point test53 19 hit53_19)))
 (add_spans test53 20 2 2
 (add_spans test53 20 1 1
 (start_point test53 20 hit53_20)
 (start_point test53 21 hit53_21))
 (add_spans test53 22 1 1
 (start_point test53 22 hit53_22)
 (start_point test53 23 hit53_23))))
 (add_spans test53 24 4 4
 (add_spans test53 24 2 2
 (add_spans test53 24 1 1
 (start_point test53 24 hit53_24)
 (start_point test53 25 hit53_25))
 (add_spans test53 26 1 1
 (start_point test53 26 hit53_26)
 (start_point test53 27 hit53_27)))
 (add_spans test53 28 2 2
 (add_spans test53 28 1 1
 (start_point test53 28 hit53_28)
 (start_point test53 29 hit53_29))
 (add_spans test53 30 1 1
 (start_point test53 30 hit53_30)
 (start_point test53 31 hit53_31))))))
#print axioms batch53_0
end SparsePowers.Certificate.Sieve
