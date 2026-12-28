import Book52

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit52_0 : test52 0 = true := by decide +kernel
private theorem hit52_1 : test52 1 = true := by decide +kernel
private theorem hit52_2 : test52 2 = true := by decide +kernel
private theorem hit52_3 : test52 3 = true := by decide +kernel
private theorem hit52_4 : test52 4 = true := by decide +kernel
private theorem hit52_5 : test52 5 = true := by decide +kernel
private theorem hit52_6 : test52 6 = true := by decide +kernel
private theorem hit52_7 : test52 7 = true := by decide +kernel
private theorem hit52_8 : test52 8 = true := by decide +kernel
private theorem hit52_9 : test52 9 = true := by decide +kernel
private theorem hit52_10 : test52 10 = true := by decide +kernel
private theorem hit52_11 : test52 11 = true := by decide +kernel
private theorem hit52_12 : test52 12 = true := by decide +kernel
private theorem hit52_13 : test52 13 = true := by decide +kernel
private theorem hit52_14 : test52 14 = true := by decide +kernel
private theorem hit52_15 : test52 15 = true := by decide +kernel
private theorem hit52_16 : test52 16 = true := by decide +kernel
private theorem hit52_17 : test52 17 = true := by decide +kernel
private theorem hit52_18 : test52 18 = true := by decide +kernel
private theorem hit52_19 : test52 19 = true := by decide +kernel
private theorem hit52_20 : test52 20 = true := by decide +kernel
private theorem hit52_21 : test52 21 = true := by decide +kernel
private theorem hit52_22 : test52 22 = true := by decide +kernel
private theorem hit52_23 : test52 23 = true := by decide +kernel
private theorem hit52_24 : test52 24 = true := by decide +kernel
private theorem hit52_25 : test52 25 = true := by decide +kernel
private theorem hit52_26 : test52 26 = true := by decide +kernel
private theorem hit52_27 : test52 27 = true := by decide +kernel
private theorem hit52_28 : test52 28 = true := by decide +kernel
private theorem hit52_29 : test52 29 = true := by decide +kernel
private theorem hit52_30 : test52 30 = true := by decide +kernel
private theorem hit52_31 : test52 31 = true := by decide +kernel
theorem batch52_0 : span test52 0 32 :=
  (add_spans test52 0 16 16
 (add_spans test52 0 8 8
 (add_spans test52 0 4 4
 (add_spans test52 0 2 2
 (add_spans test52 0 1 1
 (start_point test52 0 hit52_0)
 (start_point test52 1 hit52_1))
 (add_spans test52 2 1 1
 (start_point test52 2 hit52_2)
 (start_point test52 3 hit52_3)))
 (add_spans test52 4 2 2
 (add_spans test52 4 1 1
 (start_point test52 4 hit52_4)
 (start_point test52 5 hit52_5))
 (add_spans test52 6 1 1
 (start_point test52 6 hit52_6)
 (start_point test52 7 hit52_7))))
 (add_spans test52 8 4 4
 (add_spans test52 8 2 2
 (add_spans test52 8 1 1
 (start_point test52 8 hit52_8)
 (start_point test52 9 hit52_9))
 (add_spans test52 10 1 1
 (start_point test52 10 hit52_10)
 (start_point test52 11 hit52_11)))
 (add_spans test52 12 2 2
 (add_spans test52 12 1 1
 (start_point test52 12 hit52_12)
 (start_point test52 13 hit52_13))
 (add_spans test52 14 1 1
 (start_point test52 14 hit52_14)
 (start_point test52 15 hit52_15)))))
 (add_spans test52 16 8 8
 (add_spans test52 16 4 4
 (add_spans test52 16 2 2
 (add_spans test52 16 1 1
 (start_point test52 16 hit52_16)
 (start_point test52 17 hit52_17))
 (add_spans test52 18 1 1
 (start_point test52 18 hit52_18)
 (start_point test52 19 hit52_19)))
 (add_spans test52 20 2 2
 (add_spans test52 20 1 1
 (start_point test52 20 hit52_20)
 (start_point test52 21 hit52_21))
 (add_spans test52 22 1 1
 (start_point test52 22 hit52_22)
 (start_point test52 23 hit52_23))))
 (add_spans test52 24 4 4
 (add_spans test52 24 2 2
 (add_spans test52 24 1 1
 (start_point test52 24 hit52_24)
 (start_point test52 25 hit52_25))
 (add_spans test52 26 1 1
 (start_point test52 26 hit52_26)
 (start_point test52 27 hit52_27)))
 (add_spans test52 28 2 2
 (add_spans test52 28 1 1
 (start_point test52 28 hit52_28)
 (start_point test52 29 hit52_29))
 (add_spans test52 30 1 1
 (start_point test52 30 hit52_30)
 (start_point test52 31 hit52_31))))))
#print axioms batch52_0
end SparsePowers.Certificate.Sieve
