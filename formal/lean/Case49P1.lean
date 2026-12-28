import Book49

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit49_32 : test49 32 = true := by decide +kernel
private theorem hit49_33 : test49 33 = true := by decide +kernel
private theorem hit49_34 : test49 34 = true := by decide +kernel
private theorem hit49_35 : test49 35 = true := by decide +kernel
private theorem hit49_36 : test49 36 = true := by decide +kernel
private theorem hit49_37 : test49 37 = true := by decide +kernel
private theorem hit49_38 : test49 38 = true := by decide +kernel
private theorem hit49_39 : test49 39 = true := by decide +kernel
private theorem hit49_40 : test49 40 = true := by decide +kernel
private theorem hit49_41 : test49 41 = true := by decide +kernel
private theorem hit49_42 : test49 42 = true := by decide +kernel
private theorem hit49_43 : test49 43 = true := by decide +kernel
private theorem hit49_44 : test49 44 = true := by decide +kernel
private theorem hit49_45 : test49 45 = true := by decide +kernel
private theorem hit49_46 : test49 46 = true := by decide +kernel
private theorem hit49_47 : test49 47 = true := by decide +kernel
private theorem hit49_48 : test49 48 = true := by decide +kernel
private theorem hit49_49 : test49 49 = true := by decide +kernel
private theorem hit49_50 : test49 50 = true := by decide +kernel
private theorem hit49_51 : test49 51 = true := by decide +kernel
private theorem hit49_52 : test49 52 = true := by decide +kernel
private theorem hit49_53 : test49 53 = true := by decide +kernel
private theorem hit49_54 : test49 54 = true := by decide +kernel
private theorem hit49_55 : test49 55 = true := by decide +kernel
private theorem hit49_56 : test49 56 = true := by decide +kernel
private theorem hit49_57 : test49 57 = true := by decide +kernel
private theorem hit49_58 : test49 58 = true := by decide +kernel
private theorem hit49_59 : test49 59 = true := by decide +kernel
private theorem hit49_60 : test49 60 = true := by decide +kernel
private theorem hit49_61 : test49 61 = true := by decide +kernel
private theorem hit49_62 : test49 62 = true := by decide +kernel
private theorem hit49_63 : test49 63 = true := by decide +kernel
theorem batch49_1 : span test49 32 32 :=
  (add_spans test49 32 16 16
 (add_spans test49 32 8 8
 (add_spans test49 32 4 4
 (add_spans test49 32 2 2
 (add_spans test49 32 1 1
 (start_point test49 32 hit49_32)
 (start_point test49 33 hit49_33))
 (add_spans test49 34 1 1
 (start_point test49 34 hit49_34)
 (start_point test49 35 hit49_35)))
 (add_spans test49 36 2 2
 (add_spans test49 36 1 1
 (start_point test49 36 hit49_36)
 (start_point test49 37 hit49_37))
 (add_spans test49 38 1 1
 (start_point test49 38 hit49_38)
 (start_point test49 39 hit49_39))))
 (add_spans test49 40 4 4
 (add_spans test49 40 2 2
 (add_spans test49 40 1 1
 (start_point test49 40 hit49_40)
 (start_point test49 41 hit49_41))
 (add_spans test49 42 1 1
 (start_point test49 42 hit49_42)
 (start_point test49 43 hit49_43)))
 (add_spans test49 44 2 2
 (add_spans test49 44 1 1
 (start_point test49 44 hit49_44)
 (start_point test49 45 hit49_45))
 (add_spans test49 46 1 1
 (start_point test49 46 hit49_46)
 (start_point test49 47 hit49_47)))))
 (add_spans test49 48 8 8
 (add_spans test49 48 4 4
 (add_spans test49 48 2 2
 (add_spans test49 48 1 1
 (start_point test49 48 hit49_48)
 (start_point test49 49 hit49_49))
 (add_spans test49 50 1 1
 (start_point test49 50 hit49_50)
 (start_point test49 51 hit49_51)))
 (add_spans test49 52 2 2
 (add_spans test49 52 1 1
 (start_point test49 52 hit49_52)
 (start_point test49 53 hit49_53))
 (add_spans test49 54 1 1
 (start_point test49 54 hit49_54)
 (start_point test49 55 hit49_55))))
 (add_spans test49 56 4 4
 (add_spans test49 56 2 2
 (add_spans test49 56 1 1
 (start_point test49 56 hit49_56)
 (start_point test49 57 hit49_57))
 (add_spans test49 58 1 1
 (start_point test49 58 hit49_58)
 (start_point test49 59 hit49_59)))
 (add_spans test49 60 2 2
 (add_spans test49 60 1 1
 (start_point test49 60 hit49_60)
 (start_point test49 61 hit49_61))
 (add_spans test49 62 1 1
 (start_point test49 62 hit49_62)
 (start_point test49 63 hit49_63))))))
#print axioms batch49_1
end SparsePowers.Certificate.Sieve
