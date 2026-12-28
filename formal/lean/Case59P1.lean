import Book59

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit59_32 : test59 32 = true := by decide +kernel
private theorem hit59_33 : test59 33 = true := by decide +kernel
private theorem hit59_34 : test59 34 = true := by decide +kernel
private theorem hit59_35 : test59 35 = true := by decide +kernel
private theorem hit59_36 : test59 36 = true := by decide +kernel
private theorem hit59_37 : test59 37 = true := by decide +kernel
private theorem hit59_38 : test59 38 = true := by decide +kernel
private theorem hit59_39 : test59 39 = true := by decide +kernel
private theorem hit59_40 : test59 40 = true := by decide +kernel
private theorem hit59_41 : test59 41 = true := by decide +kernel
private theorem hit59_42 : test59 42 = true := by decide +kernel
private theorem hit59_43 : test59 43 = true := by decide +kernel
private theorem hit59_44 : test59 44 = true := by decide +kernel
private theorem hit59_45 : test59 45 = true := by decide +kernel
private theorem hit59_46 : test59 46 = true := by decide +kernel
private theorem hit59_47 : test59 47 = true := by decide +kernel
private theorem hit59_48 : test59 48 = true := by decide +kernel
private theorem hit59_49 : test59 49 = true := by decide +kernel
private theorem hit59_50 : test59 50 = true := by decide +kernel
private theorem hit59_51 : test59 51 = true := by decide +kernel
private theorem hit59_52 : test59 52 = true := by decide +kernel
private theorem hit59_53 : test59 53 = true := by decide +kernel
private theorem hit59_54 : test59 54 = true := by decide +kernel
private theorem hit59_55 : test59 55 = true := by decide +kernel
private theorem hit59_56 : test59 56 = true := by decide +kernel
private theorem hit59_57 : test59 57 = true := by decide +kernel
private theorem hit59_58 : test59 58 = true := by decide +kernel
private theorem hit59_59 : test59 59 = true := by decide +kernel
private theorem hit59_60 : test59 60 = true := by decide +kernel
private theorem hit59_61 : test59 61 = true := by decide +kernel
private theorem hit59_62 : test59 62 = true := by decide +kernel
private theorem hit59_63 : test59 63 = true := by decide +kernel
theorem batch59_1 : span test59 32 32 :=
  (add_spans test59 32 16 16
 (add_spans test59 32 8 8
 (add_spans test59 32 4 4
 (add_spans test59 32 2 2
 (add_spans test59 32 1 1
 (start_point test59 32 hit59_32)
 (start_point test59 33 hit59_33))
 (add_spans test59 34 1 1
 (start_point test59 34 hit59_34)
 (start_point test59 35 hit59_35)))
 (add_spans test59 36 2 2
 (add_spans test59 36 1 1
 (start_point test59 36 hit59_36)
 (start_point test59 37 hit59_37))
 (add_spans test59 38 1 1
 (start_point test59 38 hit59_38)
 (start_point test59 39 hit59_39))))
 (add_spans test59 40 4 4
 (add_spans test59 40 2 2
 (add_spans test59 40 1 1
 (start_point test59 40 hit59_40)
 (start_point test59 41 hit59_41))
 (add_spans test59 42 1 1
 (start_point test59 42 hit59_42)
 (start_point test59 43 hit59_43)))
 (add_spans test59 44 2 2
 (add_spans test59 44 1 1
 (start_point test59 44 hit59_44)
 (start_point test59 45 hit59_45))
 (add_spans test59 46 1 1
 (start_point test59 46 hit59_46)
 (start_point test59 47 hit59_47)))))
 (add_spans test59 48 8 8
 (add_spans test59 48 4 4
 (add_spans test59 48 2 2
 (add_spans test59 48 1 1
 (start_point test59 48 hit59_48)
 (start_point test59 49 hit59_49))
 (add_spans test59 50 1 1
 (start_point test59 50 hit59_50)
 (start_point test59 51 hit59_51)))
 (add_spans test59 52 2 2
 (add_spans test59 52 1 1
 (start_point test59 52 hit59_52)
 (start_point test59 53 hit59_53))
 (add_spans test59 54 1 1
 (start_point test59 54 hit59_54)
 (start_point test59 55 hit59_55))))
 (add_spans test59 56 4 4
 (add_spans test59 56 2 2
 (add_spans test59 56 1 1
 (start_point test59 56 hit59_56)
 (start_point test59 57 hit59_57))
 (add_spans test59 58 1 1
 (start_point test59 58 hit59_58)
 (start_point test59 59 hit59_59)))
 (add_spans test59 60 2 2
 (add_spans test59 60 1 1
 (start_point test59 60 hit59_60)
 (start_point test59 61 hit59_61))
 (add_spans test59 62 1 1
 (start_point test59 62 hit59_62)
 (start_point test59 63 hit59_63))))))
#print axioms batch59_1
end SparsePowers.Certificate.Sieve
