import Book62

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit62_32 : test62 32 = true := by decide +kernel
private theorem hit62_33 : test62 33 = true := by decide +kernel
private theorem hit62_34 : test62 34 = true := by decide +kernel
private theorem hit62_35 : test62 35 = true := by decide +kernel
private theorem hit62_36 : test62 36 = true := by decide +kernel
private theorem hit62_37 : test62 37 = true := by decide +kernel
private theorem hit62_38 : test62 38 = true := by decide +kernel
private theorem hit62_39 : test62 39 = true := by decide +kernel
private theorem hit62_40 : test62 40 = true := by decide +kernel
private theorem hit62_41 : test62 41 = true := by decide +kernel
private theorem hit62_42 : test62 42 = true := by decide +kernel
private theorem hit62_43 : test62 43 = true := by decide +kernel
private theorem hit62_44 : test62 44 = true := by decide +kernel
private theorem hit62_45 : test62 45 = true := by decide +kernel
private theorem hit62_46 : test62 46 = true := by decide +kernel
private theorem hit62_47 : test62 47 = true := by decide +kernel
private theorem hit62_48 : test62 48 = true := by decide +kernel
private theorem hit62_49 : test62 49 = true := by decide +kernel
private theorem hit62_50 : test62 50 = true := by decide +kernel
private theorem hit62_51 : test62 51 = true := by decide +kernel
private theorem hit62_52 : test62 52 = true := by decide +kernel
private theorem hit62_53 : test62 53 = true := by decide +kernel
private theorem hit62_54 : test62 54 = true := by decide +kernel
private theorem hit62_55 : test62 55 = true := by decide +kernel
private theorem hit62_56 : test62 56 = true := by decide +kernel
private theorem hit62_57 : test62 57 = true := by decide +kernel
private theorem hit62_58 : test62 58 = true := by decide +kernel
private theorem hit62_59 : test62 59 = true := by decide +kernel
private theorem hit62_60 : test62 60 = true := by decide +kernel
private theorem hit62_61 : test62 61 = true := by decide +kernel
private theorem hit62_62 : test62 62 = true := by decide +kernel
private theorem hit62_63 : test62 63 = true := by decide +kernel
theorem batch62_1 : span test62 32 32 :=
  (add_spans test62 32 16 16
 (add_spans test62 32 8 8
 (add_spans test62 32 4 4
 (add_spans test62 32 2 2
 (add_spans test62 32 1 1
 (start_point test62 32 hit62_32)
 (start_point test62 33 hit62_33))
 (add_spans test62 34 1 1
 (start_point test62 34 hit62_34)
 (start_point test62 35 hit62_35)))
 (add_spans test62 36 2 2
 (add_spans test62 36 1 1
 (start_point test62 36 hit62_36)
 (start_point test62 37 hit62_37))
 (add_spans test62 38 1 1
 (start_point test62 38 hit62_38)
 (start_point test62 39 hit62_39))))
 (add_spans test62 40 4 4
 (add_spans test62 40 2 2
 (add_spans test62 40 1 1
 (start_point test62 40 hit62_40)
 (start_point test62 41 hit62_41))
 (add_spans test62 42 1 1
 (start_point test62 42 hit62_42)
 (start_point test62 43 hit62_43)))
 (add_spans test62 44 2 2
 (add_spans test62 44 1 1
 (start_point test62 44 hit62_44)
 (start_point test62 45 hit62_45))
 (add_spans test62 46 1 1
 (start_point test62 46 hit62_46)
 (start_point test62 47 hit62_47)))))
 (add_spans test62 48 8 8
 (add_spans test62 48 4 4
 (add_spans test62 48 2 2
 (add_spans test62 48 1 1
 (start_point test62 48 hit62_48)
 (start_point test62 49 hit62_49))
 (add_spans test62 50 1 1
 (start_point test62 50 hit62_50)
 (start_point test62 51 hit62_51)))
 (add_spans test62 52 2 2
 (add_spans test62 52 1 1
 (start_point test62 52 hit62_52)
 (start_point test62 53 hit62_53))
 (add_spans test62 54 1 1
 (start_point test62 54 hit62_54)
 (start_point test62 55 hit62_55))))
 (add_spans test62 56 4 4
 (add_spans test62 56 2 2
 (add_spans test62 56 1 1
 (start_point test62 56 hit62_56)
 (start_point test62 57 hit62_57))
 (add_spans test62 58 1 1
 (start_point test62 58 hit62_58)
 (start_point test62 59 hit62_59)))
 (add_spans test62 60 2 2
 (add_spans test62 60 1 1
 (start_point test62 60 hit62_60)
 (start_point test62 61 hit62_61))
 (add_spans test62 62 1 1
 (start_point test62 62 hit62_62)
 (start_point test62 63 hit62_63))))))
#print axioms batch62_1
end SparsePowers.Certificate.Sieve
