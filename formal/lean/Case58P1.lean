import Book58

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit58_32 : test58 32 = true := by decide +kernel
private theorem hit58_33 : test58 33 = true := by decide +kernel
private theorem hit58_34 : test58 34 = true := by decide +kernel
private theorem hit58_35 : test58 35 = true := by decide +kernel
private theorem hit58_36 : test58 36 = true := by decide +kernel
private theorem hit58_37 : test58 37 = true := by decide +kernel
private theorem hit58_38 : test58 38 = true := by decide +kernel
private theorem hit58_39 : test58 39 = true := by decide +kernel
private theorem hit58_40 : test58 40 = true := by decide +kernel
private theorem hit58_41 : test58 41 = true := by decide +kernel
private theorem hit58_42 : test58 42 = true := by decide +kernel
private theorem hit58_43 : test58 43 = true := by decide +kernel
private theorem hit58_44 : test58 44 = true := by decide +kernel
private theorem hit58_45 : test58 45 = true := by decide +kernel
private theorem hit58_46 : test58 46 = true := by decide +kernel
private theorem hit58_47 : test58 47 = true := by decide +kernel
private theorem hit58_48 : test58 48 = true := by decide +kernel
private theorem hit58_49 : test58 49 = true := by decide +kernel
private theorem hit58_50 : test58 50 = true := by decide +kernel
private theorem hit58_51 : test58 51 = true := by decide +kernel
private theorem hit58_52 : test58 52 = true := by decide +kernel
private theorem hit58_53 : test58 53 = true := by decide +kernel
private theorem hit58_54 : test58 54 = true := by decide +kernel
private theorem hit58_55 : test58 55 = true := by decide +kernel
private theorem hit58_56 : test58 56 = true := by decide +kernel
private theorem hit58_57 : test58 57 = true := by decide +kernel
private theorem hit58_58 : test58 58 = true := by decide +kernel
private theorem hit58_59 : test58 59 = true := by decide +kernel
private theorem hit58_60 : test58 60 = true := by decide +kernel
private theorem hit58_61 : test58 61 = true := by decide +kernel
private theorem hit58_62 : test58 62 = true := by decide +kernel
private theorem hit58_63 : test58 63 = true := by decide +kernel
theorem batch58_1 : span test58 32 32 :=
  (add_spans test58 32 16 16
 (add_spans test58 32 8 8
 (add_spans test58 32 4 4
 (add_spans test58 32 2 2
 (add_spans test58 32 1 1
 (start_point test58 32 hit58_32)
 (start_point test58 33 hit58_33))
 (add_spans test58 34 1 1
 (start_point test58 34 hit58_34)
 (start_point test58 35 hit58_35)))
 (add_spans test58 36 2 2
 (add_spans test58 36 1 1
 (start_point test58 36 hit58_36)
 (start_point test58 37 hit58_37))
 (add_spans test58 38 1 1
 (start_point test58 38 hit58_38)
 (start_point test58 39 hit58_39))))
 (add_spans test58 40 4 4
 (add_spans test58 40 2 2
 (add_spans test58 40 1 1
 (start_point test58 40 hit58_40)
 (start_point test58 41 hit58_41))
 (add_spans test58 42 1 1
 (start_point test58 42 hit58_42)
 (start_point test58 43 hit58_43)))
 (add_spans test58 44 2 2
 (add_spans test58 44 1 1
 (start_point test58 44 hit58_44)
 (start_point test58 45 hit58_45))
 (add_spans test58 46 1 1
 (start_point test58 46 hit58_46)
 (start_point test58 47 hit58_47)))))
 (add_spans test58 48 8 8
 (add_spans test58 48 4 4
 (add_spans test58 48 2 2
 (add_spans test58 48 1 1
 (start_point test58 48 hit58_48)
 (start_point test58 49 hit58_49))
 (add_spans test58 50 1 1
 (start_point test58 50 hit58_50)
 (start_point test58 51 hit58_51)))
 (add_spans test58 52 2 2
 (add_spans test58 52 1 1
 (start_point test58 52 hit58_52)
 (start_point test58 53 hit58_53))
 (add_spans test58 54 1 1
 (start_point test58 54 hit58_54)
 (start_point test58 55 hit58_55))))
 (add_spans test58 56 4 4
 (add_spans test58 56 2 2
 (add_spans test58 56 1 1
 (start_point test58 56 hit58_56)
 (start_point test58 57 hit58_57))
 (add_spans test58 58 1 1
 (start_point test58 58 hit58_58)
 (start_point test58 59 hit58_59)))
 (add_spans test58 60 2 2
 (add_spans test58 60 1 1
 (start_point test58 60 hit58_60)
 (start_point test58 61 hit58_61))
 (add_spans test58 62 1 1
 (start_point test58 62 hit58_62)
 (start_point test58 63 hit58_63))))))
#print axioms batch58_1
end SparsePowers.Certificate.Sieve
