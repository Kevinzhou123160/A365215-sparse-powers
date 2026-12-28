import Book53

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit53_32 : test53 32 = true := by decide +kernel
private theorem hit53_33 : test53 33 = true := by decide +kernel
private theorem hit53_34 : test53 34 = true := by decide +kernel
private theorem hit53_35 : test53 35 = true := by decide +kernel
private theorem hit53_36 : test53 36 = true := by decide +kernel
private theorem hit53_37 : test53 37 = true := by decide +kernel
private theorem hit53_38 : test53 38 = true := by decide +kernel
private theorem hit53_39 : test53 39 = true := by decide +kernel
private theorem hit53_40 : test53 40 = true := by decide +kernel
private theorem hit53_41 : test53 41 = true := by decide +kernel
private theorem hit53_42 : test53 42 = true := by decide +kernel
private theorem hit53_43 : test53 43 = true := by decide +kernel
private theorem hit53_44 : test53 44 = true := by decide +kernel
private theorem hit53_45 : test53 45 = true := by decide +kernel
private theorem hit53_46 : test53 46 = true := by decide +kernel
private theorem hit53_47 : test53 47 = true := by decide +kernel
private theorem hit53_48 : test53 48 = true := by decide +kernel
private theorem hit53_49 : test53 49 = true := by decide +kernel
private theorem hit53_50 : test53 50 = true := by decide +kernel
private theorem hit53_51 : test53 51 = true := by decide +kernel
private theorem hit53_52 : test53 52 = true := by decide +kernel
private theorem hit53_53 : test53 53 = true := by decide +kernel
private theorem hit53_54 : test53 54 = true := by decide +kernel
private theorem hit53_55 : test53 55 = true := by decide +kernel
private theorem hit53_56 : test53 56 = true := by decide +kernel
private theorem hit53_57 : test53 57 = true := by decide +kernel
private theorem hit53_58 : test53 58 = true := by decide +kernel
private theorem hit53_59 : test53 59 = true := by decide +kernel
private theorem hit53_60 : test53 60 = true := by decide +kernel
private theorem hit53_61 : test53 61 = true := by decide +kernel
private theorem hit53_62 : test53 62 = true := by decide +kernel
private theorem hit53_63 : test53 63 = true := by decide +kernel
theorem batch53_1 : span test53 32 32 :=
  (add_spans test53 32 16 16
 (add_spans test53 32 8 8
 (add_spans test53 32 4 4
 (add_spans test53 32 2 2
 (add_spans test53 32 1 1
 (start_point test53 32 hit53_32)
 (start_point test53 33 hit53_33))
 (add_spans test53 34 1 1
 (start_point test53 34 hit53_34)
 (start_point test53 35 hit53_35)))
 (add_spans test53 36 2 2
 (add_spans test53 36 1 1
 (start_point test53 36 hit53_36)
 (start_point test53 37 hit53_37))
 (add_spans test53 38 1 1
 (start_point test53 38 hit53_38)
 (start_point test53 39 hit53_39))))
 (add_spans test53 40 4 4
 (add_spans test53 40 2 2
 (add_spans test53 40 1 1
 (start_point test53 40 hit53_40)
 (start_point test53 41 hit53_41))
 (add_spans test53 42 1 1
 (start_point test53 42 hit53_42)
 (start_point test53 43 hit53_43)))
 (add_spans test53 44 2 2
 (add_spans test53 44 1 1
 (start_point test53 44 hit53_44)
 (start_point test53 45 hit53_45))
 (add_spans test53 46 1 1
 (start_point test53 46 hit53_46)
 (start_point test53 47 hit53_47)))))
 (add_spans test53 48 8 8
 (add_spans test53 48 4 4
 (add_spans test53 48 2 2
 (add_spans test53 48 1 1
 (start_point test53 48 hit53_48)
 (start_point test53 49 hit53_49))
 (add_spans test53 50 1 1
 (start_point test53 50 hit53_50)
 (start_point test53 51 hit53_51)))
 (add_spans test53 52 2 2
 (add_spans test53 52 1 1
 (start_point test53 52 hit53_52)
 (start_point test53 53 hit53_53))
 (add_spans test53 54 1 1
 (start_point test53 54 hit53_54)
 (start_point test53 55 hit53_55))))
 (add_spans test53 56 4 4
 (add_spans test53 56 2 2
 (add_spans test53 56 1 1
 (start_point test53 56 hit53_56)
 (start_point test53 57 hit53_57))
 (add_spans test53 58 1 1
 (start_point test53 58 hit53_58)
 (start_point test53 59 hit53_59)))
 (add_spans test53 60 2 2
 (add_spans test53 60 1 1
 (start_point test53 60 hit53_60)
 (start_point test53 61 hit53_61))
 (add_spans test53 62 1 1
 (start_point test53 62 hit53_62)
 (start_point test53 63 hit53_63))))))
#print axioms batch53_1
end SparsePowers.Certificate.Sieve
