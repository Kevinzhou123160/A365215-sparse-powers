import Book56

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit56_32 : test56 32 = true := by decide +kernel
private theorem hit56_33 : test56 33 = true := by decide +kernel
private theorem hit56_34 : test56 34 = true := by decide +kernel
private theorem hit56_35 : test56 35 = true := by decide +kernel
private theorem hit56_36 : test56 36 = true := by decide +kernel
private theorem hit56_37 : test56 37 = true := by decide +kernel
private theorem hit56_38 : test56 38 = true := by decide +kernel
private theorem hit56_39 : test56 39 = true := by decide +kernel
private theorem hit56_40 : test56 40 = true := by decide +kernel
private theorem hit56_41 : test56 41 = true := by decide +kernel
private theorem hit56_42 : test56 42 = true := by decide +kernel
private theorem hit56_43 : test56 43 = true := by decide +kernel
private theorem hit56_44 : test56 44 = true := by decide +kernel
private theorem hit56_45 : test56 45 = true := by decide +kernel
private theorem hit56_46 : test56 46 = true := by decide +kernel
private theorem hit56_47 : test56 47 = true := by decide +kernel
private theorem hit56_48 : test56 48 = true := by decide +kernel
private theorem hit56_49 : test56 49 = true := by decide +kernel
private theorem hit56_50 : test56 50 = true := by decide +kernel
private theorem hit56_51 : test56 51 = true := by decide +kernel
private theorem hit56_52 : test56 52 = true := by decide +kernel
private theorem hit56_53 : test56 53 = true := by decide +kernel
private theorem hit56_54 : test56 54 = true := by decide +kernel
private theorem hit56_55 : test56 55 = true := by decide +kernel
private theorem hit56_56 : test56 56 = true := by decide +kernel
private theorem hit56_57 : test56 57 = true := by decide +kernel
private theorem hit56_58 : test56 58 = true := by decide +kernel
private theorem hit56_59 : test56 59 = true := by decide +kernel
private theorem hit56_60 : test56 60 = true := by decide +kernel
private theorem hit56_61 : test56 61 = true := by decide +kernel
private theorem hit56_62 : test56 62 = true := by decide +kernel
private theorem hit56_63 : test56 63 = true := by decide +kernel
theorem batch56_1 : span test56 32 32 :=
  (add_spans test56 32 16 16
 (add_spans test56 32 8 8
 (add_spans test56 32 4 4
 (add_spans test56 32 2 2
 (add_spans test56 32 1 1
 (start_point test56 32 hit56_32)
 (start_point test56 33 hit56_33))
 (add_spans test56 34 1 1
 (start_point test56 34 hit56_34)
 (start_point test56 35 hit56_35)))
 (add_spans test56 36 2 2
 (add_spans test56 36 1 1
 (start_point test56 36 hit56_36)
 (start_point test56 37 hit56_37))
 (add_spans test56 38 1 1
 (start_point test56 38 hit56_38)
 (start_point test56 39 hit56_39))))
 (add_spans test56 40 4 4
 (add_spans test56 40 2 2
 (add_spans test56 40 1 1
 (start_point test56 40 hit56_40)
 (start_point test56 41 hit56_41))
 (add_spans test56 42 1 1
 (start_point test56 42 hit56_42)
 (start_point test56 43 hit56_43)))
 (add_spans test56 44 2 2
 (add_spans test56 44 1 1
 (start_point test56 44 hit56_44)
 (start_point test56 45 hit56_45))
 (add_spans test56 46 1 1
 (start_point test56 46 hit56_46)
 (start_point test56 47 hit56_47)))))
 (add_spans test56 48 8 8
 (add_spans test56 48 4 4
 (add_spans test56 48 2 2
 (add_spans test56 48 1 1
 (start_point test56 48 hit56_48)
 (start_point test56 49 hit56_49))
 (add_spans test56 50 1 1
 (start_point test56 50 hit56_50)
 (start_point test56 51 hit56_51)))
 (add_spans test56 52 2 2
 (add_spans test56 52 1 1
 (start_point test56 52 hit56_52)
 (start_point test56 53 hit56_53))
 (add_spans test56 54 1 1
 (start_point test56 54 hit56_54)
 (start_point test56 55 hit56_55))))
 (add_spans test56 56 4 4
 (add_spans test56 56 2 2
 (add_spans test56 56 1 1
 (start_point test56 56 hit56_56)
 (start_point test56 57 hit56_57))
 (add_spans test56 58 1 1
 (start_point test56 58 hit56_58)
 (start_point test56 59 hit56_59)))
 (add_spans test56 60 2 2
 (add_spans test56 60 1 1
 (start_point test56 60 hit56_60)
 (start_point test56 61 hit56_61))
 (add_spans test56 62 1 1
 (start_point test56 62 hit56_62)
 (start_point test56 63 hit56_63))))))
#print axioms batch56_1
end SparsePowers.Certificate.Sieve
