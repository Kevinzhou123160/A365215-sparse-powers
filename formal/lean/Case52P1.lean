import Book52

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit52_32 : test52 32 = true := by decide +kernel
private theorem hit52_33 : test52 33 = true := by decide +kernel
private theorem hit52_34 : test52 34 = true := by decide +kernel
private theorem hit52_35 : test52 35 = true := by decide +kernel
private theorem hit52_36 : test52 36 = true := by decide +kernel
private theorem hit52_37 : test52 37 = true := by decide +kernel
private theorem hit52_38 : test52 38 = true := by decide +kernel
private theorem hit52_39 : test52 39 = true := by decide +kernel
private theorem hit52_40 : test52 40 = true := by decide +kernel
private theorem hit52_41 : test52 41 = true := by decide +kernel
private theorem hit52_42 : test52 42 = true := by decide +kernel
private theorem hit52_43 : test52 43 = true := by decide +kernel
private theorem hit52_44 : test52 44 = true := by decide +kernel
private theorem hit52_45 : test52 45 = true := by decide +kernel
private theorem hit52_46 : test52 46 = true := by decide +kernel
private theorem hit52_47 : test52 47 = true := by decide +kernel
private theorem hit52_48 : test52 48 = true := by decide +kernel
private theorem hit52_49 : test52 49 = true := by decide +kernel
private theorem hit52_50 : test52 50 = true := by decide +kernel
private theorem hit52_51 : test52 51 = true := by decide +kernel
private theorem hit52_52 : test52 52 = true := by decide +kernel
private theorem hit52_53 : test52 53 = true := by decide +kernel
private theorem hit52_54 : test52 54 = true := by decide +kernel
private theorem hit52_55 : test52 55 = true := by decide +kernel
private theorem hit52_56 : test52 56 = true := by decide +kernel
private theorem hit52_57 : test52 57 = true := by decide +kernel
private theorem hit52_58 : test52 58 = true := by decide +kernel
private theorem hit52_59 : test52 59 = true := by decide +kernel
private theorem hit52_60 : test52 60 = true := by decide +kernel
private theorem hit52_61 : test52 61 = true := by decide +kernel
private theorem hit52_62 : test52 62 = true := by decide +kernel
private theorem hit52_63 : test52 63 = true := by decide +kernel
theorem batch52_1 : span test52 32 32 :=
  (add_spans test52 32 16 16
 (add_spans test52 32 8 8
 (add_spans test52 32 4 4
 (add_spans test52 32 2 2
 (add_spans test52 32 1 1
 (start_point test52 32 hit52_32)
 (start_point test52 33 hit52_33))
 (add_spans test52 34 1 1
 (start_point test52 34 hit52_34)
 (start_point test52 35 hit52_35)))
 (add_spans test52 36 2 2
 (add_spans test52 36 1 1
 (start_point test52 36 hit52_36)
 (start_point test52 37 hit52_37))
 (add_spans test52 38 1 1
 (start_point test52 38 hit52_38)
 (start_point test52 39 hit52_39))))
 (add_spans test52 40 4 4
 (add_spans test52 40 2 2
 (add_spans test52 40 1 1
 (start_point test52 40 hit52_40)
 (start_point test52 41 hit52_41))
 (add_spans test52 42 1 1
 (start_point test52 42 hit52_42)
 (start_point test52 43 hit52_43)))
 (add_spans test52 44 2 2
 (add_spans test52 44 1 1
 (start_point test52 44 hit52_44)
 (start_point test52 45 hit52_45))
 (add_spans test52 46 1 1
 (start_point test52 46 hit52_46)
 (start_point test52 47 hit52_47)))))
 (add_spans test52 48 8 8
 (add_spans test52 48 4 4
 (add_spans test52 48 2 2
 (add_spans test52 48 1 1
 (start_point test52 48 hit52_48)
 (start_point test52 49 hit52_49))
 (add_spans test52 50 1 1
 (start_point test52 50 hit52_50)
 (start_point test52 51 hit52_51)))
 (add_spans test52 52 2 2
 (add_spans test52 52 1 1
 (start_point test52 52 hit52_52)
 (start_point test52 53 hit52_53))
 (add_spans test52 54 1 1
 (start_point test52 54 hit52_54)
 (start_point test52 55 hit52_55))))
 (add_spans test52 56 4 4
 (add_spans test52 56 2 2
 (add_spans test52 56 1 1
 (start_point test52 56 hit52_56)
 (start_point test52 57 hit52_57))
 (add_spans test52 58 1 1
 (start_point test52 58 hit52_58)
 (start_point test52 59 hit52_59)))
 (add_spans test52 60 2 2
 (add_spans test52 60 1 1
 (start_point test52 60 hit52_60)
 (start_point test52 61 hit52_61))
 (add_spans test52 62 1 1
 (start_point test52 62 hit52_62)
 (start_point test52 63 hit52_63))))))
#print axioms batch52_1
end SparsePowers.Certificate.Sieve
