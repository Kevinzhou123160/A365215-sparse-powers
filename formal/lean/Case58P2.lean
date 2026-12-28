import Book58

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit58_64 : test58 64 = true := by decide +kernel
private theorem hit58_65 : test58 65 = true := by decide +kernel
private theorem hit58_66 : test58 66 = true := by decide +kernel
private theorem hit58_67 : test58 67 = true := by decide +kernel
private theorem hit58_68 : test58 68 = true := by decide +kernel
private theorem hit58_69 : test58 69 = true := by decide +kernel
private theorem hit58_70 : test58 70 = true := by decide +kernel
private theorem hit58_71 : test58 71 = true := by decide +kernel
private theorem hit58_72 : test58 72 = true := by decide +kernel
private theorem hit58_73 : test58 73 = true := by decide +kernel
private theorem hit58_74 : test58 74 = true := by decide +kernel
private theorem hit58_75 : test58 75 = true := by decide +kernel
private theorem hit58_76 : test58 76 = true := by decide +kernel
private theorem hit58_77 : test58 77 = true := by decide +kernel
private theorem hit58_78 : test58 78 = true := by decide +kernel
private theorem hit58_79 : test58 79 = true := by decide +kernel
private theorem hit58_80 : test58 80 = true := by decide +kernel
private theorem hit58_81 : test58 81 = true := by decide +kernel
private theorem hit58_82 : test58 82 = true := by decide +kernel
private theorem hit58_83 : test58 83 = true := by decide +kernel
private theorem hit58_84 : test58 84 = true := by decide +kernel
private theorem hit58_85 : test58 85 = true := by decide +kernel
private theorem hit58_86 : test58 86 = true := by decide +kernel
private theorem hit58_87 : test58 87 = true := by decide +kernel
private theorem hit58_88 : test58 88 = true := by decide +kernel
private theorem hit58_89 : test58 89 = true := by decide +kernel
private theorem hit58_90 : test58 90 = true := by decide +kernel
private theorem hit58_91 : test58 91 = true := by decide +kernel
private theorem hit58_92 : test58 92 = true := by decide +kernel
private theorem hit58_93 : test58 93 = true := by decide +kernel
private theorem hit58_94 : test58 94 = true := by decide +kernel
private theorem hit58_95 : test58 95 = true := by decide +kernel
theorem batch58_2 : span test58 64 32 :=
  (add_spans test58 64 16 16
 (add_spans test58 64 8 8
 (add_spans test58 64 4 4
 (add_spans test58 64 2 2
 (add_spans test58 64 1 1
 (start_point test58 64 hit58_64)
 (start_point test58 65 hit58_65))
 (add_spans test58 66 1 1
 (start_point test58 66 hit58_66)
 (start_point test58 67 hit58_67)))
 (add_spans test58 68 2 2
 (add_spans test58 68 1 1
 (start_point test58 68 hit58_68)
 (start_point test58 69 hit58_69))
 (add_spans test58 70 1 1
 (start_point test58 70 hit58_70)
 (start_point test58 71 hit58_71))))
 (add_spans test58 72 4 4
 (add_spans test58 72 2 2
 (add_spans test58 72 1 1
 (start_point test58 72 hit58_72)
 (start_point test58 73 hit58_73))
 (add_spans test58 74 1 1
 (start_point test58 74 hit58_74)
 (start_point test58 75 hit58_75)))
 (add_spans test58 76 2 2
 (add_spans test58 76 1 1
 (start_point test58 76 hit58_76)
 (start_point test58 77 hit58_77))
 (add_spans test58 78 1 1
 (start_point test58 78 hit58_78)
 (start_point test58 79 hit58_79)))))
 (add_spans test58 80 8 8
 (add_spans test58 80 4 4
 (add_spans test58 80 2 2
 (add_spans test58 80 1 1
 (start_point test58 80 hit58_80)
 (start_point test58 81 hit58_81))
 (add_spans test58 82 1 1
 (start_point test58 82 hit58_82)
 (start_point test58 83 hit58_83)))
 (add_spans test58 84 2 2
 (add_spans test58 84 1 1
 (start_point test58 84 hit58_84)
 (start_point test58 85 hit58_85))
 (add_spans test58 86 1 1
 (start_point test58 86 hit58_86)
 (start_point test58 87 hit58_87))))
 (add_spans test58 88 4 4
 (add_spans test58 88 2 2
 (add_spans test58 88 1 1
 (start_point test58 88 hit58_88)
 (start_point test58 89 hit58_89))
 (add_spans test58 90 1 1
 (start_point test58 90 hit58_90)
 (start_point test58 91 hit58_91)))
 (add_spans test58 92 2 2
 (add_spans test58 92 1 1
 (start_point test58 92 hit58_92)
 (start_point test58 93 hit58_93))
 (add_spans test58 94 1 1
 (start_point test58 94 hit58_94)
 (start_point test58 95 hit58_95))))))
#print axioms batch58_2
end SparsePowers.Certificate.Sieve
