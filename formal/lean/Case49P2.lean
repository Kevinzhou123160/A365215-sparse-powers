import Book49

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit49_64 : test49 64 = true := by decide +kernel
private theorem hit49_65 : test49 65 = true := by decide +kernel
private theorem hit49_66 : test49 66 = true := by decide +kernel
private theorem hit49_67 : test49 67 = true := by decide +kernel
private theorem hit49_68 : test49 68 = true := by decide +kernel
private theorem hit49_69 : test49 69 = true := by decide +kernel
private theorem hit49_70 : test49 70 = true := by decide +kernel
private theorem hit49_71 : test49 71 = true := by decide +kernel
private theorem hit49_72 : test49 72 = true := by decide +kernel
private theorem hit49_73 : test49 73 = true := by decide +kernel
private theorem hit49_74 : test49 74 = true := by decide +kernel
private theorem hit49_75 : test49 75 = true := by decide +kernel
private theorem hit49_76 : test49 76 = true := by decide +kernel
private theorem hit49_77 : test49 77 = true := by decide +kernel
private theorem hit49_78 : test49 78 = true := by decide +kernel
private theorem hit49_79 : test49 79 = true := by decide +kernel
private theorem hit49_80 : test49 80 = true := by decide +kernel
private theorem hit49_81 : test49 81 = true := by decide +kernel
private theorem hit49_82 : test49 82 = true := by decide +kernel
private theorem hit49_83 : test49 83 = true := by decide +kernel
private theorem hit49_84 : test49 84 = true := by decide +kernel
private theorem hit49_85 : test49 85 = true := by decide +kernel
private theorem hit49_86 : test49 86 = true := by decide +kernel
private theorem hit49_87 : test49 87 = true := by decide +kernel
private theorem hit49_88 : test49 88 = true := by decide +kernel
private theorem hit49_89 : test49 89 = true := by decide +kernel
private theorem hit49_90 : test49 90 = true := by decide +kernel
private theorem hit49_91 : test49 91 = true := by decide +kernel
private theorem hit49_92 : test49 92 = true := by decide +kernel
private theorem hit49_93 : test49 93 = true := by decide +kernel
private theorem hit49_94 : test49 94 = true := by decide +kernel
private theorem hit49_95 : test49 95 = true := by decide +kernel
theorem batch49_2 : span test49 64 32 :=
  (add_spans test49 64 16 16
 (add_spans test49 64 8 8
 (add_spans test49 64 4 4
 (add_spans test49 64 2 2
 (add_spans test49 64 1 1
 (start_point test49 64 hit49_64)
 (start_point test49 65 hit49_65))
 (add_spans test49 66 1 1
 (start_point test49 66 hit49_66)
 (start_point test49 67 hit49_67)))
 (add_spans test49 68 2 2
 (add_spans test49 68 1 1
 (start_point test49 68 hit49_68)
 (start_point test49 69 hit49_69))
 (add_spans test49 70 1 1
 (start_point test49 70 hit49_70)
 (start_point test49 71 hit49_71))))
 (add_spans test49 72 4 4
 (add_spans test49 72 2 2
 (add_spans test49 72 1 1
 (start_point test49 72 hit49_72)
 (start_point test49 73 hit49_73))
 (add_spans test49 74 1 1
 (start_point test49 74 hit49_74)
 (start_point test49 75 hit49_75)))
 (add_spans test49 76 2 2
 (add_spans test49 76 1 1
 (start_point test49 76 hit49_76)
 (start_point test49 77 hit49_77))
 (add_spans test49 78 1 1
 (start_point test49 78 hit49_78)
 (start_point test49 79 hit49_79)))))
 (add_spans test49 80 8 8
 (add_spans test49 80 4 4
 (add_spans test49 80 2 2
 (add_spans test49 80 1 1
 (start_point test49 80 hit49_80)
 (start_point test49 81 hit49_81))
 (add_spans test49 82 1 1
 (start_point test49 82 hit49_82)
 (start_point test49 83 hit49_83)))
 (add_spans test49 84 2 2
 (add_spans test49 84 1 1
 (start_point test49 84 hit49_84)
 (start_point test49 85 hit49_85))
 (add_spans test49 86 1 1
 (start_point test49 86 hit49_86)
 (start_point test49 87 hit49_87))))
 (add_spans test49 88 4 4
 (add_spans test49 88 2 2
 (add_spans test49 88 1 1
 (start_point test49 88 hit49_88)
 (start_point test49 89 hit49_89))
 (add_spans test49 90 1 1
 (start_point test49 90 hit49_90)
 (start_point test49 91 hit49_91)))
 (add_spans test49 92 2 2
 (add_spans test49 92 1 1
 (start_point test49 92 hit49_92)
 (start_point test49 93 hit49_93))
 (add_spans test49 94 1 1
 (start_point test49 94 hit49_94)
 (start_point test49 95 hit49_95))))))
#print axioms batch49_2
end SparsePowers.Certificate.Sieve
