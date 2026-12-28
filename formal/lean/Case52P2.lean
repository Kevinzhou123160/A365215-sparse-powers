import Book52

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit52_64 : test52 64 = true := by decide +kernel
private theorem hit52_65 : test52 65 = true := by decide +kernel
private theorem hit52_66 : test52 66 = true := by decide +kernel
private theorem hit52_67 : test52 67 = true := by decide +kernel
private theorem hit52_68 : test52 68 = true := by decide +kernel
private theorem hit52_69 : test52 69 = true := by decide +kernel
private theorem hit52_70 : test52 70 = true := by decide +kernel
private theorem hit52_71 : test52 71 = true := by decide +kernel
private theorem hit52_72 : test52 72 = true := by decide +kernel
private theorem hit52_73 : test52 73 = true := by decide +kernel
private theorem hit52_74 : test52 74 = true := by decide +kernel
private theorem hit52_75 : test52 75 = true := by decide +kernel
private theorem hit52_76 : test52 76 = true := by decide +kernel
private theorem hit52_77 : test52 77 = true := by decide +kernel
private theorem hit52_78 : test52 78 = true := by decide +kernel
private theorem hit52_79 : test52 79 = true := by decide +kernel
private theorem hit52_80 : test52 80 = true := by decide +kernel
private theorem hit52_81 : test52 81 = true := by decide +kernel
private theorem hit52_82 : test52 82 = true := by decide +kernel
private theorem hit52_83 : test52 83 = true := by decide +kernel
private theorem hit52_84 : test52 84 = true := by decide +kernel
private theorem hit52_85 : test52 85 = true := by decide +kernel
private theorem hit52_86 : test52 86 = true := by decide +kernel
private theorem hit52_87 : test52 87 = true := by decide +kernel
private theorem hit52_88 : test52 88 = true := by decide +kernel
private theorem hit52_89 : test52 89 = true := by decide +kernel
private theorem hit52_90 : test52 90 = true := by decide +kernel
private theorem hit52_91 : test52 91 = true := by decide +kernel
private theorem hit52_92 : test52 92 = true := by decide +kernel
private theorem hit52_93 : test52 93 = true := by decide +kernel
private theorem hit52_94 : test52 94 = true := by decide +kernel
private theorem hit52_95 : test52 95 = true := by decide +kernel
theorem batch52_2 : span test52 64 32 :=
  (add_spans test52 64 16 16
 (add_spans test52 64 8 8
 (add_spans test52 64 4 4
 (add_spans test52 64 2 2
 (add_spans test52 64 1 1
 (start_point test52 64 hit52_64)
 (start_point test52 65 hit52_65))
 (add_spans test52 66 1 1
 (start_point test52 66 hit52_66)
 (start_point test52 67 hit52_67)))
 (add_spans test52 68 2 2
 (add_spans test52 68 1 1
 (start_point test52 68 hit52_68)
 (start_point test52 69 hit52_69))
 (add_spans test52 70 1 1
 (start_point test52 70 hit52_70)
 (start_point test52 71 hit52_71))))
 (add_spans test52 72 4 4
 (add_spans test52 72 2 2
 (add_spans test52 72 1 1
 (start_point test52 72 hit52_72)
 (start_point test52 73 hit52_73))
 (add_spans test52 74 1 1
 (start_point test52 74 hit52_74)
 (start_point test52 75 hit52_75)))
 (add_spans test52 76 2 2
 (add_spans test52 76 1 1
 (start_point test52 76 hit52_76)
 (start_point test52 77 hit52_77))
 (add_spans test52 78 1 1
 (start_point test52 78 hit52_78)
 (start_point test52 79 hit52_79)))))
 (add_spans test52 80 8 8
 (add_spans test52 80 4 4
 (add_spans test52 80 2 2
 (add_spans test52 80 1 1
 (start_point test52 80 hit52_80)
 (start_point test52 81 hit52_81))
 (add_spans test52 82 1 1
 (start_point test52 82 hit52_82)
 (start_point test52 83 hit52_83)))
 (add_spans test52 84 2 2
 (add_spans test52 84 1 1
 (start_point test52 84 hit52_84)
 (start_point test52 85 hit52_85))
 (add_spans test52 86 1 1
 (start_point test52 86 hit52_86)
 (start_point test52 87 hit52_87))))
 (add_spans test52 88 4 4
 (add_spans test52 88 2 2
 (add_spans test52 88 1 1
 (start_point test52 88 hit52_88)
 (start_point test52 89 hit52_89))
 (add_spans test52 90 1 1
 (start_point test52 90 hit52_90)
 (start_point test52 91 hit52_91)))
 (add_spans test52 92 2 2
 (add_spans test52 92 1 1
 (start_point test52 92 hit52_92)
 (start_point test52 93 hit52_93))
 (add_spans test52 94 1 1
 (start_point test52 94 hit52_94)
 (start_point test52 95 hit52_95))))))
#print axioms batch52_2
end SparsePowers.Certificate.Sieve
