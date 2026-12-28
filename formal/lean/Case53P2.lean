import Book53

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit53_64 : test53 64 = true := by decide +kernel
private theorem hit53_65 : test53 65 = true := by decide +kernel
private theorem hit53_66 : test53 66 = true := by decide +kernel
private theorem hit53_67 : test53 67 = true := by decide +kernel
private theorem hit53_68 : test53 68 = true := by decide +kernel
private theorem hit53_69 : test53 69 = true := by decide +kernel
private theorem hit53_70 : test53 70 = true := by decide +kernel
private theorem hit53_71 : test53 71 = true := by decide +kernel
private theorem hit53_72 : test53 72 = true := by decide +kernel
private theorem hit53_73 : test53 73 = true := by decide +kernel
private theorem hit53_74 : test53 74 = true := by decide +kernel
private theorem hit53_75 : test53 75 = true := by decide +kernel
private theorem hit53_76 : test53 76 = true := by decide +kernel
private theorem hit53_77 : test53 77 = true := by decide +kernel
private theorem hit53_78 : test53 78 = true := by decide +kernel
private theorem hit53_79 : test53 79 = true := by decide +kernel
private theorem hit53_80 : test53 80 = true := by decide +kernel
private theorem hit53_81 : test53 81 = true := by decide +kernel
private theorem hit53_82 : test53 82 = true := by decide +kernel
private theorem hit53_83 : test53 83 = true := by decide +kernel
private theorem hit53_84 : test53 84 = true := by decide +kernel
private theorem hit53_85 : test53 85 = true := by decide +kernel
private theorem hit53_86 : test53 86 = true := by decide +kernel
private theorem hit53_87 : test53 87 = true := by decide +kernel
private theorem hit53_88 : test53 88 = true := by decide +kernel
private theorem hit53_89 : test53 89 = true := by decide +kernel
private theorem hit53_90 : test53 90 = true := by decide +kernel
private theorem hit53_91 : test53 91 = true := by decide +kernel
private theorem hit53_92 : test53 92 = true := by decide +kernel
private theorem hit53_93 : test53 93 = true := by decide +kernel
private theorem hit53_94 : test53 94 = true := by decide +kernel
private theorem hit53_95 : test53 95 = true := by decide +kernel
theorem batch53_2 : span test53 64 32 :=
  (add_spans test53 64 16 16
 (add_spans test53 64 8 8
 (add_spans test53 64 4 4
 (add_spans test53 64 2 2
 (add_spans test53 64 1 1
 (start_point test53 64 hit53_64)
 (start_point test53 65 hit53_65))
 (add_spans test53 66 1 1
 (start_point test53 66 hit53_66)
 (start_point test53 67 hit53_67)))
 (add_spans test53 68 2 2
 (add_spans test53 68 1 1
 (start_point test53 68 hit53_68)
 (start_point test53 69 hit53_69))
 (add_spans test53 70 1 1
 (start_point test53 70 hit53_70)
 (start_point test53 71 hit53_71))))
 (add_spans test53 72 4 4
 (add_spans test53 72 2 2
 (add_spans test53 72 1 1
 (start_point test53 72 hit53_72)
 (start_point test53 73 hit53_73))
 (add_spans test53 74 1 1
 (start_point test53 74 hit53_74)
 (start_point test53 75 hit53_75)))
 (add_spans test53 76 2 2
 (add_spans test53 76 1 1
 (start_point test53 76 hit53_76)
 (start_point test53 77 hit53_77))
 (add_spans test53 78 1 1
 (start_point test53 78 hit53_78)
 (start_point test53 79 hit53_79)))))
 (add_spans test53 80 8 8
 (add_spans test53 80 4 4
 (add_spans test53 80 2 2
 (add_spans test53 80 1 1
 (start_point test53 80 hit53_80)
 (start_point test53 81 hit53_81))
 (add_spans test53 82 1 1
 (start_point test53 82 hit53_82)
 (start_point test53 83 hit53_83)))
 (add_spans test53 84 2 2
 (add_spans test53 84 1 1
 (start_point test53 84 hit53_84)
 (start_point test53 85 hit53_85))
 (add_spans test53 86 1 1
 (start_point test53 86 hit53_86)
 (start_point test53 87 hit53_87))))
 (add_spans test53 88 4 4
 (add_spans test53 88 2 2
 (add_spans test53 88 1 1
 (start_point test53 88 hit53_88)
 (start_point test53 89 hit53_89))
 (add_spans test53 90 1 1
 (start_point test53 90 hit53_90)
 (start_point test53 91 hit53_91)))
 (add_spans test53 92 2 2
 (add_spans test53 92 1 1
 (start_point test53 92 hit53_92)
 (start_point test53 93 hit53_93))
 (add_spans test53 94 1 1
 (start_point test53 94 hit53_94)
 (start_point test53 95 hit53_95))))))
#print axioms batch53_2
end SparsePowers.Certificate.Sieve
