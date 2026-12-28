import Book53

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit53_128 : test53 128 = true := by decide +kernel
private theorem hit53_129 : test53 129 = true := by decide +kernel
private theorem hit53_130 : test53 130 = true := by decide +kernel
private theorem hit53_131 : test53 131 = true := by decide +kernel
private theorem hit53_132 : test53 132 = true := by decide +kernel
private theorem hit53_133 : test53 133 = true := by decide +kernel
private theorem hit53_134 : test53 134 = true := by decide +kernel
private theorem hit53_135 : test53 135 = true := by decide +kernel
private theorem hit53_136 : test53 136 = true := by decide +kernel
private theorem hit53_137 : test53 137 = true := by decide +kernel
private theorem hit53_138 : test53 138 = true := by decide +kernel
private theorem hit53_139 : test53 139 = true := by decide +kernel
private theorem hit53_140 : test53 140 = true := by decide +kernel
private theorem hit53_141 : test53 141 = true := by decide +kernel
private theorem hit53_142 : test53 142 = true := by decide +kernel
private theorem hit53_143 : test53 143 = true := by decide +kernel
private theorem hit53_144 : test53 144 = true := by decide +kernel
private theorem hit53_145 : test53 145 = true := by decide +kernel
private theorem hit53_146 : test53 146 = true := by decide +kernel
private theorem hit53_147 : test53 147 = true := by decide +kernel
private theorem hit53_148 : test53 148 = true := by decide +kernel
private theorem hit53_149 : test53 149 = true := by decide +kernel
private theorem hit53_150 : test53 150 = true := by decide +kernel
private theorem hit53_151 : test53 151 = true := by decide +kernel
private theorem hit53_152 : test53 152 = true := by decide +kernel
private theorem hit53_153 : test53 153 = true := by decide +kernel
private theorem hit53_154 : test53 154 = true := by decide +kernel
private theorem hit53_155 : test53 155 = true := by decide +kernel
private theorem hit53_156 : test53 156 = true := by decide +kernel
private theorem hit53_157 : test53 157 = true := by decide +kernel
private theorem hit53_158 : test53 158 = true := by decide +kernel
private theorem hit53_159 : test53 159 = true := by decide +kernel
theorem batch53_4 : span test53 128 32 :=
  (add_spans test53 128 16 16
 (add_spans test53 128 8 8
 (add_spans test53 128 4 4
 (add_spans test53 128 2 2
 (add_spans test53 128 1 1
 (start_point test53 128 hit53_128)
 (start_point test53 129 hit53_129))
 (add_spans test53 130 1 1
 (start_point test53 130 hit53_130)
 (start_point test53 131 hit53_131)))
 (add_spans test53 132 2 2
 (add_spans test53 132 1 1
 (start_point test53 132 hit53_132)
 (start_point test53 133 hit53_133))
 (add_spans test53 134 1 1
 (start_point test53 134 hit53_134)
 (start_point test53 135 hit53_135))))
 (add_spans test53 136 4 4
 (add_spans test53 136 2 2
 (add_spans test53 136 1 1
 (start_point test53 136 hit53_136)
 (start_point test53 137 hit53_137))
 (add_spans test53 138 1 1
 (start_point test53 138 hit53_138)
 (start_point test53 139 hit53_139)))
 (add_spans test53 140 2 2
 (add_spans test53 140 1 1
 (start_point test53 140 hit53_140)
 (start_point test53 141 hit53_141))
 (add_spans test53 142 1 1
 (start_point test53 142 hit53_142)
 (start_point test53 143 hit53_143)))))
 (add_spans test53 144 8 8
 (add_spans test53 144 4 4
 (add_spans test53 144 2 2
 (add_spans test53 144 1 1
 (start_point test53 144 hit53_144)
 (start_point test53 145 hit53_145))
 (add_spans test53 146 1 1
 (start_point test53 146 hit53_146)
 (start_point test53 147 hit53_147)))
 (add_spans test53 148 2 2
 (add_spans test53 148 1 1
 (start_point test53 148 hit53_148)
 (start_point test53 149 hit53_149))
 (add_spans test53 150 1 1
 (start_point test53 150 hit53_150)
 (start_point test53 151 hit53_151))))
 (add_spans test53 152 4 4
 (add_spans test53 152 2 2
 (add_spans test53 152 1 1
 (start_point test53 152 hit53_152)
 (start_point test53 153 hit53_153))
 (add_spans test53 154 1 1
 (start_point test53 154 hit53_154)
 (start_point test53 155 hit53_155)))
 (add_spans test53 156 2 2
 (add_spans test53 156 1 1
 (start_point test53 156 hit53_156)
 (start_point test53 157 hit53_157))
 (add_spans test53 158 1 1
 (start_point test53 158 hit53_158)
 (start_point test53 159 hit53_159))))))
#print axioms batch53_4
end SparsePowers.Certificate.Sieve
