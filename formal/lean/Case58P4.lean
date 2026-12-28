import Book58

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit58_128 : test58 128 = true := by decide +kernel
private theorem hit58_129 : test58 129 = true := by decide +kernel
private theorem hit58_130 : test58 130 = true := by decide +kernel
private theorem hit58_131 : test58 131 = true := by decide +kernel
private theorem hit58_132 : test58 132 = true := by decide +kernel
private theorem hit58_133 : test58 133 = true := by decide +kernel
private theorem hit58_134 : test58 134 = true := by decide +kernel
private theorem hit58_135 : test58 135 = true := by decide +kernel
private theorem hit58_136 : test58 136 = true := by decide +kernel
private theorem hit58_137 : test58 137 = true := by decide +kernel
private theorem hit58_138 : test58 138 = true := by decide +kernel
private theorem hit58_139 : test58 139 = true := by decide +kernel
private theorem hit58_140 : test58 140 = true := by decide +kernel
private theorem hit58_141 : test58 141 = true := by decide +kernel
private theorem hit58_142 : test58 142 = true := by decide +kernel
private theorem hit58_143 : test58 143 = true := by decide +kernel
private theorem hit58_144 : test58 144 = true := by decide +kernel
private theorem hit58_145 : test58 145 = true := by decide +kernel
private theorem hit58_146 : test58 146 = true := by decide +kernel
private theorem hit58_147 : test58 147 = true := by decide +kernel
private theorem hit58_148 : test58 148 = true := by decide +kernel
private theorem hit58_149 : test58 149 = true := by decide +kernel
private theorem hit58_150 : test58 150 = true := by decide +kernel
private theorem hit58_151 : test58 151 = true := by decide +kernel
private theorem hit58_152 : test58 152 = true := by decide +kernel
private theorem hit58_153 : test58 153 = true := by decide +kernel
private theorem hit58_154 : test58 154 = true := by decide +kernel
private theorem hit58_155 : test58 155 = true := by decide +kernel
private theorem hit58_156 : test58 156 = true := by decide +kernel
private theorem hit58_157 : test58 157 = true := by decide +kernel
private theorem hit58_158 : test58 158 = true := by decide +kernel
private theorem hit58_159 : test58 159 = true := by decide +kernel
theorem batch58_4 : span test58 128 32 :=
  (add_spans test58 128 16 16
 (add_spans test58 128 8 8
 (add_spans test58 128 4 4
 (add_spans test58 128 2 2
 (add_spans test58 128 1 1
 (start_point test58 128 hit58_128)
 (start_point test58 129 hit58_129))
 (add_spans test58 130 1 1
 (start_point test58 130 hit58_130)
 (start_point test58 131 hit58_131)))
 (add_spans test58 132 2 2
 (add_spans test58 132 1 1
 (start_point test58 132 hit58_132)
 (start_point test58 133 hit58_133))
 (add_spans test58 134 1 1
 (start_point test58 134 hit58_134)
 (start_point test58 135 hit58_135))))
 (add_spans test58 136 4 4
 (add_spans test58 136 2 2
 (add_spans test58 136 1 1
 (start_point test58 136 hit58_136)
 (start_point test58 137 hit58_137))
 (add_spans test58 138 1 1
 (start_point test58 138 hit58_138)
 (start_point test58 139 hit58_139)))
 (add_spans test58 140 2 2
 (add_spans test58 140 1 1
 (start_point test58 140 hit58_140)
 (start_point test58 141 hit58_141))
 (add_spans test58 142 1 1
 (start_point test58 142 hit58_142)
 (start_point test58 143 hit58_143)))))
 (add_spans test58 144 8 8
 (add_spans test58 144 4 4
 (add_spans test58 144 2 2
 (add_spans test58 144 1 1
 (start_point test58 144 hit58_144)
 (start_point test58 145 hit58_145))
 (add_spans test58 146 1 1
 (start_point test58 146 hit58_146)
 (start_point test58 147 hit58_147)))
 (add_spans test58 148 2 2
 (add_spans test58 148 1 1
 (start_point test58 148 hit58_148)
 (start_point test58 149 hit58_149))
 (add_spans test58 150 1 1
 (start_point test58 150 hit58_150)
 (start_point test58 151 hit58_151))))
 (add_spans test58 152 4 4
 (add_spans test58 152 2 2
 (add_spans test58 152 1 1
 (start_point test58 152 hit58_152)
 (start_point test58 153 hit58_153))
 (add_spans test58 154 1 1
 (start_point test58 154 hit58_154)
 (start_point test58 155 hit58_155)))
 (add_spans test58 156 2 2
 (add_spans test58 156 1 1
 (start_point test58 156 hit58_156)
 (start_point test58 157 hit58_157))
 (add_spans test58 158 1 1
 (start_point test58 158 hit58_158)
 (start_point test58 159 hit58_159))))))
#print axioms batch58_4
end SparsePowers.Certificate.Sieve
