import Book59

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit59_128 : test59 128 = true := by decide +kernel
private theorem hit59_129 : test59 129 = true := by decide +kernel
private theorem hit59_130 : test59 130 = true := by decide +kernel
private theorem hit59_131 : test59 131 = true := by decide +kernel
private theorem hit59_132 : test59 132 = true := by decide +kernel
private theorem hit59_133 : test59 133 = true := by decide +kernel
private theorem hit59_134 : test59 134 = true := by decide +kernel
private theorem hit59_135 : test59 135 = true := by decide +kernel
private theorem hit59_136 : test59 136 = true := by decide +kernel
private theorem hit59_137 : test59 137 = true := by decide +kernel
private theorem hit59_138 : test59 138 = true := by decide +kernel
private theorem hit59_139 : test59 139 = true := by decide +kernel
private theorem hit59_140 : test59 140 = true := by decide +kernel
private theorem hit59_141 : test59 141 = true := by decide +kernel
private theorem hit59_142 : test59 142 = true := by decide +kernel
private theorem hit59_143 : test59 143 = true := by decide +kernel
private theorem hit59_144 : test59 144 = true := by decide +kernel
private theorem hit59_145 : test59 145 = true := by decide +kernel
private theorem hit59_146 : test59 146 = true := by decide +kernel
private theorem hit59_147 : test59 147 = true := by decide +kernel
private theorem hit59_148 : test59 148 = true := by decide +kernel
private theorem hit59_149 : test59 149 = true := by decide +kernel
private theorem hit59_150 : test59 150 = true := by decide +kernel
private theorem hit59_151 : test59 151 = true := by decide +kernel
private theorem hit59_152 : test59 152 = true := by decide +kernel
private theorem hit59_153 : test59 153 = true := by decide +kernel
private theorem hit59_154 : test59 154 = true := by decide +kernel
private theorem hit59_155 : test59 155 = true := by decide +kernel
private theorem hit59_156 : test59 156 = true := by decide +kernel
private theorem hit59_157 : test59 157 = true := by decide +kernel
private theorem hit59_158 : test59 158 = true := by decide +kernel
private theorem hit59_159 : test59 159 = true := by decide +kernel
theorem batch59_4 : span test59 128 32 :=
  (add_spans test59 128 16 16
 (add_spans test59 128 8 8
 (add_spans test59 128 4 4
 (add_spans test59 128 2 2
 (add_spans test59 128 1 1
 (start_point test59 128 hit59_128)
 (start_point test59 129 hit59_129))
 (add_spans test59 130 1 1
 (start_point test59 130 hit59_130)
 (start_point test59 131 hit59_131)))
 (add_spans test59 132 2 2
 (add_spans test59 132 1 1
 (start_point test59 132 hit59_132)
 (start_point test59 133 hit59_133))
 (add_spans test59 134 1 1
 (start_point test59 134 hit59_134)
 (start_point test59 135 hit59_135))))
 (add_spans test59 136 4 4
 (add_spans test59 136 2 2
 (add_spans test59 136 1 1
 (start_point test59 136 hit59_136)
 (start_point test59 137 hit59_137))
 (add_spans test59 138 1 1
 (start_point test59 138 hit59_138)
 (start_point test59 139 hit59_139)))
 (add_spans test59 140 2 2
 (add_spans test59 140 1 1
 (start_point test59 140 hit59_140)
 (start_point test59 141 hit59_141))
 (add_spans test59 142 1 1
 (start_point test59 142 hit59_142)
 (start_point test59 143 hit59_143)))))
 (add_spans test59 144 8 8
 (add_spans test59 144 4 4
 (add_spans test59 144 2 2
 (add_spans test59 144 1 1
 (start_point test59 144 hit59_144)
 (start_point test59 145 hit59_145))
 (add_spans test59 146 1 1
 (start_point test59 146 hit59_146)
 (start_point test59 147 hit59_147)))
 (add_spans test59 148 2 2
 (add_spans test59 148 1 1
 (start_point test59 148 hit59_148)
 (start_point test59 149 hit59_149))
 (add_spans test59 150 1 1
 (start_point test59 150 hit59_150)
 (start_point test59 151 hit59_151))))
 (add_spans test59 152 4 4
 (add_spans test59 152 2 2
 (add_spans test59 152 1 1
 (start_point test59 152 hit59_152)
 (start_point test59 153 hit59_153))
 (add_spans test59 154 1 1
 (start_point test59 154 hit59_154)
 (start_point test59 155 hit59_155)))
 (add_spans test59 156 2 2
 (add_spans test59 156 1 1
 (start_point test59 156 hit59_156)
 (start_point test59 157 hit59_157))
 (add_spans test59 158 1 1
 (start_point test59 158 hit59_158)
 (start_point test59 159 hit59_159))))))
#print axioms batch59_4
end SparsePowers.Certificate.Sieve
