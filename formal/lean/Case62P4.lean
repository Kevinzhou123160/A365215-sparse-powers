import Book62

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit62_128 : test62 128 = true := by decide +kernel
private theorem hit62_129 : test62 129 = true := by decide +kernel
private theorem hit62_130 : test62 130 = true := by decide +kernel
private theorem hit62_131 : test62 131 = true := by decide +kernel
private theorem hit62_132 : test62 132 = true := by decide +kernel
private theorem hit62_133 : test62 133 = true := by decide +kernel
private theorem hit62_134 : test62 134 = true := by decide +kernel
private theorem hit62_135 : test62 135 = true := by decide +kernel
private theorem hit62_136 : test62 136 = true := by decide +kernel
private theorem hit62_137 : test62 137 = true := by decide +kernel
private theorem hit62_138 : test62 138 = true := by decide +kernel
private theorem hit62_139 : test62 139 = true := by decide +kernel
private theorem hit62_140 : test62 140 = true := by decide +kernel
private theorem hit62_141 : test62 141 = true := by decide +kernel
private theorem hit62_142 : test62 142 = true := by decide +kernel
private theorem hit62_143 : test62 143 = true := by decide +kernel
private theorem hit62_144 : test62 144 = true := by decide +kernel
private theorem hit62_145 : test62 145 = true := by decide +kernel
private theorem hit62_146 : test62 146 = true := by decide +kernel
private theorem hit62_147 : test62 147 = true := by decide +kernel
private theorem hit62_148 : test62 148 = true := by decide +kernel
private theorem hit62_149 : test62 149 = true := by decide +kernel
private theorem hit62_150 : test62 150 = true := by decide +kernel
private theorem hit62_151 : test62 151 = true := by decide +kernel
private theorem hit62_152 : test62 152 = true := by decide +kernel
private theorem hit62_153 : test62 153 = true := by decide +kernel
private theorem hit62_154 : test62 154 = true := by decide +kernel
private theorem hit62_155 : test62 155 = true := by decide +kernel
private theorem hit62_156 : test62 156 = true := by decide +kernel
private theorem hit62_157 : test62 157 = true := by decide +kernel
private theorem hit62_158 : test62 158 = true := by decide +kernel
private theorem hit62_159 : test62 159 = true := by decide +kernel
theorem batch62_4 : span test62 128 32 :=
  (add_spans test62 128 16 16
 (add_spans test62 128 8 8
 (add_spans test62 128 4 4
 (add_spans test62 128 2 2
 (add_spans test62 128 1 1
 (start_point test62 128 hit62_128)
 (start_point test62 129 hit62_129))
 (add_spans test62 130 1 1
 (start_point test62 130 hit62_130)
 (start_point test62 131 hit62_131)))
 (add_spans test62 132 2 2
 (add_spans test62 132 1 1
 (start_point test62 132 hit62_132)
 (start_point test62 133 hit62_133))
 (add_spans test62 134 1 1
 (start_point test62 134 hit62_134)
 (start_point test62 135 hit62_135))))
 (add_spans test62 136 4 4
 (add_spans test62 136 2 2
 (add_spans test62 136 1 1
 (start_point test62 136 hit62_136)
 (start_point test62 137 hit62_137))
 (add_spans test62 138 1 1
 (start_point test62 138 hit62_138)
 (start_point test62 139 hit62_139)))
 (add_spans test62 140 2 2
 (add_spans test62 140 1 1
 (start_point test62 140 hit62_140)
 (start_point test62 141 hit62_141))
 (add_spans test62 142 1 1
 (start_point test62 142 hit62_142)
 (start_point test62 143 hit62_143)))))
 (add_spans test62 144 8 8
 (add_spans test62 144 4 4
 (add_spans test62 144 2 2
 (add_spans test62 144 1 1
 (start_point test62 144 hit62_144)
 (start_point test62 145 hit62_145))
 (add_spans test62 146 1 1
 (start_point test62 146 hit62_146)
 (start_point test62 147 hit62_147)))
 (add_spans test62 148 2 2
 (add_spans test62 148 1 1
 (start_point test62 148 hit62_148)
 (start_point test62 149 hit62_149))
 (add_spans test62 150 1 1
 (start_point test62 150 hit62_150)
 (start_point test62 151 hit62_151))))
 (add_spans test62 152 4 4
 (add_spans test62 152 2 2
 (add_spans test62 152 1 1
 (start_point test62 152 hit62_152)
 (start_point test62 153 hit62_153))
 (add_spans test62 154 1 1
 (start_point test62 154 hit62_154)
 (start_point test62 155 hit62_155)))
 (add_spans test62 156 2 2
 (add_spans test62 156 1 1
 (start_point test62 156 hit62_156)
 (start_point test62 157 hit62_157))
 (add_spans test62 158 1 1
 (start_point test62 158 hit62_158)
 (start_point test62 159 hit62_159))))))
#print axioms batch62_4
end SparsePowers.Certificate.Sieve
