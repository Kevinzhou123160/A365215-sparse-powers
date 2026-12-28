import Book49

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit49_128 : test49 128 = true := by decide +kernel
private theorem hit49_129 : test49 129 = true := by decide +kernel
private theorem hit49_130 : test49 130 = true := by decide +kernel
private theorem hit49_131 : test49 131 = true := by decide +kernel
private theorem hit49_132 : test49 132 = true := by decide +kernel
private theorem hit49_133 : test49 133 = true := by decide +kernel
private theorem hit49_134 : test49 134 = true := by decide +kernel
private theorem hit49_135 : test49 135 = true := by decide +kernel
private theorem hit49_136 : test49 136 = true := by decide +kernel
private theorem hit49_137 : test49 137 = true := by decide +kernel
private theorem hit49_138 : test49 138 = true := by decide +kernel
private theorem hit49_139 : test49 139 = true := by decide +kernel
private theorem hit49_140 : test49 140 = true := by decide +kernel
private theorem hit49_141 : test49 141 = true := by decide +kernel
private theorem hit49_142 : test49 142 = true := by decide +kernel
private theorem hit49_143 : test49 143 = true := by decide +kernel
private theorem hit49_144 : test49 144 = true := by decide +kernel
private theorem hit49_145 : test49 145 = true := by decide +kernel
private theorem hit49_146 : test49 146 = true := by decide +kernel
private theorem hit49_147 : test49 147 = true := by decide +kernel
private theorem hit49_148 : test49 148 = true := by decide +kernel
private theorem hit49_149 : test49 149 = true := by decide +kernel
private theorem hit49_150 : test49 150 = true := by decide +kernel
private theorem hit49_151 : test49 151 = true := by decide +kernel
private theorem hit49_152 : test49 152 = true := by decide +kernel
private theorem hit49_153 : test49 153 = true := by decide +kernel
private theorem hit49_154 : test49 154 = true := by decide +kernel
private theorem hit49_155 : test49 155 = true := by decide +kernel
private theorem hit49_156 : test49 156 = true := by decide +kernel
private theorem hit49_157 : test49 157 = true := by decide +kernel
private theorem hit49_158 : test49 158 = true := by decide +kernel
private theorem hit49_159 : test49 159 = true := by decide +kernel
theorem batch49_4 : span test49 128 32 :=
  (add_spans test49 128 16 16
 (add_spans test49 128 8 8
 (add_spans test49 128 4 4
 (add_spans test49 128 2 2
 (add_spans test49 128 1 1
 (start_point test49 128 hit49_128)
 (start_point test49 129 hit49_129))
 (add_spans test49 130 1 1
 (start_point test49 130 hit49_130)
 (start_point test49 131 hit49_131)))
 (add_spans test49 132 2 2
 (add_spans test49 132 1 1
 (start_point test49 132 hit49_132)
 (start_point test49 133 hit49_133))
 (add_spans test49 134 1 1
 (start_point test49 134 hit49_134)
 (start_point test49 135 hit49_135))))
 (add_spans test49 136 4 4
 (add_spans test49 136 2 2
 (add_spans test49 136 1 1
 (start_point test49 136 hit49_136)
 (start_point test49 137 hit49_137))
 (add_spans test49 138 1 1
 (start_point test49 138 hit49_138)
 (start_point test49 139 hit49_139)))
 (add_spans test49 140 2 2
 (add_spans test49 140 1 1
 (start_point test49 140 hit49_140)
 (start_point test49 141 hit49_141))
 (add_spans test49 142 1 1
 (start_point test49 142 hit49_142)
 (start_point test49 143 hit49_143)))))
 (add_spans test49 144 8 8
 (add_spans test49 144 4 4
 (add_spans test49 144 2 2
 (add_spans test49 144 1 1
 (start_point test49 144 hit49_144)
 (start_point test49 145 hit49_145))
 (add_spans test49 146 1 1
 (start_point test49 146 hit49_146)
 (start_point test49 147 hit49_147)))
 (add_spans test49 148 2 2
 (add_spans test49 148 1 1
 (start_point test49 148 hit49_148)
 (start_point test49 149 hit49_149))
 (add_spans test49 150 1 1
 (start_point test49 150 hit49_150)
 (start_point test49 151 hit49_151))))
 (add_spans test49 152 4 4
 (add_spans test49 152 2 2
 (add_spans test49 152 1 1
 (start_point test49 152 hit49_152)
 (start_point test49 153 hit49_153))
 (add_spans test49 154 1 1
 (start_point test49 154 hit49_154)
 (start_point test49 155 hit49_155)))
 (add_spans test49 156 2 2
 (add_spans test49 156 1 1
 (start_point test49 156 hit49_156)
 (start_point test49 157 hit49_157))
 (add_spans test49 158 1 1
 (start_point test49 158 hit49_158)
 (start_point test49 159 hit49_159))))))
#print axioms batch49_4
end SparsePowers.Certificate.Sieve
