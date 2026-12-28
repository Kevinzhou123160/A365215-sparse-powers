import Book56

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit56_128 : test56 128 = true := by decide +kernel
private theorem hit56_129 : test56 129 = true := by decide +kernel
private theorem hit56_130 : test56 130 = true := by decide +kernel
private theorem hit56_131 : test56 131 = true := by decide +kernel
private theorem hit56_132 : test56 132 = true := by decide +kernel
private theorem hit56_133 : test56 133 = true := by decide +kernel
private theorem hit56_134 : test56 134 = true := by decide +kernel
private theorem hit56_135 : test56 135 = true := by decide +kernel
private theorem hit56_136 : test56 136 = true := by decide +kernel
private theorem hit56_137 : test56 137 = true := by decide +kernel
private theorem hit56_138 : test56 138 = true := by decide +kernel
private theorem hit56_139 : test56 139 = true := by decide +kernel
private theorem hit56_140 : test56 140 = true := by decide +kernel
private theorem hit56_141 : test56 141 = true := by decide +kernel
private theorem hit56_142 : test56 142 = true := by decide +kernel
private theorem hit56_143 : test56 143 = true := by decide +kernel
private theorem hit56_144 : test56 144 = true := by decide +kernel
private theorem hit56_145 : test56 145 = true := by decide +kernel
private theorem hit56_146 : test56 146 = true := by decide +kernel
private theorem hit56_147 : test56 147 = true := by decide +kernel
private theorem hit56_148 : test56 148 = true := by decide +kernel
private theorem hit56_149 : test56 149 = true := by decide +kernel
private theorem hit56_150 : test56 150 = true := by decide +kernel
private theorem hit56_151 : test56 151 = true := by decide +kernel
private theorem hit56_152 : test56 152 = true := by decide +kernel
private theorem hit56_153 : test56 153 = true := by decide +kernel
private theorem hit56_154 : test56 154 = true := by decide +kernel
private theorem hit56_155 : test56 155 = true := by decide +kernel
private theorem hit56_156 : test56 156 = true := by decide +kernel
private theorem hit56_157 : test56 157 = true := by decide +kernel
private theorem hit56_158 : test56 158 = true := by decide +kernel
private theorem hit56_159 : test56 159 = true := by decide +kernel
theorem batch56_4 : span test56 128 32 :=
  (add_spans test56 128 16 16
 (add_spans test56 128 8 8
 (add_spans test56 128 4 4
 (add_spans test56 128 2 2
 (add_spans test56 128 1 1
 (start_point test56 128 hit56_128)
 (start_point test56 129 hit56_129))
 (add_spans test56 130 1 1
 (start_point test56 130 hit56_130)
 (start_point test56 131 hit56_131)))
 (add_spans test56 132 2 2
 (add_spans test56 132 1 1
 (start_point test56 132 hit56_132)
 (start_point test56 133 hit56_133))
 (add_spans test56 134 1 1
 (start_point test56 134 hit56_134)
 (start_point test56 135 hit56_135))))
 (add_spans test56 136 4 4
 (add_spans test56 136 2 2
 (add_spans test56 136 1 1
 (start_point test56 136 hit56_136)
 (start_point test56 137 hit56_137))
 (add_spans test56 138 1 1
 (start_point test56 138 hit56_138)
 (start_point test56 139 hit56_139)))
 (add_spans test56 140 2 2
 (add_spans test56 140 1 1
 (start_point test56 140 hit56_140)
 (start_point test56 141 hit56_141))
 (add_spans test56 142 1 1
 (start_point test56 142 hit56_142)
 (start_point test56 143 hit56_143)))))
 (add_spans test56 144 8 8
 (add_spans test56 144 4 4
 (add_spans test56 144 2 2
 (add_spans test56 144 1 1
 (start_point test56 144 hit56_144)
 (start_point test56 145 hit56_145))
 (add_spans test56 146 1 1
 (start_point test56 146 hit56_146)
 (start_point test56 147 hit56_147)))
 (add_spans test56 148 2 2
 (add_spans test56 148 1 1
 (start_point test56 148 hit56_148)
 (start_point test56 149 hit56_149))
 (add_spans test56 150 1 1
 (start_point test56 150 hit56_150)
 (start_point test56 151 hit56_151))))
 (add_spans test56 152 4 4
 (add_spans test56 152 2 2
 (add_spans test56 152 1 1
 (start_point test56 152 hit56_152)
 (start_point test56 153 hit56_153))
 (add_spans test56 154 1 1
 (start_point test56 154 hit56_154)
 (start_point test56 155 hit56_155)))
 (add_spans test56 156 2 2
 (add_spans test56 156 1 1
 (start_point test56 156 hit56_156)
 (start_point test56 157 hit56_157))
 (add_spans test56 158 1 1
 (start_point test56 158 hit56_158)
 (start_point test56 159 hit56_159))))))
#print axioms batch56_4
end SparsePowers.Certificate.Sieve
