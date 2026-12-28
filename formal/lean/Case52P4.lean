import Book52

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
private theorem hit52_128 : test52 128 = true := by decide +kernel
private theorem hit52_129 : test52 129 = true := by decide +kernel
private theorem hit52_130 : test52 130 = true := by decide +kernel
private theorem hit52_131 : test52 131 = true := by decide +kernel
private theorem hit52_132 : test52 132 = true := by decide +kernel
private theorem hit52_133 : test52 133 = true := by decide +kernel
private theorem hit52_134 : test52 134 = true := by decide +kernel
private theorem hit52_135 : test52 135 = true := by decide +kernel
private theorem hit52_136 : test52 136 = true := by decide +kernel
private theorem hit52_137 : test52 137 = true := by decide +kernel
private theorem hit52_138 : test52 138 = true := by decide +kernel
private theorem hit52_139 : test52 139 = true := by decide +kernel
private theorem hit52_140 : test52 140 = true := by decide +kernel
private theorem hit52_141 : test52 141 = true := by decide +kernel
private theorem hit52_142 : test52 142 = true := by decide +kernel
private theorem hit52_143 : test52 143 = true := by decide +kernel
private theorem hit52_144 : test52 144 = true := by decide +kernel
private theorem hit52_145 : test52 145 = true := by decide +kernel
private theorem hit52_146 : test52 146 = true := by decide +kernel
private theorem hit52_147 : test52 147 = true := by decide +kernel
private theorem hit52_148 : test52 148 = true := by decide +kernel
private theorem hit52_149 : test52 149 = true := by decide +kernel
private theorem hit52_150 : test52 150 = true := by decide +kernel
private theorem hit52_151 : test52 151 = true := by decide +kernel
private theorem hit52_152 : test52 152 = true := by decide +kernel
private theorem hit52_153 : test52 153 = true := by decide +kernel
private theorem hit52_154 : test52 154 = true := by decide +kernel
private theorem hit52_155 : test52 155 = true := by decide +kernel
private theorem hit52_156 : test52 156 = true := by decide +kernel
private theorem hit52_157 : test52 157 = true := by decide +kernel
private theorem hit52_158 : test52 158 = true := by decide +kernel
private theorem hit52_159 : test52 159 = true := by decide +kernel
theorem batch52_4 : span test52 128 32 :=
  (add_spans test52 128 16 16
 (add_spans test52 128 8 8
 (add_spans test52 128 4 4
 (add_spans test52 128 2 2
 (add_spans test52 128 1 1
 (start_point test52 128 hit52_128)
 (start_point test52 129 hit52_129))
 (add_spans test52 130 1 1
 (start_point test52 130 hit52_130)
 (start_point test52 131 hit52_131)))
 (add_spans test52 132 2 2
 (add_spans test52 132 1 1
 (start_point test52 132 hit52_132)
 (start_point test52 133 hit52_133))
 (add_spans test52 134 1 1
 (start_point test52 134 hit52_134)
 (start_point test52 135 hit52_135))))
 (add_spans test52 136 4 4
 (add_spans test52 136 2 2
 (add_spans test52 136 1 1
 (start_point test52 136 hit52_136)
 (start_point test52 137 hit52_137))
 (add_spans test52 138 1 1
 (start_point test52 138 hit52_138)
 (start_point test52 139 hit52_139)))
 (add_spans test52 140 2 2
 (add_spans test52 140 1 1
 (start_point test52 140 hit52_140)
 (start_point test52 141 hit52_141))
 (add_spans test52 142 1 1
 (start_point test52 142 hit52_142)
 (start_point test52 143 hit52_143)))))
 (add_spans test52 144 8 8
 (add_spans test52 144 4 4
 (add_spans test52 144 2 2
 (add_spans test52 144 1 1
 (start_point test52 144 hit52_144)
 (start_point test52 145 hit52_145))
 (add_spans test52 146 1 1
 (start_point test52 146 hit52_146)
 (start_point test52 147 hit52_147)))
 (add_spans test52 148 2 2
 (add_spans test52 148 1 1
 (start_point test52 148 hit52_148)
 (start_point test52 149 hit52_149))
 (add_spans test52 150 1 1
 (start_point test52 150 hit52_150)
 (start_point test52 151 hit52_151))))
 (add_spans test52 152 4 4
 (add_spans test52 152 2 2
 (add_spans test52 152 1 1
 (start_point test52 152 hit52_152)
 (start_point test52 153 hit52_153))
 (add_spans test52 154 1 1
 (start_point test52 154 hit52_154)
 (start_point test52 155 hit52_155)))
 (add_spans test52 156 2 2
 (add_spans test52 156 1 1
 (start_point test52 156 hit52_156)
 (start_point test52 157 hit52_157))
 (add_spans test52 158 1 1
 (start_point test52 158 hit52_158)
 (start_point test52 159 hit52_159))))))
#print axioms batch52_4
end SparsePowers.Certificate.Sieve
