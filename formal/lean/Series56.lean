import Case56P0
import Case56P1
import Case56P2
import Case56P3
import Case56P4
import Case56P5
import Case56P6
import Case56P7
import Case56P8

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem all56 : span test56 0 288 :=
  (add_spans test56 0 128 160
 (add_spans test56 0 64 64
 (add_spans test56 0 32 32
 (batch56_0)
 (batch56_1))
 (add_spans test56 64 32 32
 (batch56_2)
 (batch56_3)))
 (add_spans test56 128 64 96
 (add_spans test56 128 32 32
 (batch56_4)
 (batch56_5))
 (add_spans test56 192 32 64
 (batch56_6)
 (add_spans test56 224 32 32
 (batch56_7)
 (batch56_8)))))
#print axioms all56
end SparsePowers.Certificate.Sieve
