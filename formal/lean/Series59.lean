import Case59P0
import Case59P1
import Case59P2
import Case59P3
import Case59P4
import Case59P5
import Case59P6
import Case59P7
import Case59P8

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem all59 : span test59 0 288 :=
  (add_spans test59 0 128 160
 (add_spans test59 0 64 64
 (add_spans test59 0 32 32
 (batch59_0)
 (batch59_1))
 (add_spans test59 64 32 32
 (batch59_2)
 (batch59_3)))
 (add_spans test59 128 64 96
 (add_spans test59 128 32 32
 (batch59_4)
 (batch59_5))
 (add_spans test59 192 32 64
 (batch59_6)
 (add_spans test59 224 32 32
 (batch59_7)
 (batch59_8)))))
#print axioms all59
end SparsePowers.Certificate.Sieve
