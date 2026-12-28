import Case52P0
import Case52P1
import Case52P2
import Case52P3
import Case52P4
import Case52P5
import Case52P6
import Case52P7
import Case52P8

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem all52 : span test52 0 288 :=
  (add_spans test52 0 128 160
 (add_spans test52 0 64 64
 (add_spans test52 0 32 32
 (batch52_0)
 (batch52_1))
 (add_spans test52 64 32 32
 (batch52_2)
 (batch52_3)))
 (add_spans test52 128 64 96
 (add_spans test52 128 32 32
 (batch52_4)
 (batch52_5))
 (add_spans test52 192 32 64
 (batch52_6)
 (add_spans test52 224 32 32
 (batch52_7)
 (batch52_8)))))
#print axioms all52
end SparsePowers.Certificate.Sieve
