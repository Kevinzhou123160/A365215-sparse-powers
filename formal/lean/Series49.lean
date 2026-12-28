import Case49P0
import Case49P1
import Case49P2
import Case49P3
import Case49P4
import Case49P5
import Case49P6
import Case49P7
import Case49P8

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem all49 : span test49 0 288 :=
  (add_spans test49 0 128 160
 (add_spans test49 0 64 64
 (add_spans test49 0 32 32
 (batch49_0)
 (batch49_1))
 (add_spans test49 64 32 32
 (batch49_2)
 (batch49_3)))
 (add_spans test49 128 64 96
 (add_spans test49 128 32 32
 (batch49_4)
 (batch49_5))
 (add_spans test49 192 32 64
 (batch49_6)
 (add_spans test49 224 32 32
 (batch49_7)
 (batch49_8)))))
#print axioms all49
end SparsePowers.Certificate.Sieve
