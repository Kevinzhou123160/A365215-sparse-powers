import Case57P0
import Case57P1
import Case57P2
import Case57P3
import Case57P4
import Case57P5
import Case57P6
import Case57P7
import Case57P8

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem all57 : span test57 0 288 :=
  (add_spans test57 0 128 160
 (add_spans test57 0 64 64
 (add_spans test57 0 32 32
 (batch57_0)
 (batch57_1))
 (add_spans test57 64 32 32
 (batch57_2)
 (batch57_3)))
 (add_spans test57 128 64 96
 (add_spans test57 128 32 32
 (batch57_4)
 (batch57_5))
 (add_spans test57 192 32 64
 (batch57_6)
 (add_spans test57 224 32 32
 (batch57_7)
 (batch57_8)))))
#print axioms all57
end SparsePowers.Certificate.Sieve
