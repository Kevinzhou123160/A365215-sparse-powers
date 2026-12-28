import Case58P0
import Case58P1
import Case58P2
import Case58P3
import Case58P4
import Case58P5
import Case58P6
import Case58P7
import Case58P8

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem all58 : span test58 0 288 :=
  (add_spans test58 0 128 160
 (add_spans test58 0 64 64
 (add_spans test58 0 32 32
 (batch58_0)
 (batch58_1))
 (add_spans test58 64 32 32
 (batch58_2)
 (batch58_3)))
 (add_spans test58 128 64 96
 (add_spans test58 128 32 32
 (batch58_4)
 (batch58_5))
 (add_spans test58 192 32 64
 (batch58_6)
 (add_spans test58 224 32 32
 (batch58_7)
 (batch58_8)))))
#print axioms all58
end SparsePowers.Certificate.Sieve
