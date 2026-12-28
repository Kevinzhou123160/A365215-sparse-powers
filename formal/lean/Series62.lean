import Case62P0
import Case62P1
import Case62P2
import Case62P3
import Case62P4
import Case62P5
import Case62P6
import Case62P7
import Case62P8

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem all62 : span test62 0 288 :=
  (add_spans test62 0 128 160
 (add_spans test62 0 64 64
 (add_spans test62 0 32 32
 (batch62_0)
 (batch62_1))
 (add_spans test62 64 32 32
 (batch62_2)
 (batch62_3)))
 (add_spans test62 128 64 96
 (add_spans test62 128 32 32
 (batch62_4)
 (batch62_5))
 (add_spans test62 192 32 64
 (batch62_6)
 (add_spans test62 224 32 32
 (batch62_7)
 (batch62_8)))))
#print axioms all62
end SparsePowers.Certificate.Sieve
