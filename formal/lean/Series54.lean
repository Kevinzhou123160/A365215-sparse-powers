import Case54P0
import Case54P1
import Case54P2
import Case54P3
import Case54P4
import Case54P5
import Case54P6
import Case54P7
import Case54P8

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem all54 : span test54 0 288 :=
  (add_spans test54 0 128 160
 (add_spans test54 0 64 64
 (add_spans test54 0 32 32
 (batch54_0)
 (batch54_1))
 (add_spans test54 64 32 32
 (batch54_2)
 (batch54_3)))
 (add_spans test54 128 64 96
 (add_spans test54 128 32 32
 (batch54_4)
 (batch54_5))
 (add_spans test54 192 32 64
 (batch54_6)
 (add_spans test54 224 32 32
 (batch54_7)
 (batch54_8)))))
#print axioms all54
end SparsePowers.Certificate.Sieve
