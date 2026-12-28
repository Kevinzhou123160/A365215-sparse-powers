import Case55P0
import Case55P1
import Case55P2
import Case55P3
import Case55P4
import Case55P5
import Case55P6
import Case55P7
import Case55P8

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem all55 : span test55 0 288 :=
  (add_spans test55 0 128 160
 (add_spans test55 0 64 64
 (add_spans test55 0 32 32
 (batch55_0)
 (batch55_1))
 (add_spans test55 64 32 32
 (batch55_2)
 (batch55_3)))
 (add_spans test55 128 64 96
 (add_spans test55 128 32 32
 (batch55_4)
 (batch55_5))
 (add_spans test55 192 32 64
 (batch55_6)
 (add_spans test55 224 32 32
 (batch55_7)
 (batch55_8)))))
#print axioms all55
end SparsePowers.Certificate.Sieve
