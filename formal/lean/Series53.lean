import Case53P0
import Case53P1
import Case53P2
import Case53P3
import Case53P4
import Case53P5
import Case53P6
import Case53P7
import Case53P8

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem all53 : span test53 0 288 :=
  (add_spans test53 0 128 160
 (add_spans test53 0 64 64
 (add_spans test53 0 32 32
 (batch53_0)
 (batch53_1))
 (add_spans test53 64 32 32
 (batch53_2)
 (batch53_3)))
 (add_spans test53 128 64 96
 (add_spans test53 128 32 32
 (batch53_4)
 (batch53_5))
 (add_spans test53 192 32 64
 (batch53_6)
 (add_spans test53 224 32 32
 (batch53_7)
 (batch53_8)))))
#print axioms all53
end SparsePowers.Certificate.Sieve
