import Cover66P0
import Cover66P1
import Cover66P2
import Cover66P3
import Cover66P4
import Cover66P5
import Cover66P6
import Cover66P7

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem reached66 : span (coverageAt index66 508899597135232825646849 4278255361 2011702930 66 8 32) 0 264 :=
  (add_spans (coverageAt index66 508899597135232825646849 4278255361 2011702930 66 8 32) 0 132 132
 (add_spans (coverageAt index66 508899597135232825646849 4278255361 2011702930 66 8 32) 0 66 66
 (add_spans (coverageAt index66 508899597135232825646849 4278255361 2011702930 66 8 32) 0 33 33
 (seen66_0)
 (seen66_1))
 (add_spans (coverageAt index66 508899597135232825646849 4278255361 2011702930 66 8 32) 66 33 33
 (seen66_2)
 (seen66_3)))
 (add_spans (coverageAt index66 508899597135232825646849 4278255361 2011702930 66 8 32) 132 66 66
 (add_spans (coverageAt index66 508899597135232825646849 4278255361 2011702930 66 8 32) 132 33 33
 (seen66_4)
 (seen66_5))
 (add_spans (coverageAt index66 508899597135232825646849 4278255361 2011702930 66 8 32) 198 33 33
 (seen66_6)
 (seen66_7))))
#print axioms reached66
end SparsePowers.Certificate.Sieve
