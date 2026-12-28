import Cover67P0
import Cover67P1
import Cover67P2
import Cover67P3
import Cover67P4
import Cover67P5
import Cover67P6
import Cover67P7

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem reached67 : span (coverageAt index67 508899597135232825646849 4278255361 2011702930 67 8 32) 0 264 :=
  (add_spans (coverageAt index67 508899597135232825646849 4278255361 2011702930 67 8 32) 0 132 132
 (add_spans (coverageAt index67 508899597135232825646849 4278255361 2011702930 67 8 32) 0 66 66
 (add_spans (coverageAt index67 508899597135232825646849 4278255361 2011702930 67 8 32) 0 33 33
 (seen67_0)
 (seen67_1))
 (add_spans (coverageAt index67 508899597135232825646849 4278255361 2011702930 67 8 32) 66 33 33
 (seen67_2)
 (seen67_3)))
 (add_spans (coverageAt index67 508899597135232825646849 4278255361 2011702930 67 8 32) 132 66 66
 (add_spans (coverageAt index67 508899597135232825646849 4278255361 2011702930 67 8 32) 132 33 33
 (seen67_4)
 (seen67_5))
 (add_spans (coverageAt index67 508899597135232825646849 4278255361 2011702930 67 8 32) 198 33 33
 (seen67_6)
 (seen67_7))))
#print axioms reached67
end SparsePowers.Certificate.Sieve
