import Case67P0
import Case67P1
import Case67P2
import Case67P3
import Case67P4
import Case67P5
import Case67P6
import Case67P7
import Case67P8
import Case67P9
import Case67P10
import Case67P11
import Case67P12
import Case67P13
import Case67P14
import Case67P15
import Case67P16
import Case67P17
import Case67P18
import Case67P19
import Case67P20
import Case67P21
import Case67P22
import Case67P23
import Case67P24
import Case67P25
import Case67P26
import Case67P27
import Case67P28
import Case67P29
import Case67P30
import Case67P31
import Case67P32
import Case67P33
import Case67P34
import Case67P35
import Case67P36
import Case67P37
import Case67P38
import Case67P39
import Case67P40
import Case67P41
import Case67P42

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem all67 : span test67 0 2064 :=
  (add_spans test67 0 1008 1056
 (add_spans test67 0 480 528
 (add_spans test67 0 240 240
 (add_spans test67 0 96 144
 (add_spans test67 0 48 48
 (batch67_0)
 (batch67_1))
 (add_spans test67 96 48 96
 (batch67_2)
 (add_spans test67 144 48 48
 (batch67_3)
 (batch67_4))))
 (add_spans test67 240 96 144
 (add_spans test67 240 48 48
 (batch67_5)
 (batch67_6))
 (add_spans test67 336 48 96
 (batch67_7)
 (add_spans test67 384 48 48
 (batch67_8)
 (batch67_9)))))
 (add_spans test67 480 240 288
 (add_spans test67 480 96 144
 (add_spans test67 480 48 48
 (batch67_10)
 (batch67_11))
 (add_spans test67 576 48 96
 (batch67_12)
 (add_spans test67 624 48 48
 (batch67_13)
 (batch67_14))))
 (add_spans test67 720 144 144
 (add_spans test67 720 48 96
 (batch67_15)
 (add_spans test67 768 48 48
 (batch67_16)
 (batch67_17)))
 (add_spans test67 864 48 96
 (batch67_18)
 (add_spans test67 912 48 48
 (batch67_19)
 (batch67_20))))))
 (add_spans test67 1008 528 528
 (add_spans test67 1008 240 288
 (add_spans test67 1008 96 144
 (add_spans test67 1008 48 48
 (batch67_21)
 (batch67_22))
 (add_spans test67 1104 48 96
 (batch67_23)
 (add_spans test67 1152 48 48
 (batch67_24)
 (batch67_25))))
 (add_spans test67 1248 144 144
 (add_spans test67 1248 48 96
 (batch67_26)
 (add_spans test67 1296 48 48
 (batch67_27)
 (batch67_28)))
 (add_spans test67 1392 48 96
 (batch67_29)
 (add_spans test67 1440 48 48
 (batch67_30)
 (batch67_31)))))
 (add_spans test67 1536 240 288
 (add_spans test67 1536 96 144
 (add_spans test67 1536 48 48
 (batch67_32)
 (batch67_33))
 (add_spans test67 1632 48 96
 (batch67_34)
 (add_spans test67 1680 48 48
 (batch67_35)
 (batch67_36))))
 (add_spans test67 1776 144 144
 (add_spans test67 1776 48 96
 (batch67_37)
 (add_spans test67 1824 48 48
 (batch67_38)
 (batch67_39)))
 (add_spans test67 1920 48 96
 (batch67_40)
 (add_spans test67 1968 48 48
 (batch67_41)
 (batch67_42)))))))
#print axioms all67
end SparsePowers.Certificate.Sieve
