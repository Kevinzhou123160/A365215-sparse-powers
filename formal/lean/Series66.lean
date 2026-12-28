import Case66P0
import Case66P1
import Case66P2
import Case66P3
import Case66P4
import Case66P5
import Case66P6
import Case66P7
import Case66P8
import Case66P9
import Case66P10
import Case66P11
import Case66P12
import Case66P13
import Case66P14
import Case66P15
import Case66P16
import Case66P17
import Case66P18
import Case66P19
import Case66P20
import Case66P21
import Case66P22
import Case66P23
import Case66P24
import Case66P25
import Case66P26
import Case66P27
import Case66P28
import Case66P29
import Case66P30
import Case66P31
import Case66P32
import Case66P33
import Case66P34
import Case66P35
import Case66P36
import Case66P37
import Case66P38
import Case66P39
import Case66P40
import Case66P41
import Case66P42

namespace SparsePowers.Certificate.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
theorem all66 : span test66 0 2064 :=
  (add_spans test66 0 1008 1056
 (add_spans test66 0 480 528
 (add_spans test66 0 240 240
 (add_spans test66 0 96 144
 (add_spans test66 0 48 48
 (batch66_0)
 (batch66_1))
 (add_spans test66 96 48 96
 (batch66_2)
 (add_spans test66 144 48 48
 (batch66_3)
 (batch66_4))))
 (add_spans test66 240 96 144
 (add_spans test66 240 48 48
 (batch66_5)
 (batch66_6))
 (add_spans test66 336 48 96
 (batch66_7)
 (add_spans test66 384 48 48
 (batch66_8)
 (batch66_9)))))
 (add_spans test66 480 240 288
 (add_spans test66 480 96 144
 (add_spans test66 480 48 48
 (batch66_10)
 (batch66_11))
 (add_spans test66 576 48 96
 (batch66_12)
 (add_spans test66 624 48 48
 (batch66_13)
 (batch66_14))))
 (add_spans test66 720 144 144
 (add_spans test66 720 48 96
 (batch66_15)
 (add_spans test66 768 48 48
 (batch66_16)
 (batch66_17)))
 (add_spans test66 864 48 96
 (batch66_18)
 (add_spans test66 912 48 48
 (batch66_19)
 (batch66_20))))))
 (add_spans test66 1008 528 528
 (add_spans test66 1008 240 288
 (add_spans test66 1008 96 144
 (add_spans test66 1008 48 48
 (batch66_21)
 (batch66_22))
 (add_spans test66 1104 48 96
 (batch66_23)
 (add_spans test66 1152 48 48
 (batch66_24)
 (batch66_25))))
 (add_spans test66 1248 144 144
 (add_spans test66 1248 48 96
 (batch66_26)
 (add_spans test66 1296 48 48
 (batch66_27)
 (batch66_28)))
 (add_spans test66 1392 48 96
 (batch66_29)
 (add_spans test66 1440 48 48
 (batch66_30)
 (batch66_31)))))
 (add_spans test66 1536 240 288
 (add_spans test66 1536 96 144
 (add_spans test66 1536 48 48
 (batch66_32)
 (batch66_33))
 (add_spans test66 1632 48 96
 (batch66_34)
 (add_spans test66 1680 48 48
 (batch66_35)
 (batch66_36))))
 (add_spans test66 1776 144 144
 (add_spans test66 1776 48 96
 (batch66_37)
 (add_spans test66 1824 48 48
 (batch66_38)
 (batch66_39)))
 (add_spans test66 1920 48 96
 (batch66_40)
 (add_spans test66 1968 48 48
 (batch66_41)
 (batch66_42)))))))
#print axioms all66
end SparsePowers.Certificate.Sieve
