import Orbit

namespace SparsePowers.Certificate.Orbit
set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

def row3 := steps[2]'(by decide)
def row4 := steps[3]'(by decide)

def q3 : ℕ := 285710154862231281385949615472641
def q4 : ℕ := 1098809871346710719743495649537

theorem checked3 :
    params row3 q3 1 256 1745281 101 = true ∧
    (List.range 68).all (pair row3.p row3.b q3 1 256 1745281 101) = true := by
  decide +kernel

private theorem point0 : pair row4.p row4.b q4 128 256 4855681 281 0 = true := by decide +kernel
private theorem point1 : pair row4.p row4.b q4 128 256 4855681 281 1 = true := by decide +kernel
private theorem point2 : pair row4.p row4.b q4 128 256 4855681 281 2 = true := by decide +kernel
private theorem point3 : pair row4.p row4.b q4 128 256 4855681 281 3 = true := by decide +kernel
private theorem point4 : pair row4.p row4.b q4 128 256 4855681 281 4 = true := by decide +kernel
private theorem point5 : pair row4.p row4.b q4 128 256 4855681 281 5 = true := by decide +kernel
private theorem point6 : pair row4.p row4.b q4 128 256 4855681 281 6 = true := by decide +kernel
private theorem point7 : pair row4.p row4.b q4 128 256 4855681 281 7 = true := by decide +kernel
private theorem point8 : pair row4.p row4.b q4 128 256 4855681 281 8 = true := by decide +kernel
private theorem point9 : pair row4.p row4.b q4 128 256 4855681 281 9 = true := by decide +kernel
private theorem point10 : pair row4.p row4.b q4 128 256 4855681 281 10 = true := by decide +kernel
private theorem point11 : pair row4.p row4.b q4 128 256 4855681 281 11 = true := by decide +kernel
private theorem point12 : pair row4.p row4.b q4 128 256 4855681 281 12 = true := by decide +kernel
private theorem point13 : pair row4.p row4.b q4 128 256 4855681 281 13 = true := by decide +kernel
private theorem point14 : pair row4.p row4.b q4 128 256 4855681 281 14 = true := by decide +kernel
private theorem point15 : pair row4.p row4.b q4 128 256 4855681 281 15 = true := by decide +kernel
private theorem point16 : pair row4.p row4.b q4 128 256 4855681 281 16 = true := by decide +kernel
private theorem point17 : pair row4.p row4.b q4 128 256 4855681 281 17 = true := by decide +kernel
private theorem point18 : pair row4.p row4.b q4 128 256 4855681 281 18 = true := by decide +kernel
private theorem point19 : pair row4.p row4.b q4 128 256 4855681 281 19 = true := by decide +kernel
private theorem point20 : pair row4.p row4.b q4 128 256 4855681 281 20 = true := by decide +kernel
private theorem point21 : pair row4.p row4.b q4 128 256 4855681 281 21 = true := by decide +kernel
private theorem point22 : pair row4.p row4.b q4 128 256 4855681 281 22 = true := by decide +kernel
private theorem point23 : pair row4.p row4.b q4 128 256 4855681 281 23 = true := by decide +kernel
private theorem point24 : pair row4.p row4.b q4 128 256 4855681 281 24 = true := by decide +kernel
private theorem point25 : pair row4.p row4.b q4 128 256 4855681 281 25 = true := by decide +kernel
private theorem point26 : pair row4.p row4.b q4 128 256 4855681 281 26 = true := by decide +kernel
private theorem point27 : pair row4.p row4.b q4 128 256 4855681 281 27 = true := by decide +kernel
private theorem point28 : pair row4.p row4.b q4 128 256 4855681 281 28 = true := by decide +kernel
private theorem point29 : pair row4.p row4.b q4 128 256 4855681 281 29 = true := by decide +kernel
private theorem point30 : pair row4.p row4.b q4 128 256 4855681 281 30 = true := by decide +kernel
private theorem point31 : pair row4.p row4.b q4 128 256 4855681 281 31 = true := by decide +kernel
private theorem point32 : pair row4.p row4.b q4 128 256 4855681 281 32 = true := by decide +kernel
private theorem point33 : pair row4.p row4.b q4 128 256 4855681 281 33 = true := by decide +kernel
private theorem point34 : pair row4.p row4.b q4 128 256 4855681 281 34 = true := by decide +kernel
private theorem point35 : pair row4.p row4.b q4 128 256 4855681 281 35 = true := by decide +kernel
private theorem point36 : pair row4.p row4.b q4 128 256 4855681 281 36 = true := by decide +kernel
private theorem point37 : pair row4.p row4.b q4 128 256 4855681 281 37 = true := by decide +kernel
private theorem point38 : pair row4.p row4.b q4 128 256 4855681 281 38 = true := by decide +kernel
private theorem point39 : pair row4.p row4.b q4 128 256 4855681 281 39 = true := by decide +kernel
private theorem point40 : pair row4.p row4.b q4 128 256 4855681 281 40 = true := by decide +kernel
private theorem point41 : pair row4.p row4.b q4 128 256 4855681 281 41 = true := by decide +kernel
private theorem point42 : pair row4.p row4.b q4 128 256 4855681 281 42 = true := by decide +kernel
private theorem point43 : pair row4.p row4.b q4 128 256 4855681 281 43 = true := by decide +kernel
private theorem point44 : pair row4.p row4.b q4 128 256 4855681 281 44 = true := by decide +kernel
private theorem point45 : pair row4.p row4.b q4 128 256 4855681 281 45 = true := by decide +kernel
private theorem point46 : pair row4.p row4.b q4 128 256 4855681 281 46 = true := by decide +kernel
private theorem point47 : pair row4.p row4.b q4 128 256 4855681 281 47 = true := by decide +kernel
private theorem point48 : pair row4.p row4.b q4 128 256 4855681 281 48 = true := by decide +kernel
private theorem point49 : pair row4.p row4.b q4 128 256 4855681 281 49 = true := by decide +kernel
private theorem point50 : pair row4.p row4.b q4 128 256 4855681 281 50 = true := by decide +kernel
private theorem point51 : pair row4.p row4.b q4 128 256 4855681 281 51 = true := by decide +kernel
private theorem point52 : pair row4.p row4.b q4 128 256 4855681 281 52 = true := by decide +kernel
private theorem point53 : pair row4.p row4.b q4 128 256 4855681 281 53 = true := by decide +kernel
private theorem point54 : pair row4.p row4.b q4 128 256 4855681 281 54 = true := by decide +kernel
private theorem point55 : pair row4.p row4.b q4 128 256 4855681 281 55 = true := by decide +kernel
private theorem point56 : pair row4.p row4.b q4 128 256 4855681 281 56 = true := by decide +kernel
private theorem point57 : pair row4.p row4.b q4 128 256 4855681 281 57 = true := by decide +kernel
private theorem point58 : pair row4.p row4.b q4 128 256 4855681 281 58 = true := by decide +kernel
private theorem point59 : pair row4.p row4.b q4 128 256 4855681 281 59 = true := by decide +kernel
private theorem point60 : pair row4.p row4.b q4 128 256 4855681 281 60 = true := by decide +kernel
private theorem point61 : pair row4.p row4.b q4 128 256 4855681 281 61 = true := by decide +kernel
private theorem point62 : pair row4.p row4.b q4 128 256 4855681 281 62 = true := by decide +kernel
private theorem point63 : pair row4.p row4.b q4 128 256 4855681 281 63 = true := by decide +kernel
private theorem point64 : pair row4.p row4.b q4 128 256 4855681 281 64 = true := by decide +kernel
private theorem point65 : pair row4.p row4.b q4 128 256 4855681 281 65 = true := by decide +kernel
private theorem point66 : pair row4.p row4.b q4 128 256 4855681 281 66 = true := by decide +kernel
private theorem point67 : pair row4.p row4.b q4 128 256 4855681 281 67 = true := by decide +kernel

theorem checked4 :
    params row4 q4 128 256 4855681 281 = true ∧
    (List.range 68).all (pair row4.p row4.b q4 128 256 4855681 281) = true := by
  constructor
  · decide +kernel
  · change [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67].all (pair row4.p row4.b q4 128 256 4855681 281) = true
    simp only [List.all_cons, List.all_nil, point0, point1, point2, point3, point4, point5, point6, point7, point8, point9, point10, point11, point12, point13, point14, point15, point16, point17, point18, point19, point20, point21, point22, point23, point24, point25, point26, point27, point28, point29, point30, point31, point32, point33, point34, point35, point36, point37, point38, point39, point40, point41, point42, point43, point44, point45, point46, point47, point48, point49, point50, point51, point52, point53, point54, point55, point56, point57, point58, point59, point60, point61, point62, point63, point64, point65, point66, point67, Bool.and_true]

#print axioms checked3
#print axioms checked4
end SparsePowers.Certificate.Orbit
