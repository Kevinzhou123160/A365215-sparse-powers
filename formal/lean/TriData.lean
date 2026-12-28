import a365.prefix.Triangle
import CarryBits

namespace SparsePowers.FrontJoin.Triangle.Direct

open Certificate.Sieve Certificate.Orbit

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def D : ℕ := 2372683314380194819914
def C : ℕ := 1013783594712760070689
def J : ℕ := 1071643962883161107173
def modBoth : ℕ := n₁ * tri
def jump : ℕ := binaryPow 3 (p₂*32) modBoth

def count : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => if x = 0 then 0 else 1 + count n (erase x)

def heavy (r c x y : ℕ) : Bool :=
  let s := x+y
  decide (clear c ((r ^^^ s ^^^ (r-s)) + 2^180 * (s ^^^ x ^^^ y)) ≠ 0)

def cells (r c h : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | m+1, y =>
    decide (h < C*y ∨ D*r < h+(D-C)*y) ||
      (heavy r c ((h-C*y)/D) y && cells r c h m (y+D))

def rows (r c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | m+1, h =>
    decide (D*r < h) ||
      (cells r c h (r/D+1) (h*J%D) && rows r c m (h+tri))

def multiplier (a c : ℕ) := (2^c * (2^(540-a) * invB) * D)%tri

def test (A v p r c t X : ℕ) : Bool :=
  let h := ((X%tri+tri-A)*p)%tri
  decide (v = 0 ∧ t = 0) || decide (D*r < h) ||
    (decide (tri ≤ D*r) && decide (clear 50 (X%n₁) ≠ 0)) ||
    rows r c (D*r/tri+1) h

def runKey (j v : ℕ) : Bool :=
  let A := 3^j
  let a := (parts j v).1
  let z := (parts j v).2
  let b := count 51 (low j v) + count 51 z
  let c := 50-b
  let r := 2^c*z
  decide (A ≤ low j v ∨ 50 < b ∨ 2000*tri ≤ r*r) ||
    grid modBoth jump 17 57 (binaryPow 3 (j+p₂*v) modBoth)
      (test A v (multiplier a c) r c)

theorem numeric :
    0 < D ∧ C ≤ D ∧ C*J ≡ 1 [MOD D] ∧
    D*(B+1) ≡ C [MOD tri] ∧ 0 < tri ∧ 0 < modBoth ∧
    startPeriod = p₂*(32*969) ∧ 0 < p₂ := by decide +kernel

#print axioms numeric
end SparsePowers.FrontJoin.Triangle.Direct
