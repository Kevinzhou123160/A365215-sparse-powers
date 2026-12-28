import Orbit

/-! Three moduli for the 540 → 1080 lift. The optional bit mask is checked
at every admissible quotient. A false positive costs work but is harmless. -/

namespace SparsePowers.Certificate.Orbit
open OMA.S_oeis_a365215
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def bucket (mask w : ℕ) : Bool :=
  mask == 0 || mask.testBit (w/8192)

def backshift (u inv t k : ℕ) := (t*inv%u + u - k)%u
def offset (u inv a t : ℕ) := (t*inv%u + u - a*inv%u)%u

def gate (u inv e bound y g mask : ℕ) : Bool :=
  (mask == 0) || walk u g 1 (fun _ t =>
    (List.range bound).all fun k =>
      bucket mask (backshift u inv (diff u y t) k)) e 0 y

def triple (p b q m n u e w f inv bound mask i : ℕ) : Bool :=
  if table.getD i 0 > 50 then true else
  let a := 3^i
  let c := 50 - table.getD i 0
  let R := mass b i
  let x := factor a b c q
  let y := factor a b c u
  let z := factor a b c w
  decide (R < bound*q) &&
    gate u inv e bound y (binaryPow 3 p u) mask &&
    grid q (binaryPow 3 p q) m n x fun j s =>
      let A := diff q x s
      decide (R < A) || !(bucket mask (A*inv%u)) ||
        walk u (binaryPow 3 p u) 1 (fun k t =>
          let Z := A + q * offset u inv A (diff u y t)
          decide (R < Z) ||
          walk w (binaryPow 3 p w) 1 (fun l v =>
            decide (Z%w ≠ diff w z v ∨ (Z = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0))) f 0 z) e 0 y

def tripleParams (r : Row) (q m n u e w f inv bound : ℕ) : Bool :=
  decide (r.d = 2 ∧ 540 ≤ r.T ∧ 1 < q ∧ 1 < u ∧ 1 < w ∧ 0 < m ∧ 0 < n ∧
    0 < e ∧ 0 < f ∧ bound ≤ u ∧ q*inv%u = 1 ∧
    r.f = Nat.lcm (m*n) (Nat.lcm e f) ∧
    binaryPow 2 (lastIndex+1) q = 1 ∧ binaryPow 2 (lastIndex+1) u = 1 ∧
    binaryPow 2 (lastIndex+1) w = 1 ∧
    binaryPow 2 r.T q + 1 = q ∧ binaryPow 2 r.T u + 1 = u ∧ binaryPow 2 r.T w + 1 = w ∧
    binaryPow 3 (startPeriod*gain) q = 1 ∧ binaryPow 3 (startPeriod*gain) u = 1 ∧
    binaryPow 3 (startPeriod*gain) w = 1 ∧
    binaryPow 3 (r.p*(m*n)) q = 1 ∧ binaryPow 3 (r.p*e) u = 1 ∧ binaryPow 3 (r.p*f) w = 1)

def firstRow := steps[0]'(by decide)
def qA : ℕ := 23303237424187870863020771201
def qB : ℕ := 33975937
def qC : ℕ := 38737
def inverseA : ℕ := 31370359

theorem first_params : tripleParams firstRow qA 229 257 qB 113 qC 269 inverseA 42 = true := by
  decide +kernel

def first (mask i : ℕ) : Bool :=
  triple firstRow.p firstRow.b qA 229 257 qB 113 qC 269 inverseA 42 mask i

#print axioms first_params
end SparsePowers.Certificate.Orbit
