import TriData
import Segment

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve Certificate.Orbit

def sweep (j v n off : ℕ) : Bool :=
  let s := off*(n*57)
  let A := 3^j
  let a := (parts j v).1
  let z := (parts j v).2
  let b := count 51 (low j v) + count 51 z
  let c := 50-b
  let r := 2^c*z
  decide (A ≤ low j v ∨ 50 < b ∨ 2000*tri ≤ r*r) ||
    grid modBoth jump n 57 (binaryPow 3 (j+p₂*v+(p₂*32)*s) modBoth)
      (fun t => test A v (multiplier a c) r c (s+t))

def Cover (j v : ℕ) : Prop :=
  span (sweep j v 17) 0 1 ∨ span (sweep j v 1) 0 17

def AllKeys (j : ℕ) : Prop := ∀ v, v < 32 → Cover j v

lemma single {j v : ℕ} (h : sweep j v 17 0 = true) : Cover j v :=
  Or.inl (start_point _ _ h)

#print axioms single
end SparsePowers.FrontJoin.Triangle.Direct
