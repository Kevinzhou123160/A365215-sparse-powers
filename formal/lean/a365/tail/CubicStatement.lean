import Mathlib.Data.Nat.ModEq

namespace SparsePowers.Certificate

/-- The degree-three case uses a sharper bound than the uniform
cyclotomic estimate. The residue L need not be large. -/
def cubic_statement : Prop :=
  ∀ (q L R : ℕ), 1 < q → Nat.gcd (L-1) q = 1 → 0 < L →
    (L*L+L+1)%q = 0 → R^2 < q →
    ∀ x y : ℕ, x+y ≤ R → x*L+y*L^2 ≡ x+y [MOD q] → x=0 ∧ y=0

end SparsePowers.Certificate

