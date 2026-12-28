import Buckets
namespace SparsePowers.Certificate.Sieve

def span (F : ℕ → Bool) (off n : ℕ) : Prop := ∀ j, j < n → F (off+j) = true

theorem start_point (F : ℕ → Bool) (off : ℕ) (h : F off = true) : span F off 1 := by
  intro j hj
  rw [show j=0 by omega, add_zero]
  exact h

theorem add_spans (F : ℕ → Bool) (off m n : ℕ) (a : span F off m)
    (b : span F (off+m) n) : span F off (m+n) := by
  intro j hj
  by_cases h : j < m
  · exact a j h
  · rw [show off+j = off+m+(j-m) by omega]
    exact b (j-m) (by omega)

def sectionOK (p : MapData) (q u inv i rows cols j : ℕ) : Bool :=
  check p q u inv i (j*(rows*cols)) rows cols

#print axioms add_spans
end SparsePowers.Certificate.Sieve
