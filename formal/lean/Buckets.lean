import Orbit

/-! Small, checked lookup tables for the second doubling.  The trees and
numerical masks are untrusted input. Every entry needed by the proof is
covered by the second orbit. Extraneous entries merely add work. -/
namespace SparsePowers.Certificate.Sieve
open OMA.S_oeis_a365215 Orbit
set_option maxRecDepth 4096

inductive Book where
  | leaf : ℕ → Book
  | fork : Book → Book → Book

def lookup : Book → ℕ → ℕ
  | .leaf x, _ => x
  | .fork x y, b => if b%2 = 0 then lookup x (b/2) else lookup y (b/2)

structure MapData where
  tree : Book
  S : ℕ
  B : ℕ
  cap : ℕ
  mul : ℕ
  sep : ℕ

def bag (p : MapData) (i : ℕ) : ℕ :=
  (lookup p.tree (i/p.mul)) >>> ((i%p.mul)*p.sep)

def erase (x : ℕ) : ℕ := x &&& (x-1)

def clear : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => clear n (erase x)

def reject (R c z : ℕ) : Bool :=
  decide (R < z) || decide (z = 0) || decide (clear c (R ^^^ z ^^^ (R-z)) ≠ 0)

def member (B t : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, a => (a%B == t+1) || (!(a%B == 0) && member B t n (a/B))

def scanBag (B R c q A shift : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, a =>
    let t := a%B
    t == 0 || ((decide (t ≤ shift) || reject R c (A + q*(t-1-shift))) &&
      scanBag B R c q A shift n (a/B))

def stage (p : MapData) (q u inv R c A : ℕ) : Bool :=
  decide (R < A) ||
    let y := A*inv%u
    scanBag p.B R c q A (y%p.S) p.cap (bag p (y/p.S))

def visit (p : MapData) (u H x : ℕ) : Bool :=
  let b := (x-H)/p.S
  (List.range (x/p.S + 1 - b)).all fun j =>
    let i := b + j
    decide (u ≤ i*p.S) || member p.B (x-i*p.S) p.cap (bag p i)

def cover (p : MapData) (u e inv H g y : ℕ) : Bool :=
  walk u g 1 (fun _ t =>
    let x := diff u y t * inv % u
    visit p u H x && visit p u H (x+u)) e 0 y

def run (p : MapData) (q u inv R c g x start m n : ℕ) : Bool :=
  grid q g m n (x * binaryPow g start q % q)
    (fun _ s => stage p q u inv R c (diff q x s))

def row := steps[1]'(by decide)
def limit (i : ℕ) := 50 - table.getD i 0
def check (p : MapData) (q u inv i start rows cols : ℕ) :=
  run p q u inv (mass row.b i) (limit i) (binaryPow 3 row.p q)
    (factor (3^i) row.b (limit i) q) start rows cols
def checkCover (p : MapData) (q u inv e i : ℕ) :=
  cover p u e inv (mass row.b i/q) (binaryPow 3 row.p u)
    (factor (3^i) row.b (limit i) u)

end SparsePowers.Certificate.Sieve
