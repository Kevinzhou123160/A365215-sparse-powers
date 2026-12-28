import TriLink

namespace SparsePowers.FrontJoin.Triangle.Direct
open Certificate.Sieve Certificate.Orbit
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

lemma index_grid {m b a s g n t : ℕ} {P : ℕ → ℕ → Bool}
    (hm : 0 < m) (hg : g = binaryPow 3 b m) (ht : t < n*57)
    (h : grid m g n 57 (binaryPow 3 (a+b*s) m) (fun k => P (s+k)) = true) :
    P (s+t) (3^(a+b*(s+t))%m) = true := by
  have hx : binaryPow 3 (a+b*s) m < m := by rw [binaryPow_eq]; exact Nat.mod_lt _ hm
  have hh := grid_spec hx (by decide : 0 < 57) h t ht
  change P (s+t) (binaryPow 3 (a+b*s) m * g^t%m) = true at hh
  rw [hg,binaryPow_eq,binaryPow_eq,Nat.mod_mul_mod,← Nat.mul_mod_mod _ (_^t) _,
    ← Nat.pow_mod, Nat.mul_mod_mod, ← pow_mul, ← pow_add, add_assoc, ← mul_add] at hh
  exact hh

def trial (j v t : ℕ) : Bool :=
  test (3^j) v (multiplier (parts j v).1 (spare j v (parts j v).2))
    (R j v) (spare j v (parts j v).2) t (3^(j+p₂*v+(p₂*32)*t)%modBoth)

lemma from_sweep {i j v off n t : ℕ} (h : Joined i j v) (hu : useTriangle j v)
    (ht : t < n*57) (hp : sweep j v n off = true) :
    trial j v (off*(n*57)+t) = true := by
  have hh := pair_budget h (parts_spec h hu.1).1
  have hz : wt (parts j v).2 ≤ 51 := by omega
  have hw : wt (low j v) ≤ 51 := by omega
  have he : 50 - (wt (low j v) + wt (parts j v).2) = spare j v (parts j v).2 := by
    unfold spare
    omega
  simp only [sweep,count_eq hz,count_eq hw,he,Bool.or_eq_true,decide_eq_true_eq] at hp
  have hf := hp.resolve_left (fun hr => hr.elim (Nat.not_le_of_lt (positive_diff h))
    (fun hr' => hr'.elim (Nat.not_lt_of_le hh) (Nat.not_le_of_lt hu.2)))
  unfold trial
  exact index_grid (m := modBoth) (b := p₂*32) (a := j+p₂*v) (s := off*(n*57))
    (P := test (3^j) v (multiplier (parts j v).1 (spare j v (parts j v).2))
      (R j v) (spare j v (parts j v).2))
    numeric.2.2.2.2.2.1 (g := jump) rfl ht hf

lemma cover_spec {i j v t : ℕ} (h : Joined i j v) (hu : useTriangle j v)
    (ht : t < 969) (hp : Cover j v) : trial j v t = true := by
  rcases hp with h1|h2
  · have hs := from_sweep h hu (show t < 17*57 by omega) (h1 0 (by decide))
    simpa only [zero_add,zero_mul] using hs
  · have hs := from_sweep h hu (show t%57 < 1*57 by omega) (h2 (t/57) (by omega))
    rwa [zero_add,one_mul,Nat.div_add_mod'] at hs

theorem all_triangle (hc : ∀ j ∈ shortJ, AllKeys j) : TriangleCheck := by
  intro i j v hi _ hu hd
  have h := joined_iff.mpr hi
  obtain ⟨t,ht,he,hn⟩ := location h hu.1 hd
  have hs := cover_spec h hu ht (hc j (mem_shortJ h hu.1).2 v v.isLt)
  unfold trial at hs
  rw [← he] at hs
  exact test_pass h hu.1 hn hs

#print axioms index_grid
#print axioms all_triangle
end SparsePowers.FrontJoin.Triangle.Direct
