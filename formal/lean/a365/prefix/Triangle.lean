import a365.prefix.FrontJoin

/-!
Section 5.1 of the A365215 proof. The triangle congruence, the integer
lattice parametrization and the loop bounds are verified here. The
per-pair enumeration itself is a separate finite computation.
-/

namespace SparsePowers.FrontJoin.Triangle

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1200

def B : ℕ := 2^180
def invB : ℕ := 2057482803133876849599999494021807720935947
def ex : ℤ := -1358899719667434749225
def ey : ℤ := -1013783594712760070689
def f : ℤ := 1013783594712760070689
def g : ℤ := -2372683314380194819914
def eMult : ℤ := -365385782735519811607887776699518
def fMult : ℤ := -855157604176806908932311001237259

theorem constants :
    invB * (B-1) ≡ 1 [MOD tri] ∧
    ex + ((B:ℤ)+1)*ey = tri * eMult ∧
    f + ((B:ℤ)+1)*g = tri * fMult ∧
    ex*g - ey*f = tri ∧ 0 < f ∧ f < -g := by
  decide +kernel

/-!
A direct inverse to the two columns E,F of the lattice. There is no
need for a general result about indices of integer lattices. -/
namespace Lattice

def X (δ : ℕ) (n : ℤ) := (δ:ℤ)+n*ex
def Z (n : ℤ) := n*ey
def xcoord (δ : ℕ) (n l : ℤ) := X δ n + l*f
def ycoord (n l : ℤ) := Z n + l*g

def nLo (R δ : ℕ) : ℤ :=
  (-(δ:ℤ)*g + min 0 (min ((R:ℤ)*g) (-(R:ℤ)*f)) + tri - 1) / tri
def nHi (R δ : ℕ) : ℤ :=
  (-(δ:ℤ)*g + max 0 (max ((R:ℤ)*g) (-(R:ℤ)*f))) / tri
def lLo (R δ : ℕ) (n : ℤ) : ℤ :=
  max (-(X δ n / f)) (-(((R:ℤ) - X δ n - Z n) / (-f-g)))
def lHi (n : ℤ) : ℤ := Z n / (-g)

def Window (R δ : ℕ) (n l : ℤ) : Prop :=
  nLo R δ ≤ n ∧ n ≤ nHi R δ ∧ lLo R δ n ≤ l ∧ l ≤ lHi n

def MatchesPoint (δ x y : ℕ) (n l : ℤ) : Prop :=
  (x:ℤ) = xcoord δ n l ∧ (y:ℤ) = ycoord n l

/-- If x-δ+(B+1)y=m*t, the inverse coordinates are
n=g*t-fMult*y and l=eMult*y-ey*t. -/
theorem exists_params {x y δ : ℕ} (h : x+(B+1)*y ≡ δ [MOD tri]) :
    ∃ n l : ℤ, MatchesPoint δ x y n l := by
  obtain ⟨t, ht⟩ := h.symm.dvd
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_one] at ht
  refine ⟨g*t - fMult*y, eMult*y - ey*t, ?_⟩
  have he₁ : f * eMult - ex * fMult = -((B:ℤ)+1) := by decide +kernel
  have he₂ : g * eMult - ey * fMult = 1 := by decide +kernel
  unfold MatchesPoint xcoord ycoord X Z
  constructor
  · calc
      _ = (δ:ℤ) + (tri:ℤ)*t + (-((B:ℤ)+1))*y := by rw [← ht]; ring
      _ = _ := by rw [← constants.2.2.2.1, ← he₁]; ring
  · calc
      _ = (g*eMult - ey*fMult)*y := by rw [he₂, one_mul]
      _ = _ := by ring

theorem coordinates {x y δ : ℕ} {n l : ℤ} (h : MatchesPoint δ x y n l) :
    (tri:ℤ)*n = ((x:ℤ)-δ)*g - y*f ∧ (tri:ℤ)*l = ex*y - ey*((x:ℤ)-δ) := by
  rw [h.1, h.2, ← constants.2.2.2.1]
  unfold xcoord ycoord X Z
  constructor <;> ring

theorem params_unique {x y δ : ℕ} {n l n' l' : ℤ}
    (h : MatchesPoint δ x y n l) (h' : MatchesPoint δ x y n' l') :
    n = n' ∧ l = l' := by
  have hm : (tri : ℤ) ≠ 0 := by decide +kernel
  exact ⟨mul_left_cancel₀ hm ((coordinates h).1.trans (coordinates h').1.symm),
    mul_left_cancel₀ hm ((coordinates h).2.trans (coordinates h').2.symm)⟩

theorem congr_of_params {x y δ : ℕ} {n l : ℤ} (h : MatchesPoint δ x y n l) :
    x+(B+1)*y ≡ δ [MOD tri] := by
  apply Nat.ModEq.symm
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨eMult*n + fMult*l, ?_⟩
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_add, Int.natCast_one, h.1, h.2,
      mul_add (tri:ℤ), ← mul_assoc (tri:ℤ) eMult, ← mul_assoc (tri:ℤ) fMult,
      ← constants.2.1, ← constants.2.2.1]
  unfold xcoord ycoord X Z
  ring

#print axioms congr_of_params

lemma negdiv (a b z : ℤ) (hb : 0 < b) : -(a/b) ≤ z ↔ -(z*b) ≤ a := by
  have hh : -z ≤ a/b ↔ -z*b ≤ a := Int.le_ediv_iff_mul_le hb
  rw [neg_mul] at hh
  omega

lemma inner (R δ : ℕ) (n l : ℤ) :
    lLo R δ n ≤ l ∧ l ≤ lHi n ↔
      0 ≤ xcoord δ n l ∧ 0 ≤ ycoord n l ∧ xcoord δ n l + ycoord n l ≤ (R:ℤ) := by
  unfold lLo lHi xcoord ycoord
  rw [max_le_iff, negdiv _ _ _ (by decide +kernel : 0 < f),
      negdiv _ _ _ (by decide +kernel : 0 < -f-g),
      Int.le_ediv_iff_mul_le (by decide +kernel : 0 < -g),
      mul_sub, mul_neg, mul_neg]
  omega

lemma cut (a b r : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ r) :
    r*g ≤ a*g-b*f ∧ a*g-b*f ≤ 0 := by
  have hg : g ≤ 0 := by decide +kernel
  have hf : g ≤ -f := by decide +kernel
  have hp : 0 ≤ f := by decide +kernel
  have h₁ := mul_le_mul_of_nonpos_right hr hg
  have h₂ := mul_le_mul_of_nonneg_left hf hb
  have h₃ := mul_nonpos_of_nonneg_of_nonpos ha hg
  have h₄ := mul_nonneg hb hp
  rw [add_mul] at h₁
  rw [mul_neg] at h₂
  omega

lemma outer (R δ : ℕ) (n l : ℤ)
    (h : 0 ≤ xcoord δ n l ∧ 0 ≤ ycoord n l ∧ xcoord δ n l + ycoord n l ≤ (R:ℤ)) :
    nLo R δ ≤ n ∧ n ≤ nHi R δ := by
  have he : n*(tri:ℤ) = xcoord δ n l * g - (δ:ℤ)*g - ycoord n l * f := by
    rw [← constants.2.2.2.1]
    unfold xcoord ycoord X Z
    ring
  have hx := cut _ _ _ h.1 h.2.1 h.2.2
  have hl : min 0 (min ((R:ℤ)*g) (-(R:ℤ)*f)) ≤ (R:ℤ)*g :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hh : 0 ≤ max 0 (max ((R:ℤ)*g) (-(R:ℤ)*f)) := le_max_left _ _
  have ht : 0 < (tri:ℤ) := by decide +kernel
  unfold nLo nHi
  rw [Int.ediv_le_iff_le_mul ht, Int.le_ediv_iff_mul_le ht, he, neg_mul]
  omega

/-- The two integer loops visit exactly the points of the closed triangle.
Both endpoints are inclusive, and all divisors in these floor divisions
are positive. -/
theorem window_iff (R δ : ℕ) (n l : ℤ) :
    Window R δ n l ↔
      0 ≤ xcoord δ n l ∧ 0 ≤ ycoord n l ∧ xcoord δ n l + ycoord n l ≤ (R:ℤ) := by
  exact ⟨fun h => (inner R δ n l).mp h.2.2, fun h =>
    ⟨(outer R δ n l h).1, (outer R δ n l h).2, (inner R δ n l).mpr h⟩⟩

theorem triangle_iff (R δ x y : ℕ) :
    x+y ≤ R ∧ x+(B+1)*y ≡ δ [MOD tri] ↔
    ∃ n l : ℤ, Window R δ n l ∧ MatchesPoint δ x y n l := by
  constructor
  · rintro ⟨hxy,hm⟩
    obtain ⟨n,l,h⟩ := exists_params hm
    refine ⟨n,l,?_,h⟩
    rw [window_iff, ← h.1, ← h.2]
    omega
  · rintro ⟨n,l,hw,h⟩
    rw [window_iff, ← h.1, ← h.2] at hw
    exact ⟨by omega,congr_of_params h⟩

#print axioms triangle_iff
#print axioms params_unique

end Lattice

/-- The odd part can be chosen canonically. The reduction below even works
with any earlier stopping point in the factorization by powers of two. -/
structure Split (j v α z : ℕ) : Prop where
  small : j ≤ 67
  pos : 0 < z
  eq : 3^j = low j v + 2^α*z

def spare (j v z : ℕ) := 50 - wt (low j v) - wt z
def mass (j v z : ℕ) := 2^(spare j v z)*z
def rotated (Y α : ℕ) := (2^(550-α)*Y) % modulus 539
def shiftedWord (Y α c : ℕ) := (2^c * rotated Y α) % modulus 539
def delta (i j v α z : ℕ) :=
  ((binaryPow 3 (crt i j) tri + tri - 3^j) * 2^(spare j v z) *
    (2^(540-α)*invB)) % tri

lemma col_eq {j v Y : ℕ} (hy : Y % modulus 179 = col j v) :
    low j v + 1024*Y ≡ 3^j [MOD modulus 179] := by
  have hm := restore_shift ((low_lt j v).le.trans (by decide +kernel : 1024 ≤ modulus 179))
    (by decide +kernel : 1024*2^170 ≡ 1 [MOD modulus 179])
    (show Y % modulus 179 = (scan 179 5 j + modulus 179 - low j v)*2^170 % modulus 179
     from hy)
  unfold scan at hm
  rw [binaryPow_eq] at hm
  exact hm.trans ((Nat.mod_modEq _ _).of_mul_left (2^5))

lemma wt_length (n x : ℕ) (h : x < 2^n) : wt x ≤ n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at h
    rw [show x = 0 by omega, wt_zero]
  | succ n ih =>
    rw [pow_succ] at h
    have hi := ih (x/2) (by omega)
    rw [step]
    omega

/-- The difference used by the triangle branch is strictly positive. -/
theorem positive_diff {i j v : ℕ} (h : Joined i j v) : low j v < 3^j := by
  by_contra! hn
  have hc : col j v % modulus 179 = col j v := by
    unfold col
    rw [Nat.mod_mod]
  have hm := col_eq hc
  have hd : low j v - 3^j + 1024*col j v ≡ 0 [MOD modulus 179] := by
    apply Nat.ModEq.add_left_cancel' (3^j)
    rw [← add_assoc, Nat.add_sub_of_le hn, add_zero]
    exact hm
  have hb := wt_length 10 (low j v - 3^j) ((Nat.sub_le _ _).trans_lt (low_lt j v))
  have hw := wt_add (low j v - 3^j) (2^10*col j v)
  rw [wt_shift] at hw
  have hl := h.col_light
  have hp := h.col_pos
  rw [Nat.ModEq, Nat.zero_mod] at hd
  exact (fold_nonzero 179 (low j v - 3^j + 2^10*col j v) (by omega) (by omega)) hd

lemma odd_factor (a : ℕ) (ha : 0 < a) :
    ∃ α z : ℕ, 0 < z ∧ z % 2 = 1 ∧ a = 2^α*z := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : a % 2 = 1
    · exact ⟨0,a,ha,h,by simp⟩
    obtain ⟨α,z,hz,ho,hf⟩ := ih (a/2) (by omega) (by omega)
    exact ⟨α+1,z,hz,ho,by rw [pow_succ', mul_assoc, ← hf]; omega⟩

theorem split_exists {i j v : ℕ} (h : Joined i j v) (hj : j ≤ 67) :
    ∃ α z : ℕ, Split j v α z ∧ z % 2 = 1 := by
  have hp := positive_diff h
  obtain ⟨α,z,hz,ho,hf⟩ := odd_factor (3^j-low j v) (by omega)
  exact ⟨α,z,⟨hj,hz,by omega⟩,ho⟩

theorem sizes {j v α z : ℕ} (h : Split j v α z) :
    α ≤ 540 ∧ z < modulus 179 ∧ 3^j < tri ∧ mass j v z < modulus 179 := by
  have hp : 3^j < 2^107 :=
    (Nat.pow_le_pow_right (by decide : 0 < 3) h.small).trans_lt (by decide +kernel)
  have h₁ : 2^α*z < 2^107 := (Nat.le_add_left _ (low j v)).trans_lt (h.eq ▸ hp)
  have h₂ : z < 2^107 :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^α)).trans_lt h₁
  have h₃ : 2^α < 2^107 := (Nat.le_mul_of_pos_right _ h.pos).trans_lt h₁
  have ha : α ≤ 540 := by
    by_contra! hn
    exact (not_le_of_gt h₃) (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨ha, h₂.trans (by decide +kernel), hp.trans (by decide +kernel), ?_⟩
  have hb : spare j v z ≤ 50 := by unfold spare; omega
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hb) h₂.le).trans_lt
    (by decide +kernel)

#print axioms split_exists

lemma cancel_pow {q a x y : ℕ} (ha : a ≤ 540) (hd : q ∣ modulus 539)
    (h : 2^a*x ≡ 2^a*y [MOD q]) : x ≡ y [MOD q] := by
  have hh := h.mul_left (2^(540-a))
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ha] at hh
  have hm : 2^540 ≡ 1 [MOD q] := (base_eq 539).of_dvd hd
  have hx := hm.mul_right x
  have hy := hm.mul_right y
  rw [one_mul] at hx hy
  exact hx.symm.trans (hh.trans hy)

lemma rotate_mod (Y α : ℕ) (ha : α ≤ 540) :
    2^α * rotated Y α ≡ 1024*Y [MOD modulus 539] := by
  have h := (Nat.mod_modEq (2^(550-α)*Y) (modulus 539)).mul_left (2^α)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : α ≤ 550)] at h
  have h' : 2^550 ≡ 1024 [MOD modulus 539] := by decide +kernel
  exact h.trans (h'.mul_right Y)

lemma rotate_undo (Y α : ℕ) (ha : α ≤ 540) (hy : Y < modulus 539) :
    (2^(530+α)*rotated Y α) % modulus 539 = Y := by
  have hm := (rotate_mod Y α ha).mul_left (2^530)
  rw [← mul_assoc, ← mul_assoc, ← pow_add] at hm
  have he := (show 2^530*1024 ≡ 1 [MOD modulus 539] by decide +kernel).mul_right Y
  rw [one_mul] at he
  exact Nat.mod_eq_of_modEq (hm.trans he) hy

theorem rotate_weight (Y α : ℕ) (ha : α ≤ 540) (hy : Y < modulus 539) :
    wt (rotated Y α) = wt Y := by
  have h₁ := fold_weight 539 (2^(550-α)*Y)
  have h₂ := fold_weight 539 (2^(530+α)*rotated Y α)
  rw [wt_shift] at h₁
  rw [rotate_undo _ _ ha hy, wt_shift] at h₂
  exact le_antisymm h₁ h₂

lemma rotate_small {i j v α z Y : ℕ} (h : Split j v α z) (hy : Word i j v Y) :
    rotated Y α % modulus 179 = z := by
  have hm := col_eq hy.second
  rw [h.eq] at hm
  have hd : modulus 179 ∣ modulus 539 := by decide +kernel
  have hr := (rotate_mod Y α (sizes h).1).of_dvd hd
  have ht := hr.trans (Nat.ModEq.add_left_cancel' (low j v) hm)
  exact Nat.mod_eq_of_modEq (cancel_pow (sizes h).1 hd ht) (sizes h).2.1

theorem spare_eq {i j v α z Y : ℕ} (h : Split j v α z) (hy : Word i j v Y) :
    wt (low j v) + wt z ≤ 50 ∧
    wt z + spare j v z = 50 - wt (low j v) ∧
    wt (rotated Y α) ≤ wt z + spare j v z := by
  have h₁ := fold_weight 179 (rotated Y α)
  rw [rotate_small h hy] at h₁
  have h₂ := rotate_weight Y α (sizes h).1 hy.upper
  have h₃ := hy.light
  unfold spare
  omega

theorem three_blocks {i j v α z Y : ℕ} (h : Split j v α z) (hy : Word i j v Y) :
    let S := shiftedWord Y α (spare j v z)
    (blocks 179 3 S).sum = mass j v z ∧
    ((blocks 179 3 S).map wt).sum ≤ 50 - wt (low j v) := by
  have hs := spare_eq h hy
  have hr := rotated_sum 179 3 (spare j v z) (rotated Y α) z
    (by decide) h.pos (sizes h).2.2.2 (rotate_small h hy) hs.2.2
  dsimp only at hr
  rw [hs.2.1, show (2^(179+1))^3 - 1 = modulus 539 by decide +kernel] at hr
  exact hr

#print axioms three_blocks

def middle (S : ℕ) := (S/B)%B
def top (S : ℕ) := S/B/B

lemma blocks_eq (S : ℕ) (hs : S < modulus 539) :
    blocks 179 3 S = [S%B,middle S,top S] := by
  have hb : 0 < B := by decide +kernel
  have ht : top S < B := by
    unfold top
    rw [Nat.div_lt_iff_lt_mul hb,Nat.div_lt_iff_lt_mul hb]
    exact hs.trans (by decide +kernel)
  change [S%B,middle S,top S % B] = _
  rw [Nat.mod_eq_of_lt ht]

lemma decode (S : ℕ) : S = S%B + B*(middle S+B*top S) := by
  unfold middle top
  rw [Nat.mod_add_div,Nat.mod_add_div]

lemma decode_linear {S x y R : ℕ} (hx : x = middle S) (hy : y = top S)
    (hr : S%B + x + y = R) :
    S = R + (B-1)*(x+(B+1)*y) := by
  have hd := decode S
  rw [← hx, ← hy] at hd
  have hb : 1 ≤ B := by decide +kernel
  calc
    S = R + (B-1)*(x+(B+1)*y) := by
      rw [← hr]
      refine hd.trans ?_
      generalize S%B = a
      generalize B = b at hb ⊢
      obtain ⟨d,hd'⟩ := Nat.exists_eq_add_of_le hb
      rw [hd', Nat.add_sub_cancel_left]
      ring

structure Budget (u R x y : ℕ) : Prop where
  inside : x+y ≤ R
  weight : wt x + wt y + wt (R-x-y) ≤ 50 - wt u

theorem read_blocks {i j v α z Y : ℕ} (h : Split j v α z) (hy : Word i j v Y) :
    let S := shiftedWord Y α (spare j v z)
    let x := middle S
    let y := top S
    let R := mass j v z
    Budget (low j v) R x y ∧ S = R + (B-1)*(x+(B+1)*y) := by
  let S := shiftedWord Y α (spare j v z)
  let R := mass j v z
  have hs : S < modulus 539 := Nat.mod_lt _ (mod_pos 539)
  have hr := three_blocks h hy
  change (blocks 179 3 S).sum = R ∧ _ at hr
  rw [blocks_eq S hs] at hr
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hr
  have he : S%B + middle S + top S = R := by rw [add_assoc]; exact hr.1
  refine ⟨⟨?_,?_⟩,decode_linear rfl rfl he⟩
  · change middle S + top S ≤ R
    omega
  · change wt (middle S) + wt (top S) + wt (R-middle S-top S) ≤ _
    rw [show R-middle S-top S = S%B by omega]
    omega

lemma shifted_mod (Y α c : ℕ) (ha : α ≤ 540) :
    2^α*shiftedWord Y α c ≡ 2^c*(1024*Y) [MOD modulus 539] := by
  have hs := (Nat.mod_modEq (2^c * rotated Y α) (modulus 539)).mul_left (2^α)
  rw [mul_left_comm (2^α)] at hs
  exact hs.trans ((rotate_mod Y α ha).mul_left (2^c))

/-- A congruence modulo the full 540-bit folding modulus, before passing to m. -/
theorem scaled {j v α z x y Y : ℕ} (h : Split j v α z)
    (hs : shiftedWord Y α (spare j v z) = mass j v z + (B-1)*(x+(B+1)*y)) :
    let c := spare j v z
    2^c*3^j + (2^α*(B-1))*(x+(B+1)*y) ≡
      2^c*(low j v + 1024*Y) [MOD modulus 539] := by
  have hm := (shifted_mod Y α (spare j v z) (sizes h).1).add_left
    (2^(spare j v z)*low j v)
  rw [hs, ← mul_add (2^(spare j v z)) (low j v)] at hm
  dsimp only
  refine Nat.ModEq.trans ?_ hm
  unfold Nat.ModEq
  congr 1
  rw [h.eq]
  unfold mass
  ring

#print axioms read_blocks
#print axioms scaled

lemma inverse (α : ℕ) (ha : α ≤ 540) :
    2^(540-α)*invB * (2^α*(B-1)) ≡ 1 [MOD tri] := by
  have hb := numeric_moduli.2.2.2.2.2.1.mul constants.1
  rw [one_mul] at hb
  rw [show 2^(540-α)*invB * (2^α*(B-1)) =
    (2^(540-α)*2^α)*(invB*(B-1)) by ring, ← pow_add, Nat.sub_add_cancel ha]
  exact hb

lemma target_mod {i j v Y : ℕ} (hy : Word i j v Y) :
    low j v + 1024*Y ≡ binaryPow 3 (crt i j) tri [MOD tri] :=
  restore_shift ((low_lt j v).le.trans (by decide +kernel : 1024 ≤ tri))
    (by decide +kernel : 1024*2^530 ≡ 1 [MOD tri])
    (show Y % tri = (binaryPow 3 (crt i j) tri + tri - low j v)*2^530 % tri
     from hy.triangle)

/-- The exact right-hand side of the triangle congruence. Powers with
negative exponents are evaluated by means of 2^540 ≡ 1. -/
theorem linear {i j v α z x y Y : ℕ} (h : Split j v α z) (hy : Word i j v Y)
    (hs : shiftedWord Y α (spare j v z) = mass j v z + (B-1)*(x+(B+1)*y)) :
    x+(B+1)*y ≡ delta i j v α z [MOD tri] := by
  let k := 2^(spare j v z)
  let w := binaryPow 3 (crt i j) tri
  have hm := ((scaled h hs).of_dvd (by decide +kernel : tri ∣ modulus 539)).trans
    ((target_mod hy).mul_left k)
  have hc : 2^α*(B-1)*(x+(B+1)*y) ≡ (w+tri-3^j)*k [MOD tri] := by
    apply Nat.ModEq.add_left_cancel' (k*3^j)
    rw [mul_comm (w+tri-3^j), ← mul_add,
        Nat.add_sub_of_le ((sizes h).2.2.1.le.trans (Nat.le_add_left _ w))]
    exact hm.trans ((Nat.add_modEq_right (n := tri) (a := w)).symm.mul_left k)
  have hx := undo_shift hc (inverse α (sizes h).1)
  exact Nat.ModEq.trans hx (Nat.mod_modEq _ _).symm

theorem origin_mod {j v α z Y : ℕ} (h : Split j v α z)
    (hs : shiftedWord Y α (spare j v z) = mass j v z + (B-1)*(0+(B+1)*0)) :
    low j v + 1024*Y ≡ 3^j [MOD modulus 539] := by
  have hm := scaled h hs
  dsimp only at hm
  rw [mul_zero, add_zero, mul_zero, add_zero] at hm
  exact (cancel_pow (by unfold spare; omega) (dvd_refl _) hm).symm

theorem origin_eq {i j v Y : ℕ} (h : Joined i j v) (hy : Word i j v Y)
    (hj : j ≤ 67) (hi : j = i)
    (hmod : low j v + 1024*Y ≡ 3^j [MOD modulus 539]) :
    low j v + 1024*Y = 3^i := by
  have hlo : low j v + 1024*Y ≡ 3^i [MOD 1024] := by
    have hs := h.first_low
    unfold scan at hs
    rw [binaryPow_eq, Nat.mod_mod_of_dvd _ (by decide +kernel : 1024 ∣ modPair 107 10)] at hs
    rw [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (low_lt j v), hs]
  subst j
  have hm := Nat.mod_lcm hlo hmod
  rw [show Nat.lcm 1024 (modulus 539) = total by decide +kernel] at hm
  exact hm.eq_of_lt_of_lt (join_reverse h hy).2.2.1
    ((Nat.pow_le_pow_right (by decide : 0 < 3) hj).trans_lt (by decide +kernel))

#print axioms linear
#print axioms origin_eq

namespace Lattice

/-- A finite inclusive interval of integers, with an empty list when b < a. -/
def interval (a b : ℤ) := (List.range (b+1-a).toNat).map (fun t : ℕ => a + (t:ℤ))

lemma mem_interval {a b k : ℤ} : k ∈ interval a b ↔ a ≤ k ∧ k ≤ b := by
  simp only [interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, ht'⟩
    omega
  · rintro ⟨ha,hb⟩
    exact ⟨(k-a).toNat,by omega,by omega⟩

def point (δ : ℕ) (n l : ℤ) :=
  ((xcoord δ n l).toNat, (ycoord n l).toNat)

def points (R δ : ℕ) : List (ℕ × ℕ) :=
  (interval (nLo R δ) (nHi R δ)).flatMap fun n =>
    (interval (lLo R δ n) (lHi n)).map (point δ n)

theorem mem_points {R δ x y : ℕ} :
    (x,y) ∈ points R δ ↔ x+y ≤ R ∧ x+(B+1)*y ≡ δ [MOD tri] := by
  rw [triangle_iff]
  simp only [points, List.mem_flatMap, List.mem_map, mem_interval, point, Prod.mk.injEq]
  constructor
  · rintro ⟨n,hn,l,hl,hx,hy⟩
    have hw : Window R δ n l := ⟨hn.1,hn.2,hl⟩
    have hh := (window_iff _ _ _ _).mp hw
    exact ⟨n,l,hw,by unfold MatchesPoint; omega⟩
  · rintro ⟨n,l,hw,hx,hy⟩
    exact ⟨n,⟨hw.1,hw.2.1⟩,l,hw.2.2,by omega,by omega⟩

def hits (u R δ : ℕ) : List (ℕ × ℕ) :=
  (points R δ).filter (fun p =>
    decide (wt p.1 + wt p.2 + wt (R-p.1-p.2) ≤ 50 - wt u))

theorem mem_hits {u R δ x y : ℕ} :
    (x,y) ∈ hits u R δ ↔ Budget u R x y ∧ x+(B+1)*y ≡ δ [MOD tri] := by
  simp only [hits, List.mem_filter, mem_points, decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.inside,h.2⟩,h.1.weight⟩⟩

lemma threshold {R : ℕ} (ht : R*R < 2000*tri) :
    (R:ℤ) < 92217090256411500609597 := by
  have hb : R < 92217090256411500609597 := by
    by_contra! hn
    exact (not_le_of_gt ht)
      ((by decide +kernel :
        2000*tri ≤ 92217090256411500609597*92217090256411500609597).trans
        (Nat.mul_le_mul hn hn))
  omega

lemma floor_bound (x q : ℤ) (hq : 0 < q) : x/q*q ≤ x :=
  (Int.le_ediv_iff_mul_le hq).mp le_rfl

lemma ceil_bound (x q : ℤ) (hq : 0 < q) : x ≤ (x+q-1)/q*q := by
  have hh : x+q-1 < (x+q-1)/q*q + q := (Int.ediv_le_iff_le_mul hq).mp le_rfl
  omega

lemma limits (R : ℕ) :
    min 0 (min ((R:ℤ)*g) (-(R:ℤ)*f)) = (R:ℤ)*g ∧
    max 0 (max ((R:ℤ)*g) (-(R:ℤ)*f)) = 0 := by
  have hg : (R:ℤ)*g ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by decide +kernel)
  have hf : (R:ℤ)*g ≤ -(R:ℤ)*f := by
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by decide +kernel) (by omega)
  have hx : -(R:ℤ)*f ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by decide +kernel)
  rw [min_eq_left hf, min_eq_right hg, max_eq_right hf, max_eq_left hx]
  exact ⟨rfl,rfl⟩

lemma n_count {R : ℕ} (ht : R*R < 2000*tri) (δ : ℕ) :
    (interval (nLo R δ) (nHi R δ)).length ≤ 52 := by
  have hcap := threshold ht
  have hg : (R:ℤ)*(-g) < 52*(tri:ℤ) :=
    (mul_lt_mul_of_pos_right hcap (by decide +kernel : 0 < -g)).trans (by decide +kernel)
  rw [mul_neg] at hg
  have hq : 0 < (tri:ℤ) := by decide +kernel
  have hl : -(δ:ℤ)*g + (R:ℤ)*g ≤ nLo R δ * tri := by
    rw [nLo, (limits R).1]
    exact ceil_bound _ _ hq
  have hh : nHi R δ * tri ≤ -(δ:ℤ)*g := by
    rw [nHi, (limits R).2, add_zero]
    exact floor_bound _ _ hq
  have hd : nHi R δ - nLo R δ < 52 := by
    apply lt_of_mul_lt_mul_right _ hq.le
    rw [sub_mul]
    omega
  rw [interval,List.length_map,List.length_range]
  omega

lemma l_count {R : ℕ} (ht : R*R < 2000*tri) (δ : ℕ) (n : ℤ) :
    (interval (lLo R δ n) (lHi n)).length ≤ 39 := by
  have hcap := threshold ht
  have hg : (R:ℤ) < 39*(-g) := hcap.trans (by decide +kernel)
  rw [interval,List.length_map,List.length_range]
  by_cases hh : lLo R δ n ≤ lHi n
  · have h₁ := (inner R δ n (lLo R δ n)).mp ⟨le_rfl,hh⟩
    have h₂ := (inner R δ n (lHi n)).mp ⟨hh,le_rfl⟩
    have hd : lHi n - lLo R δ n < 39 := by
      apply lt_of_mul_lt_mul_right _ (by decide +kernel : 0 ≤ -g)
      rw [sub_mul,mul_neg,mul_neg]
      unfold ycoord at h₁ h₂
      omega
    omega
  · omega

#print axioms mem_hits
#print axioms n_count
#print axioms l_count

lemma interval_nodup (a b : ℤ) : (interval a b).Nodup := by
  unfold interval
  apply List.Nodup.map _ List.nodup_range
  intro x y h
  dsimp only at h
  omega

lemma point_spec {R δ : ℕ} {n l : ℤ} (hn : n ∈ interval (nLo R δ) (nHi R δ))
    (hl : l ∈ interval (lLo R δ n) (lHi n)) :
    MatchesPoint δ (point δ n l).1 (point δ n l).2 n l := by
  have hm := mem_interval.mp hn
  have hw := (window_iff R δ n l).mp ⟨hm.1,hm.2,mem_interval.mp hl⟩
  exact ⟨Int.toNat_of_nonneg hw.1,Int.toNat_of_nonneg hw.2.1⟩

/-- The list also has no repeated entries. In particular an origin on the
boundary of the closed triangle cannot be counted twice. -/
theorem points_nodup (R δ : ℕ) : (points R δ).Nodup := by
  unfold points
  rw [List.nodup_flatMap]
  constructor
  · intro n hn
    apply List.Nodup.map_on _ (interval_nodup _ _)
    intro l hl m hm he
    have hs := point_spec hn hl
    rw [he] at hs
    exact (params_unique hs (point_spec hn hm)).2
  · apply List.Pairwise.imp_of_mem _ (interval_nodup _ _)
    intro n n' hn hn' hne p hp hp'
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    obtain ⟨m,hm,he⟩ := List.mem_map.mp hp'
    have hs := point_spec hn' hm
    rw [he] at hs
    exact hne (params_unique (point_spec hn hl) hs).1

theorem hits_nodup (u R δ : ℕ) : (hits u R δ).Nodup :=
  (points_nodup R δ).filter _

lemma points_bound {R : ℕ} (ht : R*R < 2000*tri) (δ : ℕ) :
    (points R δ).length ≤ 2028 := by
  let ns := interval (nLo R δ) (nHi R δ)
  let row := fun n => (interval (lLo R δ n) (lHi n)).map (point δ n)
  have width (xs : List ℤ) : (xs.flatMap row).length ≤ xs.length * 39 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hm : (row x).length ≤ 39 := by
        unfold row
        rw [List.length_map]
        exact l_count ht δ x
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact (width ns).trans (Nat.mul_le_mul_right 39 (n_count ht δ))

#print axioms points_nodup
#print axioms points_bound

end Lattice

/-- Deterministic extraction of the odd part. For the short branch
107 steps suffice, including the last odd digit. -/
def factor : ℕ → ℕ → ℕ × ℕ
  | 0, d => (0,d)
  | n+1, d =>
    if d % 2 = 0 then
      let p := factor n (d/2)
      (p.1+1,p.2)
    else (0,d)

lemma factor_spec (n d : ℕ) (hp : 0 < d) (hd : d < 2^n) :
    let p := factor n d
    0 < p.2 ∧ p.2 % 2 = 1 ∧ d = 2^p.1*p.2 := by
  induction n generalizing d with
  | zero => rw [pow_zero] at hd; omega
  | succ n ih =>
    rw [factor]
    by_cases he : d % 2 = 0
    · rw [ite_eq_left he]
      rw [pow_succ] at hd
      obtain ⟨hz,ho,hf⟩ := ih (d/2) (by omega) (by omega)
      refine ⟨hz,ho,?_⟩
      dsimp only
      rw [pow_succ',mul_assoc,← hf]
      omega
    · rw [ite_eq_right he]
      exact ⟨hp,by dsimp only; omega,by simp⟩

def parts (j v : ℕ) := factor 107 (3^j-low j v)
def R (j v : ℕ) := mass j v (parts j v).2
def δ (i j v : ℕ) := delta i j v (parts j v).1 (parts j v).2

theorem parts_spec {i j v : ℕ} (h : Joined i j v) (hj : j ≤ 67) :
    Split j v (parts j v).1 (parts j v).2 ∧ (parts j v).2 % 2 = 1 := by
  have hp := positive_diff h
  have hb : 3^j < 2^107 :=
    (Nat.pow_le_pow_right (by decide : 0 < 3) hj).trans_lt (by decide +kernel)
  obtain ⟨hz,ho,he⟩ := factor_spec 107 (3^j-low j v) (by omega) (by omega)
  exact ⟨⟨hj,hz,by unfold parts; omega⟩,ho⟩

/-- The input budget on a short pair is nonnegative, before assuming
the existence of a 540-bit witness. -/
theorem pair_budget {i j v α z : ℕ} (h : Joined i j v) (hs : Split j v α z) :
    wt (low j v) + wt z ≤ 50 := by
  have hc : col j v % modulus 179 = col j v := by unfold col; rw [Nat.mod_mod]
  have hm := col_eq hc
  rw [hs.eq] at hm
  have hd : modulus 179 ∣ modulus 539 := by decide +kernel
  have hr := (rotate_mod (col j v) α (sizes hs).1).of_dvd hd
  have ht := hr.trans (Nat.ModEq.add_left_cancel' (low j v) hm)
  have he := Nat.mod_eq_of_modEq (cancel_pow (sizes hs).1 hd ht) (sizes hs).2.1
  have hw := fold_weight 179 (rotated (col j v) α)
  have hl : col j v < modulus 539 := by
    unfold col
    exact (Nat.mod_lt _ (mod_pos 179)).trans (by decide +kernel)
  rw [he,rotate_weight _ _ (sizes hs).1 hl] at hw
  exact (Nat.add_le_add_left hw _).trans h.col_light

def useTriangle (j v : ℕ) : Prop := j ≤ 67 ∧ R j v * R j v < 2000*tri

/-- The concrete hit list at a matched pair. -/
def hits (i j v : ℕ) := Lattice.hits (low j v) (R j v) (δ i j v)

theorem hit_of_word {i j v Y : ℕ} (h : Joined i j v) (hj : j ≤ 67) (hy : Word i j v Y) :
    let α := (parts j v).1
    let c := spare j v (parts j v).2
    let S := shiftedWord Y α c
    (middle S,top S) ∈ hits i j v ∧
    S = R j v + (B-1)*(middle S+(B+1)*top S) := by
  have hs := (parts_spec h hj).1
  obtain ⟨hb,he⟩ := read_blocks hs hy
  exact ⟨Lattice.mem_hits.mpr ⟨hb,linear hs hy he⟩,he⟩

lemma low_eq {i j v : ℕ} (h : Joined i j v) : low j v = 3^i % 1024 := by
  have hs := h.first_low
  unfold scan at hs
  rw [binaryPow_eq,Nat.mod_mod_of_dvd _ (by decide +kernel : 1024 ∣ modPair 107 10)] at hs
  exact hs.symm

lemma diagonal_lower {i v : ℕ} (h : Joined i i v) : 7 ≤ i := by
  by_contra! hn
  have hp := positive_diff h
  have hb : 3^i < 1024 :=
    (Nat.pow_le_pow_right (by decide : 0 < 3) (show i ≤ 6 by omega)).trans_lt (by decide)
  rw [low_eq h,Nat.mod_eq_of_lt hb] at hp
  exact lt_irrefl _ hp

def settled (i j v : ℕ) : Prop :=
  ∀ x y : ℕ, (x,y) ∈ hits i j v → i = j ∧ x = 0 ∧ y = 0

theorem settle {i j v : ℕ} (h : Joined i j v) (hj : j ≤ 67) (hc : settled i j v)
    (Y : ℕ) (hy : Word i j v Y) :
    7 ≤ i ∧ i ≤ 67 ∧ j = i ∧ low j v + 1024*Y = 3^i := by
  obtain ⟨hh,hs⟩ := hit_of_word h hj hy
  obtain ⟨hi,hx,hy'⟩ := hc _ _ hh
  subst j
  rw [hx,hy'] at hs
  exact ⟨diagonal_lower h,hj,rfl,origin_eq h hy hj rfl (origin_mod (parts_spec h hj).1 hs)⟩

#print axioms pair_budget
#print axioms settle

/-!
On a genuine diagonal pair i=j the split has u=3^i mod 1024. Therefore
s(u)+s(z)=s(3^i) and the branch selector can use the small powers table.
-/
def realMass (i : ℕ) :=
  let a := 3^i
  let z := (factor 107 (a-a%1024)).2
  2^(50 - OMA.S_oeis_a365215.table.getD i 0)*z

theorem diag_weight {i v α z : ℕ} (h : Joined i i v) (hs : Split i v α z) :
    wt (low i v) + wt z = wt (3^i) := by
  have hd : 2^α*z = 2^10*(3^i/1024) := by
    have he := hs.eq
    rw [low_eq h] at he
    exact Nat.add_left_cancel (he.symm.trans (Nat.mod_add_div _ _).symm)
  have hw := congrArg wt hd
  rw [wt_shift,wt_shift] at hw
  rw [hw,low_eq h]
  exact (wt_split 10 (3^i)).symm

theorem diagonal_mass {i v : ℕ} (h : Joined i i v) (hi : i ≤ 67) :
    R i v = realMass i := by
  have hw := diag_weight h (parts_spec h hi).1
  change _ = OMA.S_oeis_a365215.ones i at hw
  rw [OMA.S_oeis_a365215.small _ (by omega)] at hw
  unfold R mass spare
  rw [Nat.sub_sub,hw]
  unfold parts
  rw [low_eq h]
  rfl

def shortReal (i : ℕ) : Prop := realMass i * realMass i < 2000*tri
instance (i : ℕ) : Decidable (shortReal i) := by unfold shortReal; infer_instance

def triangleIndices := (List.range 68).filter (fun i => decide (realIndex i ∧ shortReal i))
def otherIndices := (List.range 68).filter (fun i => decide (realIndex i ∧ ¬ shortReal i))

theorem diag_route {i : ℕ} (hi : realIndex i) :
    (i ∈ triangleIndices ↔ useTriangle i 0) ∧
    (i ∈ otherIndices ↔ ¬ useTriangle i 0) := by
  have hb : i ≤ 67 := by unfold realIndex at hi; omega
  have hm := diagonal_mass (real_witness hi).1 hb
  simp only [triangleIndices,otherIndices,List.mem_filter,List.mem_range,decide_eq_true_eq,
    useTriangle,shortReal,hm,hi,hb,show i < 68 by omega,true_and]

/-- Exact list of the 12 genuine pairs handled by the graph branch.
The remaining 44 genuine pairs take the triangle branch. -/
theorem branch_counts :
    triangleIndices.length = 44 ∧ otherIndices.length = 12 ∧
    otherIndices = [45,49,53,54,55,56,57,58,59,62,66,67] := by
  decide +kernel

#print axioms diag_route
#print axioms branch_counts

/-- For each genuine short pair the right-hand side of the congruence
is zero. This avoids evaluating a modular power in each test. -/
lemma diagonal_delta {i v : ℕ} (h : Joined i i v) (hi : realIndex i) :
    δ i i v = 0 := by
  have hb : i ≤ 67 := by unfold realIndex at hi; omega
  have hc := (rep_congr h).2.2.1
  rw [(real_witness hi).2.2.2.1, Nat.mod_eq_of_lt (hb.trans_lt (by decide +kernel))] at hc
  have hp : 3^i < tri := (sizes (parts_spec h hb).1).2.2.1
  unfold δ delta
  rw [← hc,binaryPow_eq, Nat.mod_eq_of_lt hp, Nat.add_sub_cancel_left,
      mul_assoc, Nat.mul_mod_right]

open OMA.S_oeis_a365215 in
def trial (i : ℕ) :=
  (Lattice.points (realMass i) 0).filter fun p =>
    decide (pop 77 p.1 + pop 77 p.2 + pop 77 (realMass i - p.1 - p.2)
      ≤ 50 - pop 10 (3^i%1024))

private theorem trial_ok :
    ∀ i : Fin 68, realIndex i.val → shortReal i.val → trial i.val = [(0,0)] := by
  decide +kernel

#print axioms diagonal_delta
#print axioms trial_ok

lemma pop_eq (n x : ℕ) (hx : x < 2^n) : OMA.S_oeis_a365215.pop n x = wt x :=
  OMA.S_oeis_a365215.pop_correct n x hx

/-- Kernel check of every diagonal short pair, including all the points
before the weight test. Only the origin remains in each of the 44 lists. -/
theorem diagonal_hits {i v : ℕ} (h : Joined i i v) (hi : realIndex i)
    (ht : useTriangle i v) : hits i i v = [(0,0)] := by
  have hm := diagonal_mass h ht.1
  have hs : shortReal i := by unfold shortReal; rw [← hm]; exact ht.2
  have hr := Lattice.threshold hs
  have hb : realMass i < 2^77 := by
    have h' : (92217090256411500609597:ℕ) < 2^77 := by decide +kernel
    omega
  have htrial : trial i = [(0,0)] := trial_ok ⟨i, by have := ht.1; omega⟩ hi hs
  rw [← htrial,hits,Lattice.hits,hm,diagonal_delta h hi,low_eq h,trial]
  refine List.filter_congr ?_
  rintro ⟨x,y⟩ hp
  have hxy := (Lattice.mem_points.mp hp).1
  dsimp only
  rw [pop_eq 77 x (by omega),pop_eq 77 y (by omega),
      pop_eq 77 _ (by omega),pop_eq 10 (3^i%1024) (Nat.mod_lt _ (by decide : 0 < 1024))]

private theorem small_table : ∀ i : Fin 68,
    7 ≤ i.val → OMA.S_oeis_a365215.table.getD i.val 0 ≤ 50 → realIndex i.val :=
  by decide +kernel

lemma diagonal_real {i v : ℕ} (h : Joined i i v) (hi : i ≤ 67) : realIndex i := by
  have hw := h.first.light
  have ha : 3^i < modPair 107 10 :=
    (Nat.pow_le_pow_right (by decide : 0 < 3) hi).trans_lt (by decide +kernel)
  unfold scan at hw
  rw [binaryPow_eq,Nat.mod_eq_of_lt ha] at hw
  change OMA.S_oeis_a365215.ones i ≤ 50 at hw
  rw [OMA.S_oeis_a365215.small _ (by omega)] at hw
  exact small_table ⟨i, by omega⟩ (diagonal_lower h) hw

/-- The triangle enumeration is already fully checked for i=j. -/
theorem diagonal_settled {i v : ℕ} (h : Joined i i v) (ht : useTriangle i v) :
    settled i i v := by
  intro x y hp
  rw [diagonal_hits h (diagonal_real h ht.1) ht,List.mem_singleton,Prod.mk.injEq] at hp
  exact ⟨rfl,hp⟩

/-- Only the off-diagonal triangle exclusions remain to be computed. -/
def TriangleCheck : Prop :=
  ∀ (i : Fin (4+p₁)) (j : Fin (3+p₂)) (v : Fin 32),
    Initial i j v → Masks.cost i j v ≤ 50 → useTriangle j v →
    i.val ≠ j.val → hits i j v = []

/-- Specification for the second branch, including only pairs sent there. -/
def OtherCheck : Prop :=
  ∀ (i : Fin (4+p₁)) (j : Fin (3+p₂)) (v : Fin 32),
    Initial i j v → Masks.cost i j v ≤ 50 → ¬ useTriangle j v →
    ∀ Y : ℕ, Word i j v Y →
      7 ≤ i.val ∧ i.val ≤ 67 ∧ j.val = i.val ∧ low j v + 1024*Y = 3^i.val

theorem short_done (check : TriangleCheck) {i j v : ℕ} (h : Joined i j v)
    (hs : Masks.cost i j v ≤ 50) (ht : useTriangle j v) : settled i j v := by
  by_cases hd : i = j
  · subst j
    exact diagonal_settled h ht
  have hh : hits i j v = [] := check ⟨i,h.first.upper⟩ ⟨j,h.second.upper⟩
    ⟨v,h.matching.1⟩ (joined_iff.mp h) hs ht hd
  intro x y hp
  rw [hh] at hp
  exact False.elim (List.not_mem_nil hp)

theorem front_of_branches (check : TriangleCheck) (other : OtherCheck) :
    Front startPeriod := by
  apply front_of_join
  intro i j v h Y hy
  have hs : Masks.cost i j v ≤ 50 := by rw [Masks.cost_eq h]; exact (screen_bound hy).1
  by_cases ht : useTriangle j v
  · exact settle h ht.1 (short_done check h hs ht) Y hy
  · exact other ⟨i,h.first.upper⟩ ⟨j,h.second.upper⟩ ⟨v,h.matching.1⟩
      (joined_iff.mp h) hs ht Y hy

#print axioms diagonal_hits
#print axioms diagonal_settled
#print axioms front_of_branches

/-- A convenient interface for independent graph verifiers. All exceptional
pairs must be genuine, and on the twelve named diagonal pairs one only
needs uniqueness. Existence is already known. -/
def OtherExclusions : Prop :=
  ∀ (i : Fin (4+p₁)) (j : Fin (3+p₂)) (v : Fin 32),
    Initial i j v → Masks.cost i j v ≤ 50 → ¬ useTriangle j v →
    ∀ Y : ℕ, Word i j v Y → i.val = j.val ∧ i.val ≤ 67

def OtherUnique : Prop :=
  ∀ i ∈ otherIndices, ∀ Y Z : ℕ, Word i i 0 Y → Word i i 0 Z → Y = Z

lemma other_iff : OtherCheck ↔ OtherExclusions ∧ OtherUnique := by
  constructor
  · intro check
    constructor
    · intro i j v h hs ht Y hy
      obtain ⟨_,hb,hj,_⟩ := check i j v h hs ht Y hy
      exact ⟨hj.symm,hb⟩
    · intro i hi Y Z hy hz
      have hr : realIndex i := (of_decide_eq_true (List.mem_filter.mp hi).2).1
      have hn := (diag_route hr).2.mp hi
      obtain ⟨h,_,hs,_⟩ := real_witness hr
      rw [← Masks.cost_eq h] at hs
      have hh : ∀ X, Word i i 0 X → low i 0 + 1024*X = 3^i :=
        fun X hx => (check ⟨i,h.first.upper⟩ ⟨i,h.second.upper⟩ ⟨0,by decide⟩
          (joined_iff.mp h) hs hn X hx).2.2.2
      have he := (hh Y hy).trans (hh Z hz).symm
      omega
  · rintro ⟨exc,uniq⟩ i j v h hs ht Y hy
    obtain ⟨hd,hb⟩ := exc i j v h hs ht Y hy
    have hj := joined_iff.mpr h
    have hv : v.val = 0 := by
      refine key_injective (j:=j) hj.matching.1 (by decide) ?_
      rw [← hj.matching.2,hd]
      simp [key]
    rw [← hd,hv] at hj ht hy ⊢
    have hr := diagonal_real hj hb
    have hm := (diag_route hr).2.mpr ht
    have he := uniq _ hm _ _ hy (real_witness hr).2.1
    rw [he, low_eq hj, Nat.mod_add_div]
    exact ⟨diagonal_lower hj,hb,rfl,rfl⟩

/-- The entire triangle branch, leaving its off-diagonal tests and two
precise obligations for the graph branch. -/
theorem front_of_exclusions (short : TriangleCheck)
    (other : OtherExclusions) (uniq : OtherUnique) : Front startPeriod :=
  front_of_branches short (other_iff.mpr ⟨other,uniq⟩)

#print axioms other_iff
#print axioms front_of_exclusions

/-- A short pair has j≥4, and the second scan already certifies its true
weight. There are just 59 possible values of j. -/
def shortJ : List ℕ := [4,5,6] ++ (List.range 68).filter (fun j => decide (realIndex j))

theorem shortJ_length : shortJ.length = 59 := by decide +kernel

theorem mem_shortJ {i j v : ℕ} (h : Joined i j v) (hj : j ≤ 67) :
    4 ≤ j ∧ j ∈ shortJ := by
  have hl : 4 ≤ j := by
    have hh := h.second.lower
    have he := h.second.nonempty
    by_contra! hn
    rw [show j = 3 by omega, scan_initial.2] at he
    exact (by decide : ¬ 2^5 ≤ 27) he
  refine ⟨hl,?_⟩
  rw [shortJ,List.mem_append]
  by_cases hb : 7 ≤ j
  · have hw := h.second.light
    have ha : 3^j < modPair 179 5 :=
      (Nat.pow_le_pow_right (by decide : 0 < 3) hj).trans_lt (by decide +kernel)
    unfold scan at hw
    rw [binaryPow_eq,Nat.mod_eq_of_lt ha] at hw
    change OMA.S_oeis_a365215.ones j ≤ 50 at hw
    rw [OMA.S_oeis_a365215.small _ (by omega)] at hw
    exact Or.inr (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true (small_table ⟨j,by omega⟩ hb hw)⟩)
  · left
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

def slot (j v t : ℕ) := key j v + 34560*t

lemma slot_bound {i j v : ℕ} (h : Joined i j v) (hj : j ≤ 67) :
    i / 34560 < 969 ∧ i = slot j v (i / 34560) := by
  have hl := (mem_shortJ h hj).1
  have he : i % 1080 = j := Nat.mod_eq_of_modEq (compatible h.matching) (by omega)
  have hi := h.first.upper
  unfold p₁ at hi
  constructor
  · omega
  · unfold slot
    rw [← h.matching.2, Nat.mod_add_div]

/-- A finite interface independent of the long scan. Only 59·32·969
triples need even be considered. The branch selector depends on the
first two indices, so the last loop can also be skipped for entire keys. -/
def BucketCheck : Prop :=
  ∀ j ∈ shortJ, ∀ v : Fin 32, useTriangle j v → ∀ t : Fin 969,
    let i := slot j v t
    i ≠ j → Initial i j v → Masks.cost i j v ≤ 50 → hits i j v = []

theorem triangle_iff_buckets : TriangleCheck ↔ BucketCheck := by
  constructor
  · intro check j _ v ht t
    dsimp only
    intro hd hi hs
    exact check ⟨_,hi.1.upper⟩ ⟨j,hi.2.1.upper⟩ v hi hs ht hd
  · intro check i j v hi hs ht hd
    have h := joined_iff.mpr hi
    obtain ⟨hb,he⟩ := slot_bound h ht.1
    have hc := check j (mem_shortJ h ht.1).2 v ht ⟨i.val / 34560,hb⟩
    dsimp only at hc
    rw [← he] at hc
    exact hc hd hi hs

theorem front_of_buckets (short : BucketCheck)
    (other : OtherExclusions) (uniq : OtherUnique) : Front startPeriod :=
  front_of_exclusions (triangle_iff_buckets.mpr short) other uniq

#print axioms triangle_iff_buckets
#print axioms front_of_buckets

end SparsePowers.FrontJoin.Triangle
