import SecondOrder
import OneLeft

namespace SparsePowers.Certificate.Sieve
open OMA.S_oeis_a365215 Orbit
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 3072

def AllExclusions : Prop :=
  ∀ i, i ≤ 67 → wt (3^i) ≤ 50 →
    Exclusion i shortQ shortU 727 1453 ∨ Exclusion i longQ longU 1056331 65537

private lemma plus {T q : ℕ} (h : binaryPow 2 T q + 1 = q) : q ∣ 2^T+1 := by
  rw [binaryPow_eq] at h
  have hh := (Nat.mod_modEq (2^T) q).symm.add_right 1
  rw [h] at hh
  exact Nat.modEq_zero_iff_dvd.mp (hh.trans Nat.modulus_modEq_zero)

theorem second_lift (h : AllExclusions) : advances row := by
  intro i v D hi hw hD hT htest
  have hg := every row (List.getElem_mem _)
  obtain ⟨hsl,hsm,hll,hlm,hd,ht,hf⟩ := parameters
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨_, _, hb, hb', _, _, hdiv, hlow, _⟩, _⟩, _⟩ := hg
  have hpow : 3^row.p ≡ 1 [MOD 2^row.b] :=
    pow_of_binary (Nat.one_lt_two_pow (Nat.ne_of_gt hb)) hlow
  have hper : row.p ∣ startPeriod * gain := (dvd_mul_right _ _).trans hdiv
  obtain ⟨Z,hZ,hwt,_,htarget,hzero⟩ := double_lift_back ht hi rfl rfl hper hb' hpow htest hT hD
  have aux : ∀ q u d e, valid row q d = true → valid row u e = true →
      Exclusion i q u d e → Z = 0 := by
    intro q u d e hq hu hex
    simp only [valid, decide_eq_true_eq] at hq hu
    obtain ⟨hq1,hd1,hqM,hqL,hqP,hqd⟩ := hq
    obtain ⟨hu1,he1,huM,huL,huP,hue⟩ := hu
    exact hex Z hZ hwt (v%d) (v%e) (Nat.mod_lt _ hd1) (Nat.mod_lt _ he1)
      (htarget q d (modulus_of_binary hq1 hqM) (plus hqL)
        (pow_of_binary hq1 hqP) (pow_of_binary hq1 hqd))
      (htarget u e (modulus_of_binary hu1 huM) (plus huL)
        (pow_of_binary hu1 huP) (pow_of_binary hu1 hue))
  have hz : Z = 0 := (h i hi hw).elim (aux _ _ _ _ hsl hsm) (aux _ _ _ _ hll hlm)
  have hnew := hzero hz
  have h727 := extract_order orders.1 hnew htest
  have h1453 := extract_order orders.2.1 hnew htest
  have h65537 := extract_order orders.2.2 hnew htest
  right
  rw [hd, mul_comm row.T, hf]
  exact ⟨hnew,Nat.lcm_dvd h727 (Nat.lcm_dvd h1453 h65537)⟩

theorem back_from_exclusions (h : AllExclusions) : Back startPeriod gain lastIndex := by
  have hall : ∀ r ∈ steps, advances r := by
    intro r hr
    have hg := every r hr
    rw [← List.take_append_drop 4 steps] at hr
    rcases List.mem_append.mp hr with hs|hs
    · have hs' := hs
      rw [show steps.take 4 = [firstRow,secondRow,row3,row4] by rfl] at hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl
      · exact first_lift
      · exact second_lift h
      · exact later_two.1
      · exact later_two.2
    · have hh := of_decide_eq_true (List.all_eq_true.mp shapes.2 r hs)
      intro i v D hi hw hD hT htest
      by_cases h2 : r.d = 2
      · exact double_row r hg (hh.2 h2) h2 i v D hi hw hD hT htest
      · exact Or.inr (odd_row cubic r hg hh.1 h2 i v D hi hw hD hT htest)
  intro i _ hi hw j _ D _ hD hproj htest
  exact induct_steps hi hw hD checked.2.1 hall (hproj.of_mul_left _) htest

#print axioms second_lift
#print axioms back_from_exclusions
end SparsePowers.Certificate.Sieve
