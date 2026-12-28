import SecondStep

namespace SparsePowers.Certificate.Sieve
open OMA.S_oeis_a365215
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

theorem by_cases_68
    (h0 : Exclusion 0 shortQ shortU 727 1453)
    (h1 : Exclusion 1 shortQ shortU 727 1453)
    (h2 : Exclusion 2 shortQ shortU 727 1453)
    (h3 : Exclusion 3 shortQ shortU 727 1453)
    (h4 : Exclusion 4 shortQ shortU 727 1453)
    (h5 : Exclusion 5 shortQ shortU 727 1453)
    (h6 : Exclusion 6 shortQ shortU 727 1453)
    (h7 : Exclusion 7 shortQ shortU 727 1453)
    (h8 : Exclusion 8 shortQ shortU 727 1453)
    (h9 : Exclusion 9 shortQ shortU 727 1453)
    (h10 : Exclusion 10 shortQ shortU 727 1453)
    (h11 : Exclusion 11 shortQ shortU 727 1453)
    (h12 : Exclusion 12 shortQ shortU 727 1453)
    (h13 : Exclusion 13 shortQ shortU 727 1453)
    (h14 : Exclusion 14 shortQ shortU 727 1453)
    (h15 : Exclusion 15 shortQ shortU 727 1453)
    (h16 : Exclusion 16 shortQ shortU 727 1453)
    (h17 : Exclusion 17 shortQ shortU 727 1453)
    (h18 : Exclusion 18 shortQ shortU 727 1453)
    (h19 : Exclusion 19 shortQ shortU 727 1453)
    (h20 : Exclusion 20 shortQ shortU 727 1453)
    (h21 : Exclusion 21 shortQ shortU 727 1453)
    (h22 : Exclusion 22 shortQ shortU 727 1453)
    (h23 : Exclusion 23 shortQ shortU 727 1453)
    (h24 : Exclusion 24 shortQ shortU 727 1453)
    (h25 : Exclusion 25 shortQ shortU 727 1453)
    (h26 : Exclusion 26 shortQ shortU 727 1453)
    (h27 : Exclusion 27 shortQ shortU 727 1453)
    (h28 : Exclusion 28 shortQ shortU 727 1453)
    (h29 : Exclusion 29 shortQ shortU 727 1453)
    (h30 : Exclusion 30 shortQ shortU 727 1453)
    (h31 : Exclusion 31 shortQ shortU 727 1453)
    (h32 : Exclusion 32 shortQ shortU 727 1453)
    (h33 : Exclusion 33 shortQ shortU 727 1453)
    (h34 : Exclusion 34 shortQ shortU 727 1453)
    (h35 : Exclusion 35 shortQ shortU 727 1453)
    (h36 : Exclusion 36 shortQ shortU 727 1453)
    (h37 : Exclusion 37 shortQ shortU 727 1453)
    (h38 : Exclusion 38 shortQ shortU 727 1453)
    (h39 : Exclusion 39 shortQ shortU 727 1453)
    (h40 : Exclusion 40 shortQ shortU 727 1453)
    (h41 : Exclusion 41 shortQ shortU 727 1453)
    (h42 : Exclusion 42 shortQ shortU 727 1453)
    (h43 : Exclusion 43 shortQ shortU 727 1453)
    (h44 : Exclusion 44 shortQ shortU 727 1453)
    (h45 : Exclusion 45 shortQ shortU 727 1453)
    (h46 : Exclusion 46 shortQ shortU 727 1453)
    (h47 : Exclusion 47 shortQ shortU 727 1453)
    (h48 : Exclusion 48 shortQ shortU 727 1453)
    (h49 : Exclusion 49 longQ longU 1056331 65537)
    (h50 : Exclusion 50 shortQ shortU 727 1453)
    (h51 : Exclusion 51 shortQ shortU 727 1453)
    (h52 : Exclusion 52 longQ longU 1056331 65537)
    (h53 : Exclusion 53 longQ longU 1056331 65537)
    (h54 : Exclusion 54 longQ longU 1056331 65537)
    (h55 : Exclusion 55 longQ longU 1056331 65537)
    (h56 : Exclusion 56 longQ longU 1056331 65537)
    (h57 : Exclusion 57 longQ longU 1056331 65537)
    (h58 : Exclusion 58 longQ longU 1056331 65537)
    (h59 : Exclusion 59 longQ longU 1056331 65537)
    (h62 : Exclusion 62 longQ longU 1056331 65537)
    (h66 : Exclusion 66 longQ longU 1056331 65537)
    (h67 : Exclusion 67 longQ longU 1056331 65537) : AllExclusions := by
  intro i hi hw
  have hw' : table.getD i 0 ≤ 50 := (small i (by omega)).symm.trans_le hw
  interval_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl h2
  · exact Or.inl h3
  · exact Or.inl h4
  · exact Or.inl h5
  · exact Or.inl h6
  · exact Or.inl h7
  · exact Or.inl h8
  · exact Or.inl h9
  · exact Or.inl h10
  · exact Or.inl h11
  · exact Or.inl h12
  · exact Or.inl h13
  · exact Or.inl h14
  · exact Or.inl h15
  · exact Or.inl h16
  · exact Or.inl h17
  · exact Or.inl h18
  · exact Or.inl h19
  · exact Or.inl h20
  · exact Or.inl h21
  · exact Or.inl h22
  · exact Or.inl h23
  · exact Or.inl h24
  · exact Or.inl h25
  · exact Or.inl h26
  · exact Or.inl h27
  · exact Or.inl h28
  · exact Or.inl h29
  · exact Or.inl h30
  · exact Or.inl h31
  · exact Or.inl h32
  · exact Or.inl h33
  · exact Or.inl h34
  · exact Or.inl h35
  · exact Or.inl h36
  · exact Or.inl h37
  · exact Or.inl h38
  · exact Or.inl h39
  · exact Or.inl h40
  · exact Or.inl h41
  · exact Or.inl h42
  · exact Or.inl h43
  · exact Or.inl h44
  · exact Or.inl h45
  · exact Or.inl h46
  · exact Or.inl h47
  · exact Or.inl h48
  · exact Or.inr h49
  · exact Or.inl h50
  · exact Or.inl h51
  · exact Or.inr h52
  · exact Or.inr h53
  · exact Or.inr h54
  · exact Or.inr h55
  · exact Or.inr h56
  · exact Or.inr h57
  · exact Or.inr h58
  · exact Or.inr h59
  · exact False.elim ((by decide +kernel : ¬ (table.getD 60 0 ≤ 50)) hw')
  · exact False.elim ((by decide +kernel : ¬ (table.getD 61 0 ≤ 50)) hw')
  · exact Or.inr h62
  · exact False.elim ((by decide +kernel : ¬ (table.getD 63 0 ≤ 50)) hw')
  · exact False.elim ((by decide +kernel : ¬ (table.getD 64 0 ≤ 50)) hw')
  · exact False.elim ((by decide +kernel : ¬ (table.getD 65 0 ≤ 50)) hw')
  · exact Or.inr h66
  · exact Or.inr h67

#print axioms by_cases_68
end SparsePowers.Certificate.Sieve
