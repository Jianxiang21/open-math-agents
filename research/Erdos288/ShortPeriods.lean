import PeriodicCancellation

namespace HarmonicIntervals

/-- Denominator cancellation for four consecutive reciprocals,
indexed by the starting point modulo nine. -/
def fourFactor (c : ℕ) := if c%9=3 then 18 else if 3∣c then 6 else 2

private theorem four_table : ∀ r : Fin 36,
    cancelled (r.val+1) 4 = fourFactor (r.val+1) := by decide +kernel

theorem four_exact {c : ℕ} (positive : 0<c) : cancelled c 4 = fourFactor c := by
  let r := (c-1)%36
  have small : r<36 := Nat.mod_lt _ (by decide)
  have base : (Nat.factorial 3) * Nat.lcmUpto 3 = 36 := by decide +kernel
  have eq : c ≡ r+1 [MOD (Nat.factorial 3)*Nat.lcmUpto 3] := by
    rw [base]; unfold Nat.ModEq; dsimp [r]; omega
  have short := cancellation_periodic positive (by omega : 0<r+1) eq
  rw [show cancelled c 4=cancelled (r+1) 4 from short,
    four_table (⟨r,small⟩ : Fin 36)]
  unfold fourFactor
  dsimp [r]
  have h9 : ((c-1)%36+1)%9 = c%9 := by omega
  have h3 : 3 ∣ ((c-1)%36+1) ↔ 3∣c := by omega
  change (if ((c-1)%36+1)%9=3 then 18 else if 3∣((c-1)%36+1) then 6 else 2) = _
  by_cases div : 3∣c
  · simp [h9,h3.mpr div,div]
  · have no : ¬ 3 ∣ ((c-1)%36+1) := fun h => div (h3.mp h)
    simp [h9,no,div]

/-- The 36-entry period for a block of five consecutive reciprocals. -/
def fiveFactor (c : ℕ) : ℕ :=
  [2,36,18,8,6,12,2,24,6,4,18,72,2,12,6,8,6,12,2,72,18,4,6,24,2,12,6,8,18,36,2,24,6,4,6,24][(c-1)%36]!

set_option maxRecDepth 30000 in
private theorem five_table : ∀ r : Fin 288,
    cancelled (r.val+1) 5 = fiveFactor (r.val+1) := by decide +kernel

theorem five_exact {c : ℕ} (positive : 0<c) : cancelled c 5 = fiveFactor c := by
  let r := (c-1)%288
  have small : r<288 := Nat.mod_lt _ (by decide)
  have base : (Nat.factorial 4) * Nat.lcmUpto 4 = 288 := by decide +kernel
  have eq : c ≡ r+1 [MOD (Nat.factorial 4)*Nat.lcmUpto 4] := by
    rw [base]; unfold Nat.ModEq; dsimp [r]; omega
  have short := cancellation_periodic positive (by omega : 0<r+1) eq
  rw [show cancelled c 5=cancelled (r+1) 5 from short,
    five_table (⟨r,small⟩ : Fin 288)]
  unfold fiveFactor
  congr 1
  dsimp [r]
  omega

end HarmonicIntervals
#print axioms HarmonicIntervals.four_exact
#print axioms HarmonicIntervals.five_exact
