import ShortPeriods

namespace HarmonicIntervals

theorem four_period_iff (p : ℕ) :
    (∀ c : ℕ, 0<c → cancelled (c+p) 4 = cancelled c 4) ↔ 9∣p := by
  constructor
  · intro h
    have test := h 3 (by decide)
    rw [four_exact (by omega),four_exact (by decide)] at test
    unfold fourFactor at test
    split_ifs at test <;> omega
  · intro step c hc
    rw [four_exact (by omega),four_exact hc]
    unfold fourFactor
    have e : (c+p)%9=c%9 := by omega
    have d : 3∣c+p ↔ 3∣c := by omega
    simp only [e,d]

private theorem five_obstruction : ∀ r : Fin 36, r.val ≠ 0 → ∃ j : Fin 36,
    fiveFactor (j.val+1+r.val) ≠ fiveFactor (j.val+1) := by decide +kernel

theorem five_period_iff (p : ℕ) :
    (∀ c : ℕ, 0<c → cancelled (c+p) 5 = cancelled c 5) ↔ 36∣p := by
  have shift (x y : ℕ) (h : (x-1)%36=(y-1)%36) : fiveFactor x=fiveFactor y := by
    unfold fiveFactor
    rw [h]
  constructor
  · intro period
    by_contra bad
    let r : Fin 36 := ⟨p%36,Nat.mod_lt _ (by decide)⟩
    have rn : r.val ≠ 0 := by change p%36≠0; omega
    obtain ⟨j,diff⟩ := five_obstruction r rn
    apply diff
    have h := period (j.val+1) (by omega)
    rw [five_exact (by omega),five_exact (by omega)] at h
    apply Eq.trans _ h
    apply shift
    dsimp [r]
    omega
  · intro dv c hc
    rw [five_exact (by omega),five_exact hc]
    exact shift _ _ (by omega)

end HarmonicIntervals
#print axioms HarmonicIntervals.four_period_iff
#print axioms HarmonicIntervals.five_period_iff
