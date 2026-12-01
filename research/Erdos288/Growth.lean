import LengthSearch

namespace HarmonicIntervals

theorem window_append (a u v : ℕ) : window a (u+v) = window a u + window (a+u) v := by
  induction v with
  | zero => simp [window]
  | succ v ih => rw [Nat.add_succ,window,window,ih,Nat.add_assoc,add_assoc]

/-- Multiplying the one-term exponential bounds telescopes across the interval. -/
theorem exp_window (a k : ℕ) (ha : 2≤a) :
    Real.exp (window a k : ℝ) * ((a:ℝ)-1) ≤ (a:ℝ)+k-1 := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    let x : ℝ := a+k
    have xpos : 0<x := by dsimp [x]; positivity
    have inv : x*x⁻¹=1 := mul_inv_cancel₀ xpos.ne'
    have h := Real.add_one_le_exp (-x⁻¹)
    rw [Real.exp_neg] at h
    have raw := mul_le_mul_of_nonneg_left h xpos.le
    have row : x-1 ≤ x / Real.exp x⁻¹ := by
      rw [div_eq_mul_inv]
      calc
        x-1 = x*(-x⁻¹+1) := by rw [mul_add,mul_neg,inv,mul_one]; ring
        _ ≤ _ := raw
    have endpoint := (le_div_iff₀ (Real.exp_pos _)).mp row
    rw [window, Rat.cast_add, Rat.cast_inv_nat, Real.exp_add]
    push_cast
    change Real.exp (window a k : ℝ) * Real.exp x⁻¹ * ((a:ℝ)-1) ≤ _
    calc
      _ = (Real.exp (window a k : ℝ) * ((a:ℝ)-1)) * Real.exp x⁻¹ := by ring
      _ ≤ (x-1)*Real.exp x⁻¹ := mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ ≤ x := endpoint
      _ = _ := by dsimp [x]; ring

/-- If disjoint intervals with lengths u and v add to n, their total
length is at least (exp(n)-1)(a-1), where a is the earlier start. -/
theorem separated_growth {a u c v n : ℕ} (ha : 2≤a) (sep : a+u≤c)
    (hit : window a u + window c v = n) :
    (Real.exp n-1) * ((a:ℝ)-1) ≤ u+v := by
  have cmp := window_antitone (by omega : 0<a+u) sep v
  have h : (n : ℚ) ≤ window a (u+v) := by rw [window_append, ← hit]; linarith
  have h' : (n:ℝ) ≤ (window a (u+v):ℝ) := by exact_mod_cast h
  have mono := Real.exp_le_exp.mpr h'
  have pos : 0 ≤ (a:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤a by omega))
  have g := (mul_le_mul_of_nonneg_right mono pos).trans (exp_window a (u+v) ha)
  push_cast at g
  linarith

/-- A rational form of the exponential bound, convenient for searches. -/
theorem rational_start_bound {a u c v n : ℕ} (ha : 2≤a) (sep : a+u≤c) (np : 0<n)
    (strict : v<u) (hit : window a u + window c v = n) : 13*a ≤ 7*(a+u-1)+9 := by
  have g := separated_growth ha sep hit
  have e : (19:ℝ) / 7 < Real.exp n := by
    apply lt_of_lt_of_le _ (Real.exp_le_exp.mpr (show (1:ℝ) ≤ n by exact_mod_cast np))
    linarith [Real.exp_one_gt_d9]
  have aa : 0 < (a:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<a by omega))
  have prod := mul_lt_mul_of_pos_right (sub_lt_sub_right e 1) aa
  have iv : (12:ℝ)*a < 7*((u:ℝ)+v)+12 := by linarith
  have ar : 12*a < 7*(u+v)+12 := by exact_mod_cast iv
  omega

end HarmonicIntervals
#print axioms HarmonicIntervals.separated_growth
