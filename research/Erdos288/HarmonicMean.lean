import LengthSearch

/-! Inverting a remote interval sum requires only one rounding operation.
This gives an exact starting point when the interval is sufficiently far
from zero compared with the square of its length. -/
namespace HarmonicIntervals
open Finset

private lemma sum_locations (a k : ℕ) :
    ∑ i ∈ range k, ((a:ℚ)+i) = (k:ℚ)*((a:ℚ)+((k:ℚ)-1)/2) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring

/-- The harmonic mean lies between the arithmetic mean and the product
of the extreme terms divided by their arithmetic mean. -/
theorem mean_bounds {a k : ℕ} (ha : 0<a) (_hk : 0<k) :
    let A := (a:ℚ)+((k:ℚ)-1)/2
    let b := (a:ℚ)+k-1
    (k:ℚ)*A ≤ A^2*window a k ∧ (a:ℚ)*b*window a k ≤ (k:ℚ)*A := by
  let A := (a:ℚ)+((k:ℚ)-1)/2
  let b := (a:ℚ)+k-1
  have hsum := sum_locations a k
  change ∑ i ∈ range k, ((a:ℚ)+i) = (k:ℚ)*A at hsum
  have win : window a k = ∑ i ∈ range k, ((a:ℚ)+i)⁻¹ := by rw [window_sum]; push_cast; rfl
  have lo (i : ℕ) (_ : i ∈ range k) :
      2*A-((a:ℚ)+i) ≤ A^2*((a:ℚ)+i)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (((a:ℚ)+i)-A)]
  have high (i : ℕ) (hi : i ∈ range k) :
      (a:ℚ)*b*((a:ℚ)+i)⁻¹ ≤ (a:ℚ)+b-((a:ℚ)+i) := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have ii : (i:ℚ)+1 ≤ k := by exact_mod_cast (mem_range.mp hi : i+1 ≤ k)
    have m : (i:ℚ) ≤ (k:ℚ)-1 := by linarith
    have v : 0 ≤ b-((a:ℚ)+i) := by dsimp [b]; linarith
    nlinarith [mul_nonneg (show 0 ≤ (i:ℚ) by positivity) v]
  constructor
  · have hh := sum_le_sum lo
    rw [sum_sub_distrib,hsum,← Finset.mul_sum (range k) (fun i => ((a:ℚ)+i)⁻¹),← win] at hh
    simp only [sum_const,card_range,nsmul_eq_mul] at hh
    change (k:ℚ)*A ≤ A^2*window a k
    nlinarith only [hh]
  · have hh := sum_le_sum high
    rw [sum_sub_distrib,hsum,← Finset.mul_sum (range k) (fun i => ((a:ℚ)+i)⁻¹),← win] at hh
    simp only [sum_const,card_range,nsmul_eq_mul] at hh
    change (a:ℚ)*b*window a k ≤ (k:ℚ)*A
    calc
      _ ≤ (k:ℚ)*((a:ℚ)+b)-(k:ℚ)*A := hh
      _ = _ := by dsimp [A,b]; ring

theorem rounded_start {a k : ℕ} (ha : 0<a) (hk : 0<k)
    (far : ((k:ℚ)-1)^2 < 4*(a:ℚ)+2*((k:ℚ)-1)) :
    a = ⌈(k:ℚ)/window a k - ((k:ℚ)-1)/2⌉₊ := by
  let A := (a:ℚ)+((k:ℚ)-1)/2
  let b := (a:ℚ)+k-1
  have ka : 1 ≤ (k:ℚ) := by exact_mod_cast hk
  have aa : 0 < (a:ℚ) := by exact_mod_cast ha
  have apos : 0<A := by dsimp [A]; linarith
  have wp := window_pos ha hk
  obtain ⟨lo,hi⟩ := mean_bounds ha hk
  change (k:ℚ)*A ≤ A^2*window a k at lo
  change (a:ℚ)*b*window a k ≤ (k:ℚ)*A at hi
  have up : (k:ℚ)/window a k ≤ A := by
    apply (div_le_iff₀ wp).mpr
    apply (mul_le_mul_iff_left₀ apos).mp
    nlinarith only [lo]
  have gap : A*(A-1)<(a:ℚ)*b := by dsimp [A,b]; nlinarith only [far]
  have low : A-1 < (k:ℚ)/window a k := by
    apply (lt_div_iff₀ wp).mpr
    apply (mul_lt_mul_iff_left₀ apos).mp
    nlinarith only [(mul_lt_mul_of_pos_right gap wp).trans_le hi]
  apply Nat.le_antisymm
  · have step : a-1 < ⌈(k:ℚ)/window a k - ((k:ℚ)-1)/2⌉₊ := by
      apply Nat.lt_ceil.mpr
      rw [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one]
      dsimp [A] at low
      linarith
    omega
  · apply Nat.ceil_le.mpr
    dsimp [A] at up
    linarith

end HarmonicIntervals
#print axioms HarmonicIntervals.rounded_start
