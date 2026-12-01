import Mathlib

/-! Exact finite search for pairs of harmonic intervals with bounded lengths.
The endpoints are unrestricted. All ranges below follow from bounds for the
harmonic mean of a block of consecutive positive integers. -/
namespace HarmonicIntervals

/-- The sum over the positive integers starting at a, of length k. -/
def window (a : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => window a k + ((a+k : ℕ) : ℚ)⁻¹

theorem window_sum (a k : ℕ) :
    window a k = ∑ i ∈ Finset.range k, ((a+i : ℕ) : ℚ)⁻¹ := by
  induction k with
  | zero => simp [window]
  | succ k ih => rw [window,ih,Finset.sum_range_succ]

theorem window_pos {a k : ℕ} (ha : 0<a) (hk : 0<k) : 0 < window a k := by
  rw [window_sum]
  apply Finset.sum_pos
  · intro i _; positivity
  · exact ⟨0,Finset.mem_range.mpr hk⟩

theorem window_bounds {a k : ℕ} (ha : 0<a) (hk : 0<k) :
    (k : ℚ) / (a+k-1 : ℕ) ≤ window a k ∧ window a k ≤ (k : ℚ) / a := by
  rw [window_sum]
  constructor
  · have h (i : ℕ) (hi : i ∈ Finset.range k) :
        (((a+k-1 : ℕ) : ℚ))⁻¹ ≤ (((a+i : ℕ) : ℚ))⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast (show a+i ≤ a+k-1 by have := Finset.mem_range.mp hi; omega)
    simpa [div_eq_mul_inv] using Finset.sum_le_sum h
  · have h (i : ℕ) (_ : i ∈ Finset.range k) :
        (((a+i : ℕ) : ℚ))⁻¹ ≤ (a : ℚ)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast Nat.le_add_right a i
    simpa [div_eq_mul_inv] using Finset.sum_le_sum h

theorem window_antitone {a c : ℕ} (ha : 0<a) (ac : a≤c) (k : ℕ) :
    window c k ≤ window a k := by
  rw [window_sum,window_sum]
  apply Finset.sum_le_sum
  intro i _
  apply inv_anti₀ (by positivity)
  exact_mod_cast Nat.add_le_add_right ac i

/-- Given the harmonic sum r and the length k, there are at most k
possible starts, regardless of the size of the endpoints. -/
theorem inverse_window {a k : ℕ} {r : ℚ} (ha : 0<a) (hk : 0<k)
    (eq : window a k=r) : ∃ j<k, a=⌊(k:ℚ)/r⌋₊-j := by
  have rp := eq ▸ window_pos ha hk
  have bounds := window_bounds ha hk
  rw [eq] at bounds
  have low : (a : ℚ) ≤ (k:ℚ)/r := (le_div_iff₀ rp).mpr (by
    simpa [mul_comm] using (le_div_iff₀ (by positivity : (0:ℚ)<a)).mp bounds.2)
  have high : (k:ℚ)/r ≤ ((a+k-1:ℕ):ℚ) := (div_le_iff₀ rp).mpr (by
    simpa [mul_comm] using (div_le_iff₀ (by exact_mod_cast (show 0<a+k-1 by omega))).mp bounds.1)
  have lo : a ≤ ⌊(k:ℚ)/r⌋₊ := Nat.le_floor low
  have hi : ⌊(k:ℚ)/r⌋₊ ≤ a+k-1 := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (k:ℚ)/r)).trans high
  exact ⟨⌊(k:ℚ)/r⌋₊-a,by omega,by omega⟩

theorem bounded_start_total {a c u v n L : ℕ} (ha : 0<a) (ac : a≤c)
    (hu : 0<u) (hv : 0<v) (hn : 0<n) (uL : u≤L) (vL : v≤L)
    (hit : window a u + window c v = n) : a ≤ 2*L ∧ n ≤ 2*L := by
  have hc : 0<c := by omega
  have first := (window_bounds ha hu).2
  have second := (window_antitone ha ac v).trans (window_bounds ha hv).2
  have sum := add_le_add first second
  rw [hit,← add_div] at sum
  have prod := (le_div_iff₀ (by positivity : (0:ℚ)<a)).mp sum
  have mul : n*a ≤ u+v := by exact_mod_cast prod
  have x := Nat.le_mul_of_pos_left a hn
  have y := Nat.le_mul_of_pos_right n ha
  omega

/-- The seven pairs, with their starting points in increasing order. -/
def known (a u c v : ℕ) : Bool :=
  [(1,1,1,1),(1,2,1,2),(1,2,2,1),(1,3,6,1),(2,1,2,1),(2,2,6,1),(3,4,20,1)].contains (a,u,c,v)

def checkCase (a u v n : ℕ) : Bool :=
  let first := window a u
  let r := (n:ℚ)-first
  if r ≤ 0 ∨ window a v < r then true else
    let top := ⌊(v:ℚ)/r⌋₊
    (List.range v).all fun j =>
      let c := top-j
      decide (c<a) || known a u c v || decide (window c v ≠ r)

theorem checkCase_sound {a u c v n : ℕ} (ha : 0<a) (ac : a≤c)
    (hv : 0<v) (hit : window a u + window c v = n)
    (checked : checkCase a u v n) : known a u c v := by
  have hc : 0<c := by omega
  have eq : window c v=(n:ℚ)-window a u := by linarith
  have rp := window_pos hc hv
  have weak := window_antitone ha ac v
  unfold checkCase at checked
  simp only [← eq,not_le.mpr rp,not_lt.mpr weak,or_self,if_false] at checked
  obtain ⟨j,hj,place⟩ := inverse_window hc hv (rfl : window c v = window c v)
  have h := List.all_eq_true.mp checked j (List.mem_range.mpr hj)
  simpa [← place,not_lt.mpr ac] using h

def checkStart (L a : ℕ) : Bool :=
  (List.range L).all fun i => (List.range L).all fun j =>
    (List.range ⌊window a (i+1) + window a (j+1)⌋₊).all fun w =>
      checkCase a (i+1) (j+1) (w+1)

theorem checkStart_sound {L a u c v n : ℕ} (ha : 0<a) (ac : a≤c)
    (hu : 0<u) (hv : 0<v) (hn : 0<n) (uL : u≤L) (vL : v≤L)
    (hit : window a u + window c v = n) (checked : checkStart L a) : known a u c v := by
  have nL : n ≤ ⌊window a u + window a v⌋₊ := Nat.le_floor
    (hit ▸ add_le_add (le_refl _) (window_antitone ha ac v))
  have one := List.all_eq_true.mp checked (u-1) (List.mem_range.mpr (by omega))
  have two := List.all_eq_true.mp one (v-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel (by omega : 1≤u),Nat.sub_add_cancel (by omega : 1≤v)] at two
  have out := List.all_eq_true.mp two (n-1) (List.mem_range.mpr (by omega))
  apply checkCase_sound ha ac hv hit
  simpa only [Nat.sub_add_cancel (by omega : 1≤u),Nat.sub_add_cancel (by omega : 1≤v),
    Nat.sub_add_cancel (by omega : 1≤n)] using out

end HarmonicIntervals
#print axioms HarmonicIntervals.checkStart_sound
