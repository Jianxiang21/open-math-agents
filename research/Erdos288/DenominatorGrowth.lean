import LengthSearch

namespace HarmonicIntervals
open Finset

def rawDen (c k : ℕ) := ∏ i ∈ range k, (c+i)
def rawNum (c k : ℕ) := ∑ i ∈ range k, ∏ j ∈ (range k).erase i, (c+j)

/-- A signed product of differences among the offsets in a block. -/
def offsetWeight (k i : ℕ) : ℤ := ∏ j ∈ (range k).erase i, ((j:ℤ)-i)

/-- The absolute discriminant of the k consecutive integer offsets. -/
def offsetDiscriminant (k : ℕ) : ℕ := ∏ i ∈ range k, (offsetWeight k i).natAbs

theorem raw_fraction {c k : ℕ} (hc : 0<c) : window c k = (rawNum c k:ℚ)/(rawDen c k:ℚ) := by
  have pos : 0 < rawDen c k := prod_pos (fun i _ => by omega)
  apply (eq_div_iff (by exact_mod_cast pos.ne')).mpr
  rw [window_sum, sum_mul,rawNum,Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  have eq := mul_prod_erase (range k) (fun j => c+j) hi
  change ((c+i : ℕ):ℚ)⁻¹ * ((∏ j∈range k, (c+j):ℕ):ℚ) = _
  rw [← eq,Nat.cast_mul,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

/-- Within the common divisor of the numerator and the i-th term, every
other numerator summand vanishes, leaving just the differences of offsets. -/
theorem local_cancellation {g c k i : ℕ} (hi : i∈range k)
    (num : g∣rawNum c k) (term : g∣c+i) : g∣(offsetWeight k i).natAbs := by
  have zeroN := (ZMod.natCast_eq_zero_iff (rawNum c k) g).mpr num
  have zeroI := (ZMod.natCast_eq_zero_iff (c+i) g).mpr term
  have sumI : ((rawNum c k:ℕ):ZMod g) =
      ∏ j∈(range k).erase i, ((c+j:ℕ):ZMod g) := by
    simp only [rawNum,Nat.cast_sum,Nat.cast_prod]
    apply sum_eq_single i
    · intro l _ ne
      exact prod_eq_zero (mem_erase.mpr ⟨ne.symm,hi⟩) zeroI
    · exact fun no => (no hi).elim
  have hj (j : ℕ) : ((c+j:ℕ):ZMod g) = (j:ZMod g)-(i:ZMod g) := by
    push_cast at zeroI ⊢
    linear_combination zeroI
  have v : ((offsetWeight k i:ℤ):ZMod g) = 0 := by
    rw [← zeroN,sumI]
    simp only [offsetWeight,Int.cast_prod,Int.cast_sub,Int.cast_natCast,hj]
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp v
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dvd

private theorem gcd_prod_dvd (a : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) :
    a.gcd (∏ i∈s, f i) ∣ ∏ i∈s, a.gcd (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s out ih =>
    rw [prod_insert out,prod_insert out]
    let g := a.gcd (f x * ∏ i∈s, f i)
    have ga : g∣a := Nat.gcd_dvd_left _ _
    have gp : g∣f x * ∏ i∈s, f i := Nat.gcd_dvd_right _ _
    have part (t : ℕ) : g.gcd t ∣ a.gcd t :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans ga) (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr gp).trans
      (Nat.mul_dvd_mul (part _) ((part _).trans ih))

theorem cancellation_dvd_discriminant (c k : ℕ) :
    (rawNum c k).gcd (rawDen c k) ∣ offsetDiscriminant k := by
  apply (gcd_prod_dvd (rawNum c k) (range k) (fun i => c+i)).trans
  apply prod_dvd_prod_of_dvd
  intro i hi
  exact local_cancellation hi (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

/-- The product of all denominators divides a fixed length-dependent
constant times the reduced denominator of the harmonic sum. -/
theorem product_dvd_reduced_den {c k : ℕ} (hc : 0<c) :
    rawDen c k ∣ offsetDiscriminant k * (window c k).den := by
  let A := rawNum c k
  let D := rawDen c k
  have pos : 0<D := prod_pos (fun i _ => by omega)
  have repr : (A:ℚ)/(D:ℚ) = mkRat (A:ℤ) D := by
    simpa only [Int.cast_natCast] using (Rat.mkRat_eq_div (A:ℤ) D).symm
  have den : (window c k).den = D/(D.gcd A) := by
    rw [raw_fraction hc]
    change ((A:ℚ)/(D:ℚ)).den=_
    rw [repr,Rat.den_mkRat,if_neg pos.ne',Int.natAbs_natCast]
  have canc : D.gcd A ∣ offsetDiscriminant k := by rw [Nat.gcd_comm]; exact cancellation_dvd_discriminant c k
  obtain ⟨t,eq⟩ := canc
  refine ⟨t, ?_⟩
  have recovered := Nat.div_mul_cancel (Nat.gcd_dvd_left D A)
  rw [eq,den]
  change D.gcd A*t*(D/(D.gcd A))=D*t
  calc
    _ = (D/(D.gcd A)*D.gcd A)*t := by ring
    _ = _ := by rw [recovered]

end HarmonicIntervals
#print axioms HarmonicIntervals.product_dvd_reduced_den
