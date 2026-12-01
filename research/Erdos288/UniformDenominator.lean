import DenominatorFactorials

namespace HarmonicIntervals
open Finset

theorem exact_weight (K i : ℕ) (hi : i≤K) :
    (offsetWeight (K+1) i).natAbs = i.factorial * (K-i).factorial := by
  induction K with
  | zero =>
    have eq : i=0 := by omega
    subst i
    simpa using last_weight 0
  | succ K ih =>
    by_cases eq : i=K+1
    · subst i; simpa using last_weight (K+1)
    · have le : i≤K := by omega
      rw [earlier_weight (mem_range.mpr (show i<K+1 by omega)),ih le]
      have e : K+1-i = (K-i)+1 := by omega
      rw [e,Nat.factorial_succ]
      ring

theorem weight_dvd_factorial {K i : ℕ} (hi : i≤K) : (offsetWeight (K+1) i).natAbs ∣ K.factorial := by
  rw [exact_weight _ _ hi]
  exact ⟨K.choose i, by rw [← Nat.choose_mul_factorial_mul_factorial hi]; ring⟩

private theorem denominator_last (c k : ℕ) :
    rawDen c (k+1) = rawDen c k * (c+k) := by simp [rawDen,prod_range_succ]

private theorem denominator_first (c k : ℕ) :
    rawDen c (k+1) = rawDen (c+1) k * c := by
  unfold rawDen
  rw [prod_range_succ']
  simp only [Nat.add_zero]
  congr 1
  apply prod_congr rfl
  intro i _
  omega

/-- If M is a multiple of every term in a block of length K+1, then
K! times M is a multiple of their product. The induction uses two
overlapping blocks and subtracts their contributions. -/
theorem multiple_product (K c M : ℕ) (multiples : ∀ i≤K, c+i∣M) :
    rawDen c (K+1) ∣ K.factorial*M := by
  induction K generalizing c with
  | zero => simpa [rawDen] using multiples 0 (by decide)
  | succ K ih =>
    have left := ih c (fun i hi => multiples i (by omega))
    have right := ih (c+1) (fun i hi => by
      simpa only [show c+1+i=c+(i+1) by omega] using multiples (i+1) (by omega))
    let P := rawDen c (K+2)
    let G := K.factorial*M
    have dx : P ∣ G*(c+(K+1)) := by
      change rawDen c ((K+1)+1) ∣ _
      rw [denominator_last]
      exact Nat.mul_dvd_mul left (dvd_refl _)
    have dy : P ∣ G*c := by
      change rawDen c ((K+1)+1) ∣ _
      rw [denominator_first]
      exact Nat.mul_dvd_mul right (dvd_refl _)
    rw [Nat.mul_add] at dx
    have diff := (Nat.dvd_add_right dy).mp dx
    rw [Nat.factorial_succ]
    convert diff using 1 <;> dsimp [G,P] <;> ring

/-- Each original term divides the reduced denominator times K!, for
an interval of K+1 terms. -/
theorem term_dvd_reduced_times_factorial {c K i : ℕ} (hc : 0<c) (hi : i≤K) :
    c+i ∣ K.factorial*(window c (K+1)).den := by
  let D := rawDen c (K+1)
  let A := rawNum c (K+1)
  let g := D.gcd A
  have pos : 0<D := prod_pos (fun i _ => by omega)
  have repr : (A:ℚ)/(D:ℚ)=mkRat (A:ℤ) D := by
    simpa only [Int.cast_natCast] using (Rat.mkRat_eq_div (A:ℤ) D).symm
  have den : (window c (K+1)).den = D/g := by
    rw [raw_fraction hc]
    change ((A:ℚ)/(D:ℚ)).den=_
    rw [repr,Rat.den_mkRat,if_neg pos.ne',Int.natAbs_natCast]
  have mem : i∈range (K+1) := mem_range.mpr (by omega)
  have div : c+i∣D := dvd_prod_of_mem (fun j => c+j) mem
  have recover : g*(D/g)=D := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have reduced : c+i∣(c+i).gcd g * (D/g) :=
    Nat.dvd_gcd_mul_iff_dvd_mul.mpr (recover.symm ▸ div)
  have w := local_cancellation mem
    ((Nat.gcd_dvd_right (c+i) g).trans (Nat.gcd_dvd_right D A)) (Nat.gcd_dvd_left (c+i) g)
  rw [den]
  exact reduced.trans (Nat.mul_dvd_mul (w.trans (weight_dvd_factorial hi)) (dvd_refl _))

/-- For any start, the entire raw product divides (K!)² times the reduced
denominator of a length-K+1 harmonic interval. -/
theorem product_dvd_factorial_sq {c K : ℕ} (hc : 0<c) :
    rawDen c (K+1) ∣ K.factorial^2 * (window c (K+1)).den := by
  have h := multiple_product K c _ (fun i hi => term_dvd_reduced_times_factorial hc hi)
  simpa only [pow_two, Nat.mul_assoc] using h

end HarmonicIntervals
#print axioms HarmonicIntervals.product_dvd_factorial_sq
