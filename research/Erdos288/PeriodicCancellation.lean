import LcmRecovery

namespace HarmonicIntervals

/-- The common factor removed when reducing the raw harmonic fraction. -/
def cancelled (c k : ℕ) := (rawDen c k).gcd (rawNum c k)

theorem cancel_times_den {c k : ℕ} (hc : 0<c) :
    cancelled c k * (window c k).den = rawDen c k := by
  let D := rawDen c k
  let A := rawNum c k
  have pos : 0<D := Finset.prod_pos (fun i _ => by omega)
  have repr : (A:ℚ)/(D:ℚ)=mkRat (A:ℤ) D := by
    simpa only [Int.cast_natCast] using (Rat.mkRat_eq_div (A:ℤ) D).symm
  rw [raw_fraction hc]
  change D.gcd A * ((A:ℚ)/(D:ℚ)).den = D
  rw [repr,Rat.den_mkRat,if_neg pos.ne',Int.natAbs_natCast]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem cancelled_dvd_period {c K : ℕ} (hc : 0<c) :
    cancelled c (K+1) ∣ K.factorial*Nat.lcmUpto K := by
  let q := (window c (K+1)).den
  have h := product_dvd_recovered_lcm (K:=K) hc
  have d : rawDen c (K+1) ∣ K.factorial*(q*Nat.lcmUpto K) :=
    h.trans (Nat.mul_dvd_mul (dvd_refl _) (Nat.lcm_dvd_mul _ _))
  rw [← cancel_times_den hc] at d
  apply Nat.dvd_of_mul_dvd_mul_right (show 0<q from Rat.den_pos _)
  convert d using 1 <;> ring

private theorem divides_shift {c z k g : ℕ} (step : c ≡ z [MOD g])
    (num : g∣rawNum c k) (den : g∣rawDen c k) : g∣cancelled z k := by
  have eqDen : rawDen c k ≡ rawDen z k [MOD g] :=
    Nat.ModEq.prod (fun j _ => step.add_right j)
  have eqNum : rawNum c k ≡ rawNum z k [MOD g] :=
    Nat.ModEq.sum (fun _ _ => Nat.ModEq.prod (fun j _ => step.add_right j))
  exact Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp (eqDen.symm.trans (Nat.modEq_zero_iff_dvd.mpr den)))
    (Nat.modEq_zero_iff_dvd.mp (eqNum.symm.trans (Nat.modEq_zero_iff_dvd.mpr num)))

/-- For fixed length the cancellation factor is periodic in the start,
with K! times lcm(1,…,K) as one explicit period. -/
theorem cancellation_periodic {c z K : ℕ} (hc : 0<c) (hz : 0<z)
    (modulus : c ≡ z [MOD K.factorial*Nat.lcmUpto K]) :
    cancelled c (K+1) = cancelled z (K+1) := by
  apply Nat.dvd_antisymm
  · apply divides_shift (modulus.of_dvd (cancelled_dvd_period hc))
    · exact Nat.gcd_dvd_right _ _
    · exact Nat.gcd_dvd_left _ _
  · apply divides_shift (modulus.symm.of_dvd (cancelled_dvd_period hz))
    · exact Nat.gcd_dvd_right _ _
    · exact Nat.gcd_dvd_left _ _

end HarmonicIntervals
#print axioms HarmonicIntervals.cancellation_periodic
