import UpperTwo

namespace HarmonicIntervals

/-- For three consecutive terms the unreduced numerator and denominator
have greatest common divisor 2 for even starts and 1 for odd starts. -/
theorem upper_three_gcd (c : ℕ) : (c*(c+1)*(c+2)).gcd (3*c^2+6*c+2) =
    if 2∣c then 2 else 1 := by
  let A := 3*c^2+6*c+2
  let D := c*(c+1)*(c+2)
  let g := D.gcd A
  change g=_
  have da : g∣A := Nat.gcd_dvd_right _ _
  have dd : g∣D := Nat.gcd_dvd_left _ _
  have elim : A*(3*c^2+6*c+1)=9*(c+1)*D+2 := by dsimp [A,D]; ring
  have lhs := dvd_mul_of_dvd_left da (3*c^2+6*c+1)
  rw [elim] at lhs
  have two : g∣2 := (Nat.dvd_add_right (dvd_mul_of_dvd_right dd (9*(c+1)))).mp lhs
  have cases := (Nat.dvd_prime Nat.prime_two).mp two
  by_cases even : 2∣c
  · rw [if_pos even]
    have ad : 2∣A := by
      obtain ⟨k,ck⟩ := even
      exact ⟨6*k^2+6*k+1, by dsimp [A]; rw [ck]; ring⟩
    have dd' : 2∣D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left even (c+1)) (c+2)
    have both : 2∣g := Nat.dvd_gcd dd' ad
    rcases cases with one|two
    · rw [one] at both; omega
    · exact two
  · rw [if_neg even]
    rcases cases with one|two
    · exact one
    · have odd : c=2*(c/2)+1 := by omega
      have oddA : A=2*(6*(c/2)^2+12*(c/2)+5)+1 := by
        dsimp [A]
        conv_lhs => rw [odd]
        ring
      rw [two,oddA] at da
      omega

theorem upper_three_fraction {c : ℕ} (hc : 0<c) :
    window c 3 = ((3*c^2+6*c+2 : ℕ):ℚ)/(c*(c+1)*(c+2) : ℕ) ∧
    (window c 3).den = (c*(c+1)*(c+2)) / (if 2∣c then 2 else 1) := by
  let A := 3*c^2+6*c+2
  let D := c*(c+1)*(c+2)
  have eq : window c 3 = (A:ℚ)/(D:ℚ) := by
    dsimp [A,D]
    simp only [window,Nat.add_zero,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,zero_add]
    field_simp [show (c:ℚ)≠0 by positivity,show (c:ℚ)+1≠0 by positivity, show (c:ℚ)+2≠0 by positivity]
    <;> ring
  refine ⟨eq, ?_⟩
  have repr : (A:ℚ)/(D:ℚ)= mkRat (A:ℤ) D := by simpa only [Int.cast_natCast] using (Rat.mkRat_eq_div (A:ℤ) D).symm
  rw [eq,repr,Rat.den_mkRat,if_neg (by dsimp [D]; positivity : D ≠ 0)]
  simp only [Int.natAbs_natCast]
  dsimp [A,D]
  rw [upper_three_gcd]

/-- The numerator of any earlier sum completed by a two-term interval
is a square root of one modulo its denominator. -/
theorem two_numerator_residue {q : ℚ} {c : ℕ} {n : ℤ} (hc : 0<c)
    (hit : q+window c 2=n) : (q.den:ℤ) ∣ q.num^2-1 := by
  obtain ⟨den, num⟩ := (upper_two_iff hc).mp hit
  have num' : q.num = n*q.den - (2*(c:ℤ)+1) := by push_cast at num; linarith
  refine ⟨n^2*(q.den:ℤ)-2*n*(2*(c:ℤ)+1)+4, ?_⟩
  rw [num',den]
  push_cast
  ring

end HarmonicIntervals
#print axioms HarmonicIntervals.upper_three_fraction
#print axioms HarmonicIntervals.two_numerator_residue
