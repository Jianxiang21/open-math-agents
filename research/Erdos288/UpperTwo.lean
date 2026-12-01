import LengthSearch

namespace HarmonicIntervals

/-- The sum of two consecutive reciprocal terms is already in lowest terms. -/
theorem upper_two_fraction {c : ℕ} (hc : 0<c) :
    window c 2 = ((2*c+1 : ℕ):ℚ)/(c*(c+1) : ℕ) ∧
    (window c 2).den = c*(c+1) := by
  have equ : window c 2 = ((2*c+1 : ℕ):ℚ)/(c*(c+1) : ℕ) := by
    simp only [window,Nat.add_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,zero_add]
    field_simp [show (c:ℚ)≠0 by positivity,show (c:ℚ)+1≠0 by positivity]
    <;> ring
  refine ⟨equ, ?_⟩
  have cop₁ : (2*c+1).Coprime c := by simp
  have cop₂ : (2*c+1).Coprime (c+1) := by rw [show 2*c+1=c+(c+1) by omega]; simp
  have cop := cop₁.mul_right cop₂
  have den := Rat.den_div_eq_of_coprime (a:=((2*c+1 : ℕ):ℤ)) (b:=((c*(c+1):ℕ):ℤ))
    (by positivity) (by simpa only [Int.natAbs_natCast] using cop)
  rw [equ]
  simpa only [Int.cast_natCast, Int.natCast_inj] using den

/-- An exact integer-only test for a fixed earlier harmonic sum and a
two-term upper interval. Its starting point is forced by the denominator. -/
theorem upper_two_iff {q : ℚ} {c : ℕ} {n : ℤ} (hc : 0<c) :
    q + window c 2 = n ↔ q.den = c*(c+1) ∧
      q.num + ((2*c+1 : ℕ):ℤ) = n*q.den := by
  obtain ⟨sum,dq⟩ := upper_two_fraction hc
  have pos : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have num := (div_eq_iff pos).mp (Rat.num_div_den q)
  constructor
  · intro hit
    have eq : q = (n:ℚ) - window c 2 := by linarith
    have den : q.den = c*(c+1) := by
      conv_lhs => rw [eq,sub_eq_add_neg,add_comm,Rat.add_intCast_den,Rat.den_neg_eq_den,dq]
    refine ⟨den, ?_⟩
    rw [sum,← den] at hit
    have eq' := congrArg (fun t : ℚ => t*q.den) hit
    rw [add_mul,div_mul_cancel₀ _ pos,← num] at eq'
    exact_mod_cast eq'
  · rintro ⟨den,hit⟩
    rw [sum,← den]
    apply (mul_left_inj' pos).mp
    rw [add_mul,div_mul_cancel₀ _ pos,← num]
    exact_mod_cast hit

theorem upper_two_square {q : ℚ} {c : ℕ} {n : ℤ} (hc : 0<c)
    (hit : q+window c 2=n) : 4*q.den+1=(2*c+1)^2 := by
  rw [((upper_two_iff hc).mp hit).1]
  ring

end HarmonicIntervals
#print axioms HarmonicIntervals.upper_two_iff
