import PrimePowers

/-! Quadratic reciprocity cuts the allowed prime divisors of the half
modulus down to the two classes 1 and 5 modulo 24. -/
namespace OrdowskiPrimes
open OMA.S_oeis_a302987

theorem factor_residue {p q : ℕ} (hit : p ∈ S) (large : 7<p)
    (hq : q.Prime) (qd : q ∣ half p) : q%24=1 ∨ q%24=5 := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨split,odd,no3,pass⟩ := half_properties large hit.1 hit.2
  have q2 : q≠2 := by rintro rfl; omega
  have q3 : q≠3 := by rintro rfl; exact no3 qd
  have qo := hq.eq_two_or_odd.resolve_left q2
  have nz : (3 : ZMod q) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)
    exact q3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h')
  have neg := cast_minus_one (qd.trans pass)
  let u := (p-1)/2
  have ex : u*2=p-1 := by dsimp [u]; omega
  have uodd : Odd u := by rw [Nat.odd_iff]; dsimp [u]; omega
  have sq : ((3 : ZMod q)^u)^2 = -1 := by rw [← pow_mul,ex,neg]
  have four := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
  have q4 : q%4=1 := by omega
  have qr := @legendreSym.quadratic_reciprocity_one_mod_four q 3 _ _ q4 (by decide)
  have euler := legendreSym.eq_pow q 3
  push_cast at euler
  have eval3 := legendreSym.eq_pow 3 q
  rw [qr] at eval3
  have val3 : ((legendreSym q 3 : ℤ) : ZMod 3) = (q : ZMod 3) := by simpa using eval3
  have tw : (q/2)*u=(u*2)*(q/4) := by
    have qeven : q/2=2*(q/4) := by omega
    rw [qeven]; ring
  have bridge : ((legendreSym q 3 : ℤ) : ZMod q)^u=(-1)^(q/4) := by
    rw [euler,← pow_mul,tw,pow_mul,ex,neg]
  have neq : (1 : ZMod q) ≠ -1 := by
    intro he
    have zero : (2 : ZMod q)=0 := by linear_combination he
    have two := (ZMod.natCast_eq_zero_iff 2 q).mp zero
    exact q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp two)
  rcases legendreSym.eq_one_or_neg_one q (by simpa using nz : ((3 : ℤ) : ZMod q) ≠ 0) with one | negOne
  · rw [one] at bridge val3
    simp only [Int.cast_one,one_pow] at bridge
    have q8 : q%8=1 := by
      by_contra! bad
      have oddQuarter : Odd (q/4) := by rw [Nat.odd_iff]; omega
      exact neq (by simpa only [oddQuarter.neg_one_pow] using bridge)
    have qmod : q % 3 = 1 := (ZMod.natCast_eq_natCast_iff' q 1 3).mp (by simpa using val3.symm)
    exact Or.inl (by omega)
  · rw [negOne] at bridge val3
    simp only [Int.cast_neg,Int.cast_one,uodd.neg_one_pow] at bridge
    have q8 : q%8=5 := by
      by_contra! bad
      have evenQuarter : Even (q/4) := by rw [Nat.even_iff]; omega
      exact neq (by simpa only [evenQuarter.neg_one_pow] using bridge.symm)
    have qmod : q%3=2 := (ZMod.natCast_eq_natCast_iff' q 2 3).mp
      (val3.symm.trans (by decide : (((-1 : ℤ) : ZMod 3))=2))
    exact Or.inr (by omega)

/-- The two permitted factor residues form a multiplicative subgroup modulo
24, giving two possible prime residues modulo 48. -/
theorem prime_residue {p : ℕ} (hit : p ∈ S) (large : 7<p) : p%48=7 ∨ p%48=47 := by
  have ⟨split,_,_,_⟩ := half_properties large hit.1 hit.2
  have prod (L : List ℕ) (h : ∀ q ∈ L, q%24=1 ∨ q%24=5) :
      L.prod%24=1 ∨ L.prod%24=5 := by
    induction L with
    | nil => decide
    | cons q L ih =>
      have head := h q (List.mem_cons_self ..)
      have rest := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      rw [List.prod_cons,Nat.mul_mod]
      rcases head with h1 | h1 <;> rcases rest with h2 | h2 <;> rw [h1,h2] <;> decide
  have m := prod (half p).primeFactorsList (fun q h =>
    factor_residue hit large (Nat.prime_of_mem_primeFactorsList h) (Nat.dvd_of_mem_primeFactorsList h))
  rw [Nat.prod_primeFactorsList (by omega : half p≠0)] at m
  omega

end OrdowskiPrimes

#print axioms OrdowskiPrimes.prime_residue
