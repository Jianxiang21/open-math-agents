import OMAStatements.S_oeis_a302987

/-! Local restrictions on all prime-power divisors of (p+3)/2 for OEIS A302987.
The initial half-modulus lemmas are adapted from @Draconna's R2 (#140697).
The prime-power order argument extends the square test from that work. -/
namespace OrdowskiPrimes
open OMA.S_oeis_a302987
theorem periodic_powers {M : Type*} [Monoid M] {x : M} {d a b : ℕ}
    (period : x ^ d = 1) (matchExp : a ≡ b [MOD d]) : x ^ a = x ^ b := by
  have reduce (k : ℕ) : x ^ k = x ^ (k % d) := by
    conv_lhs => rw [← Nat.mod_add_div k d]
    rw [pow_add, pow_mul, period, one_pow, mul_one]
  rw [reduce a, reduce b]
  exact congrArg (fun k => x ^ k) matchExp

def half (p : ℕ) : ℕ := (p + 3) / 2

theorem half_properties {p : ℕ} (large : 7 < p) (hp : p.Prime)
    (hit : p + 3 ∣ 3 ^ p + 3) :
    p + 3 = 2 * half p ∧ (half p) % 2 = 1 ∧ ¬ 3 ∣ half p ∧ half p ∣ 3 ^ (p-1) + 1 := by
  have pOdd := hp.eq_two_or_odd.resolve_left (by omega)
  have modTwo : p ≡ 1 [MOD 2] := pOdd
  have modFour := periodic_powers (x := (3 : ZMod 4)) (d := 2) (by decide) modTwo
  have forbidsFour : ¬ 4 ∣ p + 3 := by
    intro h
    have zero := (ZMod.natCast_eq_zero_iff (3 ^ p + 3) 4).mpr (h.trans hit)
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at zero
    rw [modFour] at zero
    exact (by decide : ((3 : ZMod 4) ^ 1 + 3) ≠ 0) zero
  let n := half p
  have split : p+3 = 2*n := by dsimp [n, half]; omega
  have nOdd : n % 2 = 1 := by
    by_contra! h
    exact forbidsFour (by omega)
  have noThree : ¬ 3 ∣ n := by
    intro h
    have div : 3 ∣ p := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp div
    omega
  have divN : n ∣ p+3 := by rw [split]; exact dvd_mul_left _ _
  have grows : 3^p+3 = (3^(p-1)+1)*3 := by
    calc
      3^p+3 = 3^((p-1)+1)+3 := congrArg (fun e : ℕ => 3^e+3) (by omega)
      _ = _ := by rw [pow_succ]; ring
  have cop := Nat.prime_three.coprime_iff_not_dvd.mpr noThree
  exact ⟨split, nOdd, noThree, cop.symm.dvd_of_dvd_mul_right (grows ▸ divN.trans hit)⟩

theorem cast_minus_one {q e : ℕ} (div : q ∣ 3^e+1) :
    (3 : ZMod q)^e = -1 := by
  have zero := (ZMod.natCast_eq_zero_iff (3^e+1) q).mpr div
  norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at zero
  exact eq_neg_of_add_eq_zero_left zero


/-- Every prime power dividing the half modulus passes the Fermat test
with exponent q−1, independent of its multiplicity. -/
theorem full_lift {p q k : ℕ} (hit : p ∈ S) (large : 7<p) (hq : q.Prime)
    (div : q^k ∣ half p) : 3^(q-1) ≡ 1 [MOD q^k] := by
  obtain ⟨split,odd,no3,pass⟩ := half_properties large hit.1 hit.2
  cases k with
  | zero => simpa only [pow_zero] using (Nat.modEq_one : 3^(q-1) ≡ 1 [MOD 1])
  | succ k =>
    have qD : q ∣ half p := (dvd_pow_self q (by omega : k+1≠0)).trans div
    have q2 : q≠2 := by rintro rfl; omega
    have q3 : q≠3 := by rintro rfl; exact no3 qD
    have nq : ¬ q ∣ 3 := fun h => q3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
    have co := (hq.coprime_iff_not_dvd.mpr nq).symm.pow_right (k+1)
    have euler := Nat.ModEq.pow_totient co
    rw [Nat.totient_prime_pow_succ hq k] at euler
    let z := (3 : ZMod (q^(k+1)))^(q-1)
    have zq : z^(q^k)=1 := by
      have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr euler
      simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at cast
      rw [Nat.mul_comm (q^k) (q-1),pow_mul] at cast
      exact cast
    have ze : z^(p-1)=1 := by
      have ne := cast_minus_one (div.trans pass)
      have qo := hq.eq_two_or_odd.resolve_left q2
      have e : q-1 ≡ 0 [MOD 2] := by unfold Nat.ModEq; omega
      dsimp [z]
      rw [← pow_mul,Nat.mul_comm (q-1) (p-1),pow_mul,ne]
      simpa using periodic_powers (x:=(-1 : ZMod (q^(k+1)))) (d:=2) (by ring) e
    have nqexp : ¬q ∣ p-1 := by
      intro d
      have top : q ∣ p+3 := split ▸ dvd_mul_of_dvd_right qD 2
      have four := Nat.dvd_sub top d
      rw [show p+3-(p-1)=2^2 by omega] at four
      exact q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow four))
    have cop := (hq.coprime_iff_not_dvd.mpr nqexp).pow_left k
    have g := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one zq) (orderOf_dvd_of_pow_eq_one ze)
    rw [show (q^k).gcd (p-1)=1 from cop] at g
    have same := orderOf_eq_one_iff.mp (Nat.dvd_one.mp g)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,z] using same

/-- Removing an entire prime power from the half modulus bounds that very
prime power by an explicit function of the complementary factor. -/
theorem full_cofactor {p q k t : ℕ} (hit : p ∈ S) (large : 7<p) (hq : q.Prime)
    (eq : half p=q^k*t) : q^k ∣ 3^(2*t)+81 := by
  have div : q^k ∣ half p := eq ▸ dvd_mul_right _ _
  obtain ⟨split,_,_,pass⟩ := half_properties large hit.1 hit.2
  have lift := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (full_lift hit large hq div)
  push_cast at lift
  have step : q ≡ 1 [MOD q-1] :=
    ((Nat.modEq_iff_dvd' hq.one_le).mpr (dvd_refl (q-1))).symm
  have qpow : q^k ≡ 1 [MOD q-1] := by simpa using step.pow k
  have ex : 2*half p ≡ 2*t [MOD q-1] := by
    rw [eq]
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using qpow.mul_left (2*t)
  have prev := cast_minus_one (div.trans pass)
  have exp : p-1+4=2*half p := by omega
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [← periodic_powers lift ex,← exp,pow_add,prev]
  norm_num

end OrdowskiPrimes

#print axioms OrdowskiPrimes.full_lift
#print axioms OrdowskiPrimes.full_cofactor
