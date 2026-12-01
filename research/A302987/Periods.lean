import PrimePowers

/-! An odd divisor search for A302987, indexed by the multiplicative order of −9. -/
namespace OrdowskiPrimes
open OMA.S_oeis_a302987

noncomputable def period (m : ℕ) := orderOf (-9 : ZMod m)

def GoodHalf (m : ℕ) : Prop := 5 ≤ m ∧ Odd m ∧ m ∣ 9^(m-2)+1

theorem good_of_hit {p : ℕ} (hit : p ∈ S) (large : 3<p) : GoodHalf (half p) := by
  by_cases h : 7<p
  · obtain ⟨split,odd,_,div⟩ := half_properties h hit.1 hit.2
    refine ⟨by omega,Nat.odd_iff.mpr odd,?_⟩
    have e : p-1=2*(half p-2) := by omega
    simpa only [e,pow_mul,show 3^2=9 by decide] using div
  · have h7 : p = 7 := by
      obtain ⟨prime,pass⟩ := hit
      interval_cases p
      · exact ((by decide : ¬Nat.Prime 4) prime).elim
      · exact ((by decide : ¬8 ∣ 3^5+3) pass).elim
      · exact ((by decide : ¬Nat.Prime 6) prime).elim
      · rfl
    subst p
    norm_num [GoodHalf,half]

theorem period_dvd {m : ℕ} (good : GoodHalf m) : period m ∣ m-2 := by
  obtain ⟨hm,odd,hit⟩ := good
  have od : Odd (m-2) := by rw [Nat.odd_iff] at odd ⊢; omega
  apply orderOf_dvd_of_pow_eq_one
  rw [od.neg_pow]
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at z
  linear_combination -z

theorem original_divisibility {m : ℕ} (good : GoodHalf m) :
    (2*m-3)+3 ∣ 3^(2*m-3)+3 := by
  obtain ⟨hm,odd,hit⟩ := good
  have expo : 2*m-3=2*(m-2)+1 := by omega
  have divM : m ∣ 3^(2*m-3)+3 := by
    rw [expo,pow_succ,pow_mul,show 3^2=9 by decide,show 9^(m-2)*3+3=(9^(m-2)+1)*3 by ring]
    exact dvd_mul_of_dvd_left hit _
  have modtwo : 2 ∣ 3^(2*m-3)+3 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.pow_mod]
    simp
  have cp := Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat
  rw [show 2*m-3+3=2*m by omega]
  exact cp.mul_dvd_of_dvd_of_dvd modtwo divM

/-- Every odd divisor m of 9^D+1 with m≡2 mod the odd index D gives
the required divisibility for p=2m−3. The independent test is primality. -/
theorem divisor_construction {m D : ℕ} (hm : 5 ≤ m) (om : Odd m)
    (dm : D ∣ m-2) (md : m ∣ 9^D+1) : GoodHalf m := by
  refine ⟨hm,om,?_⟩
  obtain ⟨t,ht⟩ := dm
  have om' : Odd (m-2) := by rw [Nat.odd_iff] at om ⊢; omega
  rw [ht] at om'
  have ot := (Nat.odd_mul.mp om').2
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr md
  push_cast at z
  have minus : (9:ZMod m)^D= -1 := by linear_combination z
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [ht,pow_mul,minus,ot.neg_one_pow]
  simp

theorem good_fiber {m : ℕ} (good : GoodHalf m) :
    Odd (period m) ∧ m ∣ 9^(period m)+1 := by
  have om := good.2.1
  have large := good.1
  have od : Odd (m-2) := by rw [Nat.odd_iff] at om ⊢; omega
  obtain ⟨t,ht⟩ := period_dvd good
  rw [ht] at od
  have odd := (Nat.odd_mul.mp od).1
  refine ⟨odd,?_⟩
  have eq := pow_orderOf_eq_one (-9 : ZMod m)
  change (-9 : ZMod m)^(period m)=1 at eq
  rw [odd.neg_pow] at eq
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -eq

end OrdowskiPrimes
#print axioms OrdowskiPrimes.divisor_construction
#print axioms OrdowskiPrimes.good_fiber
