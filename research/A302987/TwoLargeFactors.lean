import PrimePowers

/-! In every infinite family of distinct primes in A302987, the second
largest distinct prime factor of the half modulus is unbounded. -/
namespace OrdowskiPrimes
open OMA.S_oeis_a302987
open Finset

/-- An explicit, deliberately coarse bound for almost-smooth half moduli. -/
def smoothBound (B : ℕ) : ℕ :=
  let T := (3^B)^(B+1)
  2*((3^(2*T)+81)*T)+7

theorem bounded_except_one {p q B : ℕ} (hit : p ∈ S) (large : 7 < p)
    (qp : q ∈ (half p).primeFactors)
    (small : ∀ r ∈ (half p).primeFactors, r ≠ q → r ≤ B) : p ≤ smoothBound B := by
  let m := half p
  let F := m.primeFactors.erase q
  let t := ∏ r ∈ F, r^m.factorization r
  let T := (3^B)^(B+1)
  have ⟨split,_,_,_⟩ := half_properties large hit.1 hit.2
  have mn : m ≠ 0 := by dsimp [m]; omega
  have mprod : m=q^m.factorization q*t := by
    rw [mul_comm]
    symm
    exact (Finset.prod_erase_mul m.primeFactors (fun r => r^m.factorization r) qp).trans
      (Nat.prod_primeFactors_pow_factorization mn).symm
  have sub : F ⊆ Finset.range (B+1) := by
    intro r hr
    have mem := Finset.mem_erase.mp hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (small r mem.2 mem.1))
  have card : F.card ≤ B+1 := by simpa using Finset.card_le_card sub
  have tr : t ≤ T := by
    apply (Finset.prod_le_pow_card F (fun r => r^m.factorization r) (3^B) _).trans
      (Nat.pow_le_pow_right (by positivity) card)
    intro r hr
    have mem := Finset.mem_erase.mp hr
    have rp := Nat.prime_of_mem_primeFactors mem.2
    have rb := small r mem.2 mem.1
    have d := (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1 ≤ (3:ℕ)) : 1 ≤ 3^(r-1))).mp
      (full_lift hit large rp (Nat.ordProj_dvd m r)).symm
    have pos : 0 < 3^(r-1)-1 := by
      have g : 1 < 3^(r-1) := Nat.one_lt_pow (by have := rp.two_le; omega) (by decide)
      omega
    apply (Nat.le_of_dvd pos d).trans
    exact (Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have qpow := Nat.le_of_dvd (by positivity : 0 < 3^(2*t)+81)
    (full_cofactor hit large (Nat.prime_of_mem_primeFactors qp) mprod)
  have high : 3^(2*t)+81 ≤ 3^(2*T)+81 := by
    apply Nat.add_le_add_right
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 tr)
  have mb := Nat.mul_le_mul (qpow.trans high) tr
  rw [← mprod] at mb
  change p ≤ 2*((3^(2*T)+81)*T)+7
  dsimp [m] at mb
  omega

/-- Fix any threshold B. Only finitely many admissible primes have fewer
than two distinct prime divisors of (p+3)/2 exceeding B. -/
theorem finite_with_one_large_factor (B : ℕ) :
    Set.Finite {p : ℕ | p ∈ S ∧ ¬∃ r ∈ (half p).primeFactors,
      ∃ q ∈ (half p).primeFactors, B < r ∧ B < q ∧ r ≠ q} := by
  apply (Set.finite_Iic (smoothBound B)).subset
  rintro p ⟨hit,few⟩
  change p ≤ smoothBound B
  by_cases small : p ≤ 7
  · exact small.trans (Nat.le_add_left 7 _)
  have large : 7 < p := by omega
  have mm : 1 < half p := by unfold half; omega
  by_cases has : ∃ q ∈ (half p).primeFactors, B < q
  · obtain ⟨q,hq,gt⟩ := has
    exact bounded_except_one hit large hq (fun r hr ne => le_of_not_gt
      (fun rg => few ⟨r,hr,q,hq,rg,gt,ne⟩))
  · obtain ⟨q,hq⟩ := Nat.nonempty_primeFactors.mpr mm
    exact bounded_except_one hit large hq (fun r hr _ => le_of_not_gt (fun rg => has ⟨r,hr,rg⟩))

end OrdowskiPrimes
#print axioms OrdowskiPrimes.finite_with_one_large_factor
