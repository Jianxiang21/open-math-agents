import Mathlib

/-! A sharper bound for the large prime factors of a binomial coefficient.
The factorization split follows @MBimrose's Erdos288.R5. -/
namespace HarmonicIntervals
open Finset

set_option maxRecDepth 100000 in
theorem quarter_primes {L : ℕ} (large : 4096 ≤ L) :
    4*((range (L+1)).filter Nat.Prime).card ≤ L := by
  rw [← Nat.count_eq_card_filter_range]
  have h := Nat.primeCounting'_add_le (a:=210) (k:=211) (by decide) (by decide) (L-210)
  have p : Nat.primeCounting' 211 = 46 := by decide +kernel
  have t : Nat.totient 210 = 48 := by decide +kernel
  rw [p,t,show 211+(L-210)=L+1 by omega] at h
  change Nat.count Nat.Prime (L+1) ≤ _ at h
  omega

/-- The two binomial coefficients together contain every prime in (L,3L]. -/
theorem medium_prime_dvd {L q : ℕ} (prime : q.Prime) (lo : L<q) (hi : q≤3*L) :
    q ∣ (3*L).choose L * (2*L).choose L := by
  have no : ¬q ∣ L.factorial := fun dv => (not_le.mpr lo) (prime.dvd_factorial.mp dv)
  have t := Nat.choose_mul_factorial_mul_factorial (by omega : L ≤ 3*L)
  have u := Nat.choose_mul_factorial_mul_factorial (by omega : L ≤ 2*L)
  rw [show 3*L-L=2*L by omega] at t
  rw [show 2*L-L=L by omega] at u
  have eq : ((3*L).choose L * (2*L).choose L)*L.factorial^3=(3*L).factorial := by
    rw [← t,← u]; ring
  have dv := Nat.dvd_factorial prime.pos hi
  rw [← eq] at dv
  exact (prime.dvd_mul.mp dv).resolve_right (fun h => no (prime.dvd_of_dvd_pow h))

theorem choose_le_sharp {d L : ℕ} (hd : 0 < d) (hLd : L ≤ d)
    (hrough : ∀ q, q.Prime → L < q → q ∣ d.choose L → q ≤ 3*L ∧ ¬ q ^ 2 ∣ d.choose L) :
    d.choose L ≤ d ^ ((range (L + 1)).filter Nat.Prime).card * ((3*L).choose L * (2*L).choose L) := by
  set C := d.choose L with hCdef
  have hC : C ≠ 0 := (Nat.choose_pos hLd).ne'
  have hfac : C = ∏ q ∈ C.primeFactors, q ^ C.factorization q :=
    (Nat.prod_factorization_pow_eq_self hC).symm
  rw [hfac, ← Finset.prod_filter_mul_prod_filter_not C.primeFactors (· ≤ L)]
  apply Nat.mul_le_mul
  · calc ∏ q ∈ C.primeFactors with q ≤ L, q ^ C.factorization q
        ≤ ∏ _q ∈ C.primeFactors.filter (· ≤ L), d :=
          Finset.prod_le_prod' fun q _ => Nat.pow_factorization_choose_le hd
      _ = d ^ (C.primeFactors.filter (· ≤ L)).card := Finset.prod_const _
      _ ≤ d ^ ((range (L + 1)).filter Nat.Prime).card := by
          apply Nat.pow_le_pow_right hd
          apply Finset.card_le_card
          intro q hq
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hq.1⟩
  · calc ∏ q ∈ C.primeFactors with ¬ q ≤ L, q ^ C.factorization q
        ≤ ∏ q ∈ C.primeFactors with ¬ q ≤ L, q := by
          apply Finset.prod_le_prod'
          intro q hq
          rw [Finset.mem_filter] at hq
          have hqp := Nat.prime_of_mem_primeFactors hq.1
          have hqd := Nat.dvd_of_mem_primeFactors hq.1
          have hle1 : C.factorization q ≤ 1 := by
            by_contra hcon
            have h2 : 2 ≤ C.factorization q := by omega
            exact (hrough q hqp (by omega) hqd).2
              ((hqp.pow_dvd_iff_le_factorization hC).mpr h2)
          calc q ^ C.factorization q ≤ q ^ 1 := Nat.pow_le_pow_right hqp.pos hle1
            _ = q := pow_one q

      _ ≤ ∏ q ∈ ((3*L).choose L * (2*L).choose L).primeFactors, q := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro q hq
            obtain ⟨mem,above⟩ := Finset.mem_filter.mp hq
            have prime := Nat.prime_of_mem_primeFactors mem
            have div := Nat.dvd_of_mem_primeFactors mem
            have pos := Nat.choose_pos (show L ≤ 3*L by omega)
            have pos' := Nat.choose_pos (show L ≤ 2*L by omega)
            exact Nat.mem_primeFactors.mpr ⟨prime,medium_prime_dvd prime (by omega)
              (hrough q prime (by omega) div).1,(Nat.mul_pos pos pos').ne'⟩
          · intro q hq _
            exact (Nat.prime_of_mem_primeFactors hq).one_le
      _ ≤ _ := Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
        (Nat.prod_primeFactors_dvd _)

theorem two_binomial_bound (L : ℕ) :
    (3*L).choose L * (2*L).choose L ≤ 2^(5*L) := by
  have h := Nat.mul_le_mul (Nat.choose_le_two_pow (3*L) L) (Nat.choose_le_two_pow (2*L) L)
  simpa only [← pow_add,show 3*L+2*L=5*L by omega] using h

end HarmonicIntervals
#print axioms HarmonicIntervals.choose_le_sharp
