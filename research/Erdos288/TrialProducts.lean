import BandTools

namespace HarmonicIntervals
open Finset

/-- Trial division only through the square root. Its correctness follows from
the usual bound on the least divisor of a composite integer. -/
def trialPrime (n : ℕ) : Bool :=
  decide (2≤n) && (List.range (n.sqrt+1)).all (fun j => decide (j<2 ∨ ¬ j∣n))

theorem trialPrime_iff (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨lo, test⟩
    exact ⟨lo, fun m lower upper => (test m (by omega)).resolve_left (by omega)⟩
  · rintro ⟨lo, test⟩
    refine ⟨lo, fun m hm => ?_⟩
    by_cases small : m<2
    · exact Or.inl small
    · exact Or.inr (test m (by omega) (by omega))

/-- A direct product over the primes in (l,k], evaluated without building a finite set. -/
def primeProductFrom (l : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    if l < k+1 ∧ trialPrime (k+1) = true then (k+1) * primeProductFrom l k else primeProductFrom l k

theorem primeProduct_eq (l k : ℕ) :
    (∏ q ∈ (Ioc l k).filter Nat.Prime, q) = primeProductFrom l k := by
  induction k with
  | zero => simp [primeProductFrom]
  | succ k ih =>
    by_cases above : l < k+1
    · have e : Ioc l (k+1) = insert (k+1) (Ioc l k) := by
        ext x
        simp only [mem_Ioc,mem_insert]
        omega
      have absent : k+1 ∉ (Ioc l k).filter Nat.Prime := by simp
      by_cases prime : (k+1).Prime <;>
        simp [e, filter_insert, prime, above, primeProductFrom, trialPrime_iff, ih, absent]
    · have empty : Ioc l (k+1) = ∅ := Ioc_eq_empty_of_le (by omega)
      have empty' : Ioc l k = ∅ := Ioc_eq_empty_of_le (by omega)
      simp [empty'] at ih
      simp [empty,primeProductFrom,above,← ih]

def fastCount (h : ℕ) := Nat.count (fun n => trialPrime n = true) (h+1)

theorem rejects_of_direct {l h C : ℕ} (bound : fastCount h ≤ l ∧
    h.factorial*3^(fastCount h)*primeProductFrom l (3*h) < 2^(fastCount h)*C^(l-fastCount h)) :
    rejects l h C := by
  unfold rejects pc roughProduct
  rw [primeProduct_eq, ← Nat.count_eq_card_filter_range]
  simpa only [fastCount,trialPrime_iff] using bound

end HarmonicIntervals
