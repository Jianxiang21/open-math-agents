import DenominatorGrowth

namespace HarmonicIntervals
open Finset

private theorem descending (k : ℕ) : (∏ j∈range k, (k-j)) = k.factorial := by
  rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]

theorem last_weight (k : ℕ) : (offsetWeight (k+1) k).natAbs = k.factorial := by
  unfold offsetWeight
  have eq : (range (k+1)).erase k = range k := by
    ext j
    simp only [mem_erase,mem_range]
    omega
  rw [eq]
  change Int.natAbsHom (∏ j∈range k, ((j:ℤ)-k)) = k.factorial
  rw [map_prod,← descending]
  apply prod_congr rfl
  intro j hj
  exact Int.natAbs_natCast_sub_natCast_of_le (mem_range.mp hj).le

theorem earlier_weight {i k : ℕ} (hi : i∈range k) :
    (offsetWeight (k+1) i).natAbs = (offsetWeight k i).natAbs * (k-i) := by
  have ik := mem_range.mp hi
  have e : (range (k+1)).erase i = insert k ((range k).erase i) := by
    ext j
    simp only [mem_erase,mem_range,mem_insert]
    omega
  have nk : k∉(range k).erase i := by simp
  rw [offsetWeight,e,prod_insert nk,Int.natAbs_mul,Int.natAbs_natCast_sub_natCast_of_ge ik.le,mul_comm]
  rfl

theorem discriminant_factorials (k : ℕ) :
    offsetDiscriminant k = (∏ i∈range k, i.factorial)^2 := by
  induction k with
  | zero => simp [offsetDiscriminant]
  | succ k ih =>
    have step : offsetDiscriminant (k+1) = offsetDiscriminant k * k.factorial^2 := by
      unfold offsetDiscriminant
      rw [prod_range_succ,last_weight]
      have e : (∏ i∈range k, (offsetWeight (k+1) i).natAbs) =
          ∏ i∈range k, ((offsetWeight k i).natAbs*(k-i)) := prod_congr rfl (fun _ hi => earlier_weight hi)
      rw [e,prod_mul_distrib,descending]
      ring
    rw [step,ih,prod_range_succ,mul_pow]

/-- A fixed-length harmonic interval that starts further out must have a
large reduced denominator. The constant is independent of the starting point. -/
theorem power_le_reduced_den {c k : ℕ} (hc : 0<c) :
    c^k ≤ (∏ i∈range k, i.factorial)^2 * (window c k).den := by
  have positive : 0 < (∏ i∈range k, i.factorial)^2 * (window c k).den :=
    Nat.mul_pos (pow_pos (prod_pos (fun i _ => Nat.factorial_pos i)) _) (window c k).den_pos
  have div := product_dvd_reduced_den (k:=k) hc
  rw [discriminant_factorials] at div
  apply (show c^k ≤ rawDen c k from ?_).trans (Nat.le_of_dvd positive div)
  unfold rawDen
  calc
    c^k = ∏ _i∈range k, c := by simp
    _ ≤ _ := prod_le_prod' (fun i _ => Nat.le_add_right c i)

end HarmonicIntervals
#print axioms HarmonicIntervals.power_le_reduced_den
