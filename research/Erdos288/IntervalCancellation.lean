import LcmRecovery

namespace HarmonicIntervals
open Finset

def termsLcm (c k : ℕ) := (range k).lcm (fun i => c+i)

private theorem common_for_sum (s : Finset ℕ) (f : ℕ→ℚ) {M : ℕ}
    (h : ∀ i∈s, (f i).den∣M) : (∑ i∈s,f i).den∣M := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s out ih =>
    rw [sum_insert out]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (h i (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj))))

theorem reduced_dvd_terms_lcm {c k : ℕ} (hc : 0<c) :
    (window c k).den ∣ termsLcm c k := by
  rw [window_sum]
  apply common_for_sum
  intro i hi
  rw [Rat.inv_natCast_den_of_pos (by omega)]
  exact Finset.dvd_lcm hi

theorem lcm_recovery {c K S : ℕ} (hc : 0<c) (small : Nat.lcmUpto K ∣ S) :
    (termsLcm c (K+1)).lcm S = (window c (K+1)).den.lcm S := by
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd _ (Nat.dvd_lcm_right _ _)
    apply Finset.lcm_dvd
    intro i hi
    have low := mem_range.mp hi
    exact (term_dvd_recovered_lcm hc (show i≤K by omega)).trans (Nat.lcm_dvd_lcm_of_dvd_right _ small)
  · exact Nat.lcm_dvd_lcm_of_dvd_left _ (reduced_dvd_terms_lcm hc)

private theorem same_den {q r : ℚ} {n : ℤ} (hit : q+r=n) : q.den=r.den := by
  have eq : q = (n:ℚ)-r := by linarith
  rw [eq,sub_eq_add_neg,add_comm,Rat.add_intCast_den,Rat.den_neg_eq_den]

/-- Two intervals whose harmonic sums add to an integer have the same
LCM after adjoining the small prime powers of both lengths. -/
theorem same_augmented_lcm {a c U V S : ℕ} {n : ℤ} (ha : 0<a) (hc : 0<c)
    (u : Nat.lcmUpto U∣S) (v : Nat.lcmUpto V∣S)
    (hit : window a (U+1) + window c (V+1) = n) :
    (termsLcm a (U+1)).lcm S = (termsLcm c (V+1)).lcm S := by
  rw [lcm_recovery ha u,lcm_recovery hc v,same_den hit]

/-- The earlier harmonic sum and the later length bound the later start
even when neither endpoint is bounded in advance. -/
theorem partner_start_bound {a c u K : ℕ} {n : ℤ} (hc : 0<c)
    (hit : window a u + window c (K+1) = n) :
    c^(K+1) ≤ K.factorial * ((window a u).den.lcm (Nat.lcmUpto K)) := by
  rw [same_den hit]
  have pos := Nat.mul_pos (Nat.factorial_pos K)
    (Nat.lcm_pos_iff.mpr ⟨(window c (K+1)).den_pos,Nat.lcmUpto_pos K⟩)
  apply (show c^(K+1) ≤ rawDen c (K+1) from ?_).trans (Nat.le_of_dvd pos (product_dvd_recovered_lcm hc))
  unfold rawDen
  calc
    c^(K+1) = ∏ _i∈range (K+1), c := by simp
    _ ≤ _ := prod_le_prod' (fun i _ => Nat.le_add_right c i)

end HarmonicIntervals
#print axioms HarmonicIntervals.same_augmented_lcm
#print axioms HarmonicIntervals.partner_start_bound
