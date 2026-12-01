import UniformDenominator

namespace HarmonicIntervals
open Finset

private theorem divisor_distrib {t a b : ℕ} (ht : 0<t) (ha : 0<a) (hb : 0<b) :
    t.gcd (a.lcm b) = (t.gcd a).lcm (t.gcd b) := by
  have ga := Nat.gcd_pos_of_pos_left a ht
  have gb := Nat.gcd_pos_of_pos_left b ht
  have lab := Nat.lcm_pos_iff.mpr ⟨ha,hb⟩
  apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left _ ht).ne' (Nat.lcm_pos_iff.mpr ⟨ga,gb⟩).ne'
  rw [Nat.factorization_gcd ht.ne' lab.ne',Nat.factorization_lcm ha.ne' hb.ne',
    Nat.factorization_lcm ga.ne' gb.ne',Nat.factorization_gcd ht.ne' ha.ne',Nat.factorization_gcd ht.ne' hb.ne']
  ext p
  simp only [Finsupp.inf_apply,Finsupp.sup_apply]
  omega

private theorem retain {t M d a b : ℕ} (ht : 0<t) (ap : 0<a) (bp : 0<b)
    (div : d∣a.lcm b) (left : t.gcd a∣M) (right : t.gcd b∣M) : t.gcd d∣M := by
  have h : t.gcd d ∣ t.gcd (a.lcm b) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans div)
  rw [divisor_distrib ht ap bp] at h
  exact h.trans (Nat.lcm_dvd left right)

private theorem sum_retains (s : Finset ℕ) (f : ℕ→ℚ) {t M : ℕ} (ht : 0<t)
    (each : ∀ j∈s, t.gcd (f j).den ∣ M) : t.gcd (∑ j∈s, f j).den ∣ M := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s out ih =>
    rw [sum_insert out]
    apply retain ht (f j).den_pos _ (Rat.add_den_dvd_lcm _ _)
      (each j (mem_insert_self _ _)) (ih (fun x hx => each x (mem_insert_of_mem hx)))
    exact Rat.den_pos _

private theorem common_dvd_gap {c i j K : ℕ} (ij : i≠j) (li : i≤K) (lj : j≤K) :
    (c+i).gcd (c+j) ∣ Nat.lcmUpto K := by
  let g := (c+i).gcd (c+j)
  have d1 : g∣c+i := Nat.gcd_dvd_left _ _
  have d2 : g∣c+j := Nat.gcd_dvd_right _ _
  have carries (m : ℕ) (hp : 0 < m) (bound : m≤K) : m∣Nat.lcmUpto K :=
    Finset.dvd_lcm (show m∈Icc 1 K from mem_Icc.mpr ⟨hp,bound⟩)
  rcases lt_or_gt_of_ne ij with lt|gt
  · have gdiv := Nat.dvd_sub d2 d1
    rw [show c+j-(c+i)=j-i by omega] at gdiv
    exact gdiv.trans (carries _ (by omega) (by omega))
  · have gdiv := Nat.dvd_sub d1 d2
    rw [show c+i-(c+j)=i-j by omega] at gdiv
    exact gdiv.trans (carries _ (by omega) (by omega))

/-- A prime power in a term survives in the denominator of the sum
whenever it is too large to occur in two different terms. -/
theorem term_dvd_recovered_lcm {c K i : ℕ} (hc : 0<c) (hi : i≤K) :
    c+i ∣ (window c (K+1)).den.lcm (Nat.lcmUpto K) := by
  let t := c+i
  let M := (window c (K+1)).den.lcm (Nat.lcmUpto K)
  let f (j : ℕ) : ℚ := ((c+j:ℕ):ℚ)⁻¹
  let s := (range (K+1)).erase i
  have tp : 0<t := by dsimp [t]; omega
  have mem : i∈range (K+1) := mem_range.mpr (by omega)
  have eq : f i = window c (K+1) - ∑ j∈s, f j := by
    rw [window_sum,← add_sum_erase _ _ mem]
    change f i = f i + (∑ j∈s,f j) - ∑ j∈s,f j
    ring
  have dsum : t.gcd (∑ j∈s,f j).den ∣ M := by
    apply sum_retains s f tp
    intro j hj
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    have le := mem_range.mp m
    have den : (f j).den=c+j := Rat.inv_natCast_den_of_pos (by omega)
    rw [den]
    exact (common_dvd_gap ne.symm hi (by omega)).trans (Nat.dvd_lcm_right _ _)
  have earlier : t.gcd (window c (K+1)).den ∣ M :=
    (Nat.gcd_dvd_right _ _).trans (Nat.dvd_lcm_left _ _)
  have total := retain tp (window c (K+1)).den_pos (∑ j∈s,f j).den_pos
    (Rat.sub_den_dvd_lcm _ _) earlier dsum
  rw [←eq, show (f i).den=t from Rat.inv_natCast_den_of_pos tp,Nat.gcd_self] at total
  exact total

theorem product_dvd_recovered_lcm {c K : ℕ} (hc : 0<c) :
    rawDen c (K+1) ∣ K.factorial * ((window c (K+1)).den.lcm (Nat.lcmUpto K)) :=
  multiple_product K c _ (fun _ hi => term_dvd_recovered_lcm hc hi)

end HarmonicIntervals
#print axioms HarmonicIntervals.product_dvd_recovered_lcm
