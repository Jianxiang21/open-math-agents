import OMAReductions.R_mo_506044_R2

/-!
# McKay's problem on the smaller of two complementary slices

The incidence vector of the k-sets avoiding a given pair is itself a
pair-score vector. Superposition transports every competing signed weighting
to the complementary slice. A single exceptional pair (or fewer vertices at
the boundary) supplies an explicit normalized two-class optimizer there.

The first step asks for a quartic inequality in the single-edge region.
The second isolates finite cases with orbit Gram certificates. The last
step is the central range. In both latter steps the upper bound only needs
to be proved on the smaller slice. Attainment requires two explicit witnesses.
-/

open Finset
open OMA.S_mo_506044
namespace OMA.R_mo_506044_R2_H1_R1

lemma avoid_score {v k : ℕ} {A T : Finset (Fin v)} (ha : A.card ≤ 2) (ht : T.card = k)
    (hk : 2 ≤ k) :
    (∑ f ∈ T.powersetCard 2, twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ)) f) =
      if A ⊆ Tᶜ then (k.choose 2:ℝ) else 0 := by
  classical
  have count (X : Finset (Fin v)) :
      (∑ f ∈ X.powersetCard 2, if f ⊆ A then (1:ℝ) else 0) =
        ((A ∩ X).card.choose 2 : ℝ) := by
    rw [sum_boole, show ((X.powersetCard 2).filter (· ⊆ A)) = (A ∩ X).powersetCard 2 by
      ext f; simp [subset_inter_iff]; tauto, card_powersetCard]
  have inc (f : Finset (Fin v)) :
      (∑ i ∈ A, if ({i} : Finset _) ⊆ f then (1:ℝ) else 0) = ((A ∩ f).card:ℝ) := by
    simp
  have lin : (∑ f ∈ T.powersetCard 2, ((A ∩ f).card:ℝ)) =
      ((A ∩ T).card:ℝ) * (k-1:ℝ) := by
    simp_rw [← inc]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : ({i} : Finset _) ⊆ T
    · rw [sum_boole, card_filter_powersetCard_subset _ _ _ hi (by simp), ht, if_pos hi]
      simp [Nat.cast_sub (by omega : 1 ≤ k)]
    · rw [if_neg hi, zero_mul]
      exact sum_eq_zero fun f hf => if_neg (fun h => hi (h.trans (mem_powersetCard.mp hf).1))
  have one (f : Finset (Fin v)) (hf : f ∈ T.powersetCard 2) :
      twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ)) f =
      1 - (k:ℝ)/2 * ((A ∩ f).card:ℝ) + (k.choose 2:ℝ) * (if f ⊆ A then 1 else 0) := by
    have fc := (mem_powersetCard.mp hf).2
    have df : Disjoint f Aᶜ ↔ f ⊆ A := by rw [← subset_compl_iff_disjoint_right, compl_compl]
    have zf : f ⊆ Aᶜ ↔ (A ∩ f).card = 0 := by
      rw [subset_compl_iff_disjoint_left, disjoint_iff_inter_eq_empty, card_eq_zero]
    unfold twoClass
    simp only [zf, df]
    by_cases h : f ⊆ A
    · rw [inter_eq_right.mpr h, fc]; simp only [if_pos h]
      norm_num
    · have hl := card_le_card (inter_subset_right : A ∩ f ⊆ f)
      have ne : (A ∩ f).card ≠ 2 := fun he => h (by
        have eq := eq_of_subset_of_card_le (inter_subset_right : A ∩ f ⊆ f) (by omega)
        rw [← eq]; exact inter_subset_left)
      simp only [if_neg h]
      have : (A ∩ f).card = 0 ∨ (A ∩ f).card = 1 := by omega
      rcases this with h0|h1 <;> simp [*]
  rw [sum_congr rfl one, sum_add_distrib, sum_sub_distrib, ← mul_sum, lin, ← mul_sum, count,
    sum_const, card_powersetCard, ht, nsmul_eq_mul, mul_one]
  have hl := (card_le_card (inter_subset_left : A ∩ T ⊆ A)).trans ha
  simp only [subset_compl_iff_disjoint_right, disjoint_iff_inter_eq_empty, ← card_eq_zero]
  interval_cases h : (A ∩ T).card <;> norm_num [Nat.cast_choose_two] <;> ring

lemma complement_bound {v k : ℕ} {c : ℝ} (hk : 2 ≤ k) (hv : k ≤ v)
    (small : c ∈ admissible v k) : c ∈ admissible v (v-k) := by
  classical
  intro w
  let M : ℝ := k.choose 2
  have mp : 0 < M := by dsimp [M]; exact_mod_cast Nat.choose_pos hk
  let E := (univ : Finset (Fin v)).powersetCard 2
  let u := fun f => ∑ e ∈ E, w e * twoClass eᶜ (1-(k:ℝ)/2) (1-k+M) f
  have lift (j : ℕ) : moment k j u = M^j * moment (v-k) j w := by
    unfold moment
    rw [mul_sum]
    refine sum_bij' (fun t _ => tᶜ) (fun t _ => tᶜ) ?_ ?_ (by simp) (by simp) ?_
    · intro t ht; simp [card_compl, (mem_powersetCard.mp ht).2]
    · intro t ht; simp [card_compl, (mem_powersetCard.mp ht).2, Nat.sub_sub_self hv]
    intro t ht
    rw [← mul_pow]
    congr 1
    dsimp [u]
    rw [sum_comm]
    have sub : (E.filter (· ⊆ tᶜ)) = tᶜ.powersetCard 2 := by
      ext e; simp [E, and_comm]
    calc
      _ = ∑ e ∈ E, if e ⊆ tᶜ then M * w e else 0 := by
        refine sum_congr rfl fun e he => ?_
        rw [← mul_sum, avoid_score (mem_powersetCard.mp he).2.le (mem_powersetCard.mp ht).2 hk]
        split <;> simp [M,mul_comm]
      _ = _ := by rw [← sum_filter, sub, mul_sum]
  have bound := small u
  rw [lift 2, lift 4] at bound
  apply le_of_mul_le_mul_left _ (show 0 < M^4 by positivity)
  exact bound.trans_eq (by ring)

lemma avoided_moment {v k : ℕ} (A : Finset (Fin v)) (ha : A.card ≤ 2)
    (hk : 2 ≤ k) (j : ℕ) (hj : j ≠ 0) :
    moment k j (twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ))) =
    ((v-A.card).choose k : ℝ) * (k.choose 2:ℝ)^j := by
  classical
  have eq : ((univ : Finset (Fin v)).powersetCard k).filter (fun t => A ⊆ tᶜ) =
      Aᶜ.powersetCard k := by
    ext t
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and,
      subset_compl_iff_disjoint_right, disjoint_comm (a := A), and_comm]
  unfold moment
  calc
    _ = ∑ t ∈ (univ : Finset (Fin v)).powersetCard k,
        if A ⊆ tᶜ then (k.choose 2:ℝ)^j else 0 := by
      refine sum_congr rfl fun t ht => ?_
      rw [avoid_score ha (mem_powersetCard.mp ht).2 hk]
      split <;> simp [hj]
    _ = _ := by rw [← sum_filter, eq, sum_const, card_powersetCard, card_compl,
                      Fintype.card_fin, nsmul_eq_mul]

lemma unit_bound (v k : ℕ) : (1:ℝ) ∈ admissible v k := by
  intro w
  unfold moment
  rw [one_mul]
  simp_rw [show ∀ x : ℝ, x^4 = (x^2)^2 by intro x; ring]
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _

lemma achieve {v k : ℕ} {c : ℝ} (hc : c ∈ admissible v k)
    {w : Finset (Fin v) → ℝ} (hp : 0 < moment k 2 w)
    (he : c * moment k 2 w ^ 2 ≤ moment k 4 w) :
    IsLeast (admissible v k) (moment k 4 w / moment k 2 w ^ 2) := by
  have hp' := sq_pos_of_pos hp
  have eq := (div_eq_iff hp'.ne').mpr (le_antisymm (hc w) he)
  refine ⟨eq.symm ▸ hc, fun d hd => ?_⟩
  exact (div_le_iff₀ hp').mpr (hd w)

lemma avoid_optimum {v k t : ℕ} (hk : 2 ≤ k) (ht : t ≤ 2) (hv : k+t ≤ v)
    (bound : (1/((v-t).choose k : ℝ)) ∈ admissible v k) :
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2) := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := t)
    (by simpa using show t ≤ v by omega)
  have sp : 0 < ((v-t).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ v-t)
  have mp : 0 < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have pos : 0 < moment k 2 (twoClass Aᶜ (1-(k:ℝ)/2) (1-k+(k.choose 2:ℝ))) := by
    rw [avoided_moment A (ha.le.trans ht) hk 2 (by decide),ha]; positivity
  refine ⟨_,_,_,pos,achieve bound pos ?_⟩
  rw [avoided_moment A (ha.le.trans ht) hk 2 (by decide),avoided_moment A (ha.le.trans ht) hk 4 (by decide),ha]
  apply le_of_eq
  field_simp

/-- The uniform single-edge inequality. The cutoff is quadratic in the slice size. -/
def H1 : Prop := ∀ v r : ℕ, 3 ≤ r → 2*r ≤ v →
    ((r = 3 ∧ 13 ≤ v) ∨ (4 ≤ r ∧ 2*r^2+1 ≤ v+3*r)) →
    ∀ w : Finset (Fin v) → ℝ,
      ((v-2).choose (r-2) : ℝ) * moment r 4 w ≤ moment r 2 w ^ 2

/-- Finite orbit certificates. The split has a distinguished triple.
Only the small slice needs an upper bound. -/
def H2 : Prop := ∀ v r : ℕ, 3 ≤ r → 2*r ≤ v →
    ((r = 3 ∧ v ≤ 12) ∨ (r = 4 ∧ 13 ≤ v ∧ v ≤ 20) ∨ (r = 5 ∧ 19 ≤ v ∧ v ≤ 20)) →
    ∃ c : ℝ, c ∈ admissible v r ∧
    ∀ j ∈ ({r,v-r} : Finset ℕ), ∃ (A : Finset (Fin v)) (a b : ℝ),
      (A.card = 3 ∨ A.card = v-3) ∧ 0 < moment j 2 (twoClass A a b) ∧
      c * moment j 2 (twoClass A a b)^2 ≤ moment j 4 (twoClass A a b)

/-- The unresolved central slices. There are only finitely many v for each r. -/
def H3 : Prop := ∀ v r : ℕ, 4 ≤ r → 2*r ≤ v → v+3*r < 2*r^2+1 →
    (r = 4 → v ≤ 12) → (r = 5 → v < 19 ∨ 20 < v) →
    ∃ c : ℝ, c ∈ admissible v r ∧
    ∀ j ∈ ({r,v-r} : Finset ℕ), ∃ (A : Finset (Fin v)) (a b : ℝ),
      0 < moment j 2 (twoClass A a b) ∧
      c * moment j 2 (twoClass A a b)^2 ≤ moment j 4 (twoClass A a b)

theorem main : H1 → H2 → H3 → OMA.R_mo_506044_R2.H1 := by
  intro tail finite middle v k hk hv _
  by_cases edge : v-k ≤ 2
  · apply avoid_optimum hk edge (by omega)
    rw [Nat.sub_sub_self hv, Nat.choose_self, Nat.cast_one, div_one]
    exact unit_bound v k
  let r := min k (v-k)
  have hr : 2 ≤ r := by dsimp [r]; omega
  have half : 2*r ≤ v := by dsimp [r]; omega
  have side : k = r ∨ k = v-r := by dsimp [r]; omega
  have transfer (c : ℝ) (hc : c ∈ admissible v r) : c ∈ admissible v k := by
    rcases side with h|h
    · rw [h]; exact hc
    · rw [h]; exact complement_bound hr (by omega) hc
  by_cases large : r = 2 ∨ (r = 3 ∧ 13 ≤ v) ∨ (4 ≤ r ∧ 2*r^2+1 ≤ v+3*r)
  · have sp : 0 < ((v-2).choose (r-2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : r-2 ≤ v-2)
    have bound : (1/((v-2).choose (r-2) : ℝ)) ∈ admissible v r := by
      rcases large with h|h
      · rw [h, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, div_one]
        exact unit_bound v 2
      intro w
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ sp, mul_comm]
      exact tail v r (by omega) half h w
    have final := transfer _ bound
    rcases side with eq|eq
    · obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := 2)
        (by simpa using hk.trans hv)
      have moments (j : ℕ) (hj : j ≠ 0) : moment k j (twoClass A 0 0) =
          ((v-2).choose (r-2) : ℝ) := by
        rw [OMA.R_mo_506044_R2.single_moment A ha hk j hj,eq]
      have pos : 0 < moment k 2 (twoClass A 0 0) := by rw [moments 2 (by decide)]; exact sp
      refine ⟨A,0,0,pos,achieve final pos ?_⟩
      rw [moments 2 (by decide),moments 4 (by decide)]
      apply le_of_eq
      field_simp
    · apply avoid_optimum hk (le_refl 2) (by omega)
      rw [← Nat.choose_symm (by omega : k ≤ v-2),show v-2-k = r-2 by omega]
      exact final
  have hr3 : 3 ≤ r := by omega
  have kk : k ∈ ({r,v-r} : Finset ℕ) := by simpa using side
  by_cases small : (r = 3 ∧ v ≤ 12) ∨ (r = 4 ∧ 13 ≤ v ∧ v ≤ 20) ∨
      (r = 5 ∧ 19 ≤ v ∧ v ≤ 20)
  · obtain ⟨c,hc,witness⟩ := finite v r hr3 half small
    obtain ⟨A,a,b,_,hp,he⟩ := witness k kk
    exact ⟨A,a,b,hp,achieve (transfer c hc) hp he⟩
  have r4 : r = 4 → v ≤ 12 := by
    intro h
    have : 2*r^2+1 = 33 := by rw [h]; decide
    omega
  obtain ⟨c,hc,witness⟩ := middle v r (by omega) half (by omega) r4 (by omega)
  obtain ⟨A,a,b,hp,he⟩ := witness k kk
  exact ⟨A,a,b,hp,achieve (transfer c hc) hp he⟩

end OMA.R_mo_506044_R2_H1_R1
