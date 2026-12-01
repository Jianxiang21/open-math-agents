import Dyadic
import Length8

/-! Connect the finite search to the positive-integer interval formulation
of Erdős 288. The change of index set uses the same embedding as LB2's
previously merged Erdős 288 R1.H1 proof (#75601). -/
namespace HarmonicIntervals

def lengthPN (A : ℕ+ × ℕ+) : ℕ := A.2.val + 1 - A.1.val

def isSolution (I : Fin 2 → ℕ+ × ℕ+) : Prop :=
  ∀ j, (I j).1 ≤ (I j).2 ∧ ∃ n : ℕ+,
    (∑ j : Fin 2, ∑ t ∈ Set.Icc (I j).1 (I j).2, (t⁻¹ : ℚ)) = n

def listed (a u c v : ℕ) : Prop :=
  known a u c v = true ∨ known c v a u = true

private theorem positive_sum_window (a b : ℕ+) (valid : a ≤ b) :
    ∑ x ∈ (Set.Icc a b).toFinset, ((x:ℕ):ℚ)⁻¹ = window a.val (lengthPN (a,b)) := by
  have le : a.val ≤ b.val := valid
  have apos := a.property
  have pos : 0 < lengthPN (a,b) := by unfold lengthPN; simp; omega
  rw [window_Icc pos]
  have endpoint : a.val+lengthPN (a,b)-1=b.val := by unfold lengthPN; simp; omega
  rw [endpoint]
  have same : (Set.Icc a b).toFinset = Finset.Icc a b := by ext; simp
  have embed : (Finset.Icc a b).map ⟨PNat.val,PNat.coe_injective⟩ =
      Finset.Icc (a:ℕ) (b:ℕ) := PNat.map_subtype_embedding_Icc a b
  rw [same,← embed,Finset.sum_map]
  rfl

theorem solution_windows {I : Fin 2 → ℕ+ × ℕ+} (sol : isSolution I) :
    ∃ n : ℕ, 0<n ∧ window (I 0).1.val (lengthPN (I 0)) +
      window (I 1).1.val (lengthPN (I 1)) = n := by
  obtain ⟨nn,eq⟩ := (sol 0).2
  rw [Fin.sum_univ_two] at eq
  refine ⟨nn.val,nn.property,?_⟩
  simpa only [← positive_sum_window _ _ (sol 0).1,← positive_sum_window _ _ (sol 1).1] using eq

/-- Any solution outside the seven listed forms has a multiple of 2^e in
each interval once the list has been checked through all lengths below 2^e. -/
theorem endpoint_dyadic {I : Fin 2 → ℕ+ × ℕ+} (sol : isSolution I) (e : ℕ)
    (checked : ∀ a u c v n : ℕ, 0<a → a≤c → 0<u → 0<v → 0<n →
      u < 2^e → v < 2^e → window a u + window c v = n → known a u c v) :
    listed (I 0).1.val (lengthPN (I 0)) (I 1).1.val (lengthPN (I 1)) ∨
      (meets (I 0).1.val (lengthPN (I 0)) (2^e) ∧ meets (I 1).1.val (lengthPN (I 1)) (2^e)) := by
  obtain ⟨n,np,hit⟩ := solution_windows sol
  have lenpos (j : Fin 2) : 0 < lengthPN (I j) := by
    have h : (I j).1.val ≤ (I j).2.val := (sol j).1
    unfold lengthPN
    omega
  have zero := (I 0).1.property
  have one := (I 1).1.property
  rcases le_total (I 0).1.val (I 1).1.val with fwd | back
  · rcases classification_or_both_meet zero fwd (lenpos 0) (lenpos 1) hit
      (fun h k => checked _ _ _ _ _ zero fwd (lenpos 0) (lenpos 1) np h k hit) with known | both
    · exact Or.inl (Or.inl known)
    · exact Or.inr both
  · rw [add_comm] at hit
    rcases classification_or_both_meet one back (lenpos 1) (lenpos 0) hit
      (fun h k => checked _ _ _ _ _ one back (lenpos 1) (lenpos 0) np h k hit) with known | both
    · exact Or.inl (Or.inr known)
    · exact Or.inr both.symm

theorem listed_or_both_contain_eight {I : Fin 2 → ℕ+ × ℕ+} (sol : isSolution I) :
    listed (I 0).1.val (lengthPN (I 0)) (I 1).1.val (lengthPN (I 1)) ∨
      (meets (I 0).1.val (lengthPN (I 0)) 8 ∧ meets (I 1).1.val (lengthPN (I 1)) 8) := by
  apply endpoint_dyadic sol 3
  intro a u c v n ha ac hu hv hn h1 h2 hit
  exact classify_length_8 ha ac hu hv hn (by omega) (by omega) hit

end HarmonicIntervals
#print axioms HarmonicIntervals.listed_or_both_contain_eight
