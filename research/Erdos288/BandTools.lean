import ShortLower

namespace HarmonicIntervals
open Finset Erdos288.NL5

def pc (k : ℕ) := ((range (k+1)).filter Nat.Prime).card

def roughProduct (l h : ℕ) := ∏ q ∈ (Ioc l (3*h)).filter Nat.Prime, q

theorem choose_le_band {d L l h : ℕ} (hd : 0<d) (hLd : L ≤ d) (lL : l≤L) (Lh : L≤h)
    (hrough : ∀ q, q.Prime → L<q → q ∣ d.choose L → q ≤ 3*L ∧ ¬q^2 ∣ d.choose L) :
    d.choose L ≤ d^(pc h) * roughProduct l h := by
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
      _ ≤ d ^ pc h := by
          apply Nat.pow_le_pow_right hd
          apply Finset.card_le_card
          intro q hq
          change q ∈ (range (h+1)).filter Nat.Prime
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


      _ ≤ _ := by
          unfold roughProduct
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro q hq
            obtain ⟨mem,above⟩ := Finset.mem_filter.mp hq
            have prime := Nat.prime_of_mem_primeFactors mem
            have hb := (hrough q prime (by omega) (Nat.dvd_of_mem_primeFactors mem)).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,prime⟩
          · intro q hq _
            exact (Finset.mem_filter.mp hq).2.one_le

def rejects (l h C : ℕ) : Prop :=
  pc h ≤ l ∧ h.factorial*3^(pc h)*roughProduct l h < 2^(pc h)*C^(l-pc h)

instance (l h C : ℕ) : Decidable (rejects l h C) := by unfold rejects; infer_instance

/-- One finite arithmetic certificate rules out a whole range of lengths
and all starts above C. The right endpoint has no separate cutoff. -/
theorem eliminate_band {a b c d n l h C : ℕ} (sol : separated a b c d n) (short : b-a≤d-c)
    (lo : l ≤ d-c+1) (hi : d-c+1 ≤ h) (large : 5 ≤ d-c+1) (cmin : C≤c)
    (test : rejects l h C) : False := by
  let L := d-c+1
  let s := pc h
  have ds := sol.2.2.2.1
  obtain ⟨lc,cs,_,rough⟩ := short_structure sol short
  change L<c at lc
  change (L-1)^2≤c at cs
  change l≤L at lo
  change L≤h at hi
  change 5≤L at large
  have dl : d+1-L=c := by dsimp [L]; omega
  have Ld : L≤d := by omega
  have dc : d=c+(L-1) := by dsimp [L]; omega
  have dbl : 2*d ≤ 3*c := by
    have sub : L-1+1=L := by omega
    nlinarith only [cs,dc,sub,large,Nat.zero_le ((L-1)-2),Nat.sub_add_cancel (by omega : 2 ≤ L-1),
      sq_nonneg ((L-1:ℕ)-2)]
  have Cpos : 0<c := by omega
  have dpos : 0<d := by omega
  obtain ⟨sl,fail⟩ := test
  change s≤l at sl
  change h.factorial*3^s*roughProduct l h < 2^s*C^(l-s) at fail
  have low := Nat.pow_sub_le_descFactorial d L
  rw [dl,Nat.descFactorial_eq_factorial_mul_choose] at low
  have start : c^l ≤ h.factorial * (d^s * roughProduct l h) :=
    (Nat.pow_le_pow_right Cpos lo).trans (low.trans
      (Nat.mul_le_mul (Nat.factorial_le hi) (choose_le_band dpos Ld lo hi rough)))
  have upper : (2^s*c^(l-s))*c^s ≤ (h.factorial*3^s*roughProduct l h)*c^s := by
    calc
      (2^s*c^(l-s))*c^s = 2^s*c^l := by rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel sl]
      _ ≤ 2^s*(h.factorial*(d^s*roughProduct l h)) := Nat.mul_le_mul_left _ start
      _ = h.factorial*(2*d)^s*roughProduct l h := by rw [mul_pow]; ring
      _ ≤ h.factorial*(3*c)^s*roughProduct l h := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dbl _))
      _ = _ := by rw [mul_pow]; ring
  have stripped := Nat.le_of_mul_le_mul_right upper (pow_pos Cpos _)
  exact (not_lt_of_ge ((Nat.mul_le_mul_left (2^s) (Nat.pow_le_pow_left cmin _)).trans stripped)) fail

end HarmonicIntervals
#print axioms HarmonicIntervals.eliminate_band
