import BandTools

namespace HarmonicIntervals
open Finset

def wheel (h : ℕ) := 46 + 8*((h-210)/30+1)

theorem wheel_count {L h : ℕ} (base : 210≤h) (le : L≤h) : pc L ≤ wheel h := by
  have mono : pc L ≤ pc h := by
    apply card_le_card
    exact filter_subset_filter _ (range_mono (by omega))
  apply mono.trans
  unfold pc wheel
  rw [← Nat.count_eq_card_filter_range]
  have b := Nat.primeCounting'_add_le (a:=30) (k:=211) (by decide) (by decide) (h-210)
  have init : Nat.primeCounting' 211 = 46 := by decide +kernel
  have step : Nat.totient 30 = 8 := by decide +kernel
  rw [init,step,show 211+(h-210)=h+1 by omega] at b
  exact b

def fastRejects (l h C : ℕ) : Prop :=
  wheel h ≤ l ∧ h.factorial*3^(wheel h)*2^(5*h) < 2^(wheel h)*C^(l-wheel h)

instance (l h C : ℕ) : Decidable (fastRejects l h C) := by unfold fastRejects; infer_instance

theorem eliminate_fast {a b c d n l h C : ℕ} (sol : separated a b c d n) (short : b-a≤d-c)
    (lo : l ≤ d-c+1) (hi : d-c+1 ≤ h) (large : 5 ≤ d-c+1) (cmin : C≤c)
    (wheel_min : 210 ≤ h) (test : fastRejects l h C) : False := by
  let L := d-c+1
  let s := wheel h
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
  change h.factorial*3^s*2^(5*h) < 2^s*C^(l-s) at fail
  have low := Nat.pow_sub_le_descFactorial d L
  rw [dl,Nat.descFactorial_eq_factorial_mul_choose] at low
  have sharp := (choose_le_sharp dpos Ld rough).trans (Nat.mul_le_mul_left _ (two_binomial_bound L))
  have count : pc L ≤ s := by
    exact wheel_count wheel_min hi
  have bin : d.choose L ≤ d^s * 2^(5*h) :=
    sharp.trans (Nat.mul_le_mul (Nat.pow_le_pow_right dpos count)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have start : c^l ≤ h.factorial * (d^s * 2^(5*h)) :=
    (Nat.pow_le_pow_right Cpos lo).trans (low.trans (Nat.mul_le_mul (Nat.factorial_le hi) bin))
  have upper : (2^s*c^(l-s))*c^s ≤ (h.factorial*3^s*2^(5*h))*c^s := by
    calc
      (2^s*c^(l-s))*c^s = 2^s*c^l := by rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel sl]
      _ ≤ 2^s*(h.factorial*(d^s*2^(5*h))) := Nat.mul_le_mul_left _ start
      _ = h.factorial*(2*d)^s*2^(5*h) := by rw [mul_pow]; ring
      _ ≤ h.factorial*(3*c)^s*2^(5*h) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dbl _))
      _ = _ := by rw [mul_pow]; ring
  have stripped := Nat.le_of_mul_le_mul_right upper (pow_pos Cpos _)
  exact (not_lt_of_ge ((Nat.mul_le_mul_left (2^s) (Nat.pow_le_pow_left cmin _)).trans stripped)) fail

end HarmonicIntervals
