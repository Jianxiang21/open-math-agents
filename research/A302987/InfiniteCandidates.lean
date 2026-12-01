import Periods
import PrimitiveDivisors
import PrimePowerPeriods

/-! Every good half modulus can be enlarged by a previously absent prime.
Thus the original divisibility, even with a squarefree half modulus, has
arbitrarily large solutions before imposing primality of 2m−3. -/
namespace OrdowskiPrimes

theorem extend_good_with_order {m : ℕ} (good : GoodHalf m) :
    ∃ q : ℕ, q.Prime ∧ m<q ∧ GoodHalf (m*q) ∧
      period (m*q) = m-2 ∧ q ≡ 1 [MOD m-2] := by
  obtain ⟨large,odd,md⟩ := good
  let e := 2*(m-2)
  let N := 2*e
  have npos : 0<N := by dsimp [N,e]; omega
  have four : 4 ∣ N := by dsimp [N,e]; exact ⟨m-2,by ring⟩
  obtain ⟨q,qp,oq⟩ := primitive_three npos four
  let _ : Fact q.Prime := ⟨qp⟩
  have nz : (3:ZMod q) ≠ 0 := by
    intro zero
    rw [zero,orderOf_zero] at oq
    omega
  have qone := ZMod.orderOf_dvd_card_sub_one nz
  rw [oq] at qone
  have nle := Nat.le_of_dvd (by have := qp.two_le; omega : 0<q-1) qone
  have mq : m<q := by dsimp [N,e] at nle; omega
  have co := (qp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) mq)).symm
  have qo := qp.odd_of_ne_two (by omega)
  have qmod : q ≡ 1 [MOD N] := ((Nat.modEq_iff_dvd' qp.one_le).mpr qone).symm
  have congr : 2*(m*q-2) ≡ e [MOD N] := by
    have red := qmod.mul_left (2*m)
    have bigmq := (Nat.le_mul_of_pos_right m qp.pos)
    have ee : 2*(m*q-2)+4=2*m*q := by nlinarith only [bigmq,large,Nat.sub_add_cancel (by omega : 2 ≤ m*q)]
    have em : e+4=2*m*1 := by dsimp [e]; omega
    apply Nat.ModEq.add_right_cancel' 4
    rw [ee,em]
    exact red
  have passm := cast_minus_one (by simpa [e,pow_mul] using md : m ∣ 3^e+1)
  have mper : (3:ZMod m)^N=1 := by
    change (3:ZMod m)^(2*e)=1
    rw [mul_comm,pow_mul,passm]
    norm_num
  have qper : (3:ZMod q)^N=1 := by rw [← oq,pow_orderOf_eq_one]
  have pneg : (3:ZMod q)^e= -1 := by
    have sq : ((3:ZMod q)^e)^2=1 := by simpa [N,pow_mul,mul_comm 2 e] using qper
    apply (sq_eq_one_iff.mp sq).resolve_left
    intro one
    have ez := orderOf_dvd_of_pow_eq_one one
    rw [oq] at ez
    have := Nat.le_of_dvd (by dsimp [e]; omega : 0<e) ez
    dsimp [N,e] at this
    omega
  have inherit (s : ℕ) (per : (3:ZMod s)^N=1) (neg : (3:ZMod s)^e= -1) :
      s ∣ 9^(m*q-2)+1 := by
    have h := (periodic_powers per congr).trans neg
    rw [pow_mul,show (3:ZMod s)^2=9 by norm_num] at h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [h]
    simp
  have grown : GoodHalf (m*q) := ⟨large.trans (Nat.le_mul_of_pos_right m qp.pos),odd.mul qo,
    co.mul_dvd_of_dvd_of_dvd (inherit m mper passm) (inherit q qper pneg)⟩
  have atq : q ∣ 9^(m-2)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    have eq : (9:ZMod q)^(m-2)= -1 := by simpa only [e,pow_mul,show (3:ZMod q)^2=9 by norm_num] using pneg
    rw [eq]
    simp
  have both := co.mul_dvd_of_dvd_of_dvd md atq
  have od : Odd (m-2) := by rw [Nat.odd_iff] at odd ⊢; omega
  have down : period (m*q) ∣ m-2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [od.neg_pow]
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr both
    push_cast at z
    linear_combination -z
  obtain ⟨_,divD⟩ := good_fiber grown
  have localD := (dvd_mul_left q m).trans divD
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr localD
  push_cast at z
  have val : (9:ZMod q)^(period (m*q))= -1 := by linear_combination z
  have root : (3:ZMod q)^(4*period (m*q))=1 := by
    rw [show 4*period (m*q)=(2*period (m*q))*2 by ring,pow_mul,pow_mul,
      show (3:ZMod q)^2=9 by norm_num,val]
    norm_num
  have lifts := orderOf_dvd_of_pow_eq_one root
  rw [oq] at lifts
  rw [show N=4*(m-2) by dsimp [N,e]; ring] at lifts
  have up : m-2 ∣ period (m*q) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) lifts
  refine ⟨q,qp,mq,grown,Nat.dvd_antisymm down up,?_⟩
  apply qmod.of_dvd
  exact ⟨4,by dsimp [N,e]; ring⟩

theorem extend_good {m : ℕ} (good : GoodHalf m) :
    ∃ q : ℕ, q.Prime ∧ m<q ∧ GoodHalf (m*q) := by
  obtain ⟨q,qp,gt,ok,_,_⟩ := extend_good_with_order good
  exact ⟨q,qp,gt,ok⟩

/-- There are infinitely many squarefree good half moduli, even restricting
to multiples of any specified squarefree starting example. -/
theorem infinite_squarefree_extensions {m : ℕ} (good : GoodHalf m) (sq : Squarefree m) :
    Set.Infinite {v : ℕ | GoodHalf v ∧ Squarefree v ∧ m ∣ v} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  suffices h : ∀ k : ℕ, ∃ v : ℕ, GoodHalf v ∧ Squarefree v ∧ m ∣ v ∧ k < v by
    obtain ⟨v,hv,sv,dv,more⟩ := h B
    exact ⟨v,⟨hv,sv,dv⟩,more⟩
  intro k
  induction k with
  | zero => exact ⟨m,good,sq,dvd_refl _,by have := good.1; omega⟩
  | succ k ih =>
    obtain ⟨v,hv,sv,dv,kv⟩ := ih
    obtain ⟨q,qp,larger,grow⟩ := extend_good hv
    have vp : 0<v := by have := hv.1; omega
    have co := (qp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt vp larger)).symm
    exact ⟨v*q,grow,(Nat.squarefree_mul co).mpr ⟨sv,qp.squarefree⟩,
      dv.trans (dvd_mul_right _ _),(show k+1 ≤ v by omega).trans_lt (lt_mul_of_one_lt_right vp qp.one_lt)⟩

/-- The mixed extension indices are unbounded already on squarefree half
moduli before the last primality condition in the reduction is imposed. -/
theorem infinite_mixed_extension_indices :
    Set.Infinite {D : ℕ | 1 < D ∧ Odd D ∧ ¬IsPrimePow D ∧
      ∃ t q : ℕ, GoodHalf t ∧ Squarefree t ∧ q.Prime ∧ t<q ∧
        t ≡ 2 [MOD D] ∧ q ≡ 1 [MOD D] ∧ t*q ∣ 9^D+1 ∧ period (t*q)=D} := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  have seed : GoodHalf 5 := by norm_num [GoodHalf]
  have inf := infinite_squarefree_extensions seed Nat.prime_five.squarefree
  obtain ⟨t,ht,gt⟩ := inf.exists_gt (max (B+2) 366)
  obtain ⟨tgood,tsq,_⟩ := ht
  obtain ⟨q,qp,tq,grown,per,qr⟩ := extend_good_with_order tgood
  have ⟨odd,div⟩ := good_fiber grown
  rw [per] at odd div
  have mixed : ¬IsPrimePow (t-2) := by
    intro pure
    obtain h | h := classify_pure_period grown (Or.inr (per ▸ pure))
    all_goals have := Nat.le_mul_of_pos_right t qp.pos; omega
  have tcong : t ≡ 2 [MOD t-2] := ((Nat.modEq_iff_dvd' (by omega : 2 ≤ t)).mpr (dvd_refl _)).symm
  exact ⟨t-2,⟨by omega,odd,mixed,t,q,tgood,tsq,qp,tq,tcong,qr,div,per⟩,by omega⟩

end OrdowskiPrimes
#print axioms OrdowskiPrimes.infinite_squarefree_extensions
#print axioms OrdowskiPrimes.infinite_mixed_extension_indices
