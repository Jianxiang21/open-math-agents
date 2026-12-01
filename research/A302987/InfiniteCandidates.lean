import Periods
import PrimitiveDivisors

/-! Every good half modulus can be enlarged by a previously absent prime.
Thus the original divisibility, even with a squarefree half modulus, has
arbitrarily large solutions before imposing primality of 2m−3. -/
namespace OrdowskiPrimes

theorem extend_good {m : ℕ} (good : GoodHalf m) :
    ∃ q : ℕ, q.Prime ∧ m<q ∧ GoodHalf (m*q) := by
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
  refine ⟨q,qp,mq,?_,odd.mul qo,co.mul_dvd_of_dvd_of_dvd (inherit m mper passm) (inherit q qper pneg)⟩
  exact large.trans (Nat.le_mul_of_pos_right m qp.pos)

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

end OrdowskiPrimes
#print axioms OrdowskiPrimes.infinite_squarefree_extensions
