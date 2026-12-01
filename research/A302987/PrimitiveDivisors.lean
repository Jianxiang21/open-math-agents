import Mathlib

/-! The base-three case of the classical Bang–Zsigmondy theorem
at indices divisible by four. The cyclotomic proof uses the fact that
a nonprimitive prime divisor can only be the largest prime of the index,
and that its square cannot divide the cyclotomic value. -/
namespace OrdowskiPrimes
open Polynomial Finset

noncomputable def cycloValue (n : ℕ) := ((cyclotomic n ℤ).eval 3).natAbs

private lemma cyclo_root {p n : ℕ} (dv : p ∣ cycloValue n) :
    (cyclotomic n (ZMod p)).IsRoot (3 : ZMod p) := by
  have h : (p : ℤ) ∣ (cyclotomic n ℤ).eval 3 := Int.dvd_natAbs.mp (by exact_mod_cast dv)
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  rw [IsRoot.def,← map_cyclotomic_int n (ZMod p)]
  have three : (3 : ZMod p) = Int.castRingHom (ZMod p) (3:ℤ) := by norm_num
  rw [three,eval_map,eval₂_hom]
  exact eq

private lemma order_cyclo {p n : ℕ} (pp : p.Prime) (hn : n≠0) (dv : p ∣ cycloValue n) :
    orderOf (3 : ZMod p)=ordCompl[p] n := by
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : NeZero ((ordCompl[p] n : ℕ) : ZMod p) := NeZero.of_not_dvd (ZMod p) (Nat.not_dvd_ordCompl pp hn)
  have h := cyclo_root dv
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p] at h
  exact (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp h).eq_orderOf.symm

private lemma dominant {p q n : ℕ} (pp : p.Prime) (qp : q.Prime) (hn : n≠0)
    (dv : p ∣ cycloValue n) (qn : q ∣ n) : q ≤ p := by
  let _ : Fact p.Prime := ⟨pp⟩
  by_cases same : q=p
  · omega
  have qmul : q ∣ ordProj[p] n * ordCompl[p] n := by rwa [Nat.ordProj_mul_ordCompl_eq_self]
  have qc : q ∣ ordCompl[p] n := (qp.dvd_mul.mp qmul).resolve_left (fun d =>
    same ((Nat.prime_dvd_prime_iff_eq qp pp).mp (qp.dvd_of_dvd_pow d)))
  have cp : Nat.Coprime 3 p := coprime_of_root_cyclotomic (Nat.pos_of_ne_zero hn) (by simpa using cyclo_root dv)
  have nz : (3 : ZMod p) ≠ 0 := fun z =>
    (pp.coprime_iff_not_dvd.mp cp.symm) ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using z))
  have oo := ZMod.orderOf_dvd_card_sub_one nz
  rw [order_cyclo pp hn dv] at oo
  exact (Nat.le_of_dvd (by have := pp.two_le; omega : 0<p-1) (qc.trans oo)).trans (Nat.sub_le ..)

private lemma value_dvd_sum {n p d : ℕ} (pp : p.Prime) (dp : 0<d) (split : n=d*p) :
    (cyclotomic n ℤ).eval 3 ∣ ∑ i ∈ range p, ((3:ℤ)^d)^i := by
  have mem : d ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨split ▸ dvd_mul_right d p,split ▸ lt_mul_of_one_lt_right dp pp.one_lt⟩
  have pol := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ mem
  have hh := map_dvd (Polynomial.evalRingHom (3:ℤ)) pol
  simp only [map_mul,map_sub,map_pow,map_one,coe_evalRingHom,eval_X] at hh
  have non : (3:ℤ)^d-1≠0 := by have := one_lt_pow₀ (by decide : (1:ℤ)<3) dp.ne'; omega
  have id : (3:ℤ)^n - 1 = ((3:ℤ)^d-1) * ∑ i ∈ range p, ((3:ℤ)^d)^i := by
    rw [split,pow_mul,mul_comm,geom_sum_mul]
  rw [id] at hh
  exact (mul_dvd_mul_iff_left non).mp hh


/-- A shared prime of the index and cyclotomic value appears only once.
For the exceptional prime 2, the hypothesis 4 | n makes the relevant
geometric sum congruent to 2 modulo 4. -/
private lemma bad_square {p n : ℕ} (pp : p.Prime) (hn : 0<n) (multiple : 4 ∣ n)
    (pn : p ∣ n) (pv : p ∣ cycloValue n) : ¬p^2 ∣ cycloValue n := by
  let d := n/p
  have split : n=d*p := (Nat.div_mul_cancel pn).symm
  have dp : 0<d := by dsimp [d]; exact Nat.div_pos (Nat.le_of_dvd hn pn) pp.pos
  let x : ℤ := 3^d
  have geom := value_dvd_sum pp dp split
  change _ ∣ ∑ i ∈ range p, x^i at geom
  intro sq
  have iz : (p:ℤ)^2 ∣ (cyclotomic n ℤ).eval 3 := Int.dvd_natAbs.mp (by exact_mod_cast sq)
  have trouble := iz.trans geom
  by_cases two : p=2
  · subst p
    have ed : Even d := by rw [Nat.even_iff]; dsimp [d]; omega
    obtain ⟨j,hj⟩ := ed
    have xv : (x : ZMod 4)=1 := by
      dsimp [x]
      push_cast
      rw [hj,← two_mul,pow_mul,show (3:ZMod 4)^2=1 by decide,one_pow]
    have hsum : (4:ℤ) ∣ 1+x := by simpa [Finset.sum_range_succ] using trouble
    have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hsum
    push_cast at zz
    rw [xv] at zz
    exact (by decide : (1:ZMod 4)+1≠0) zz
  · let _ : Fact p.Prime := ⟨pp⟩
    have ek : 0<n.factorization p := (pp.factorization_pos_of_dvd hn.ne' pn)
    have hc : ordCompl[p] n ∣ d := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ek.ne'
      have ref := Nat.ordProj_mul_ordCompl_eq_self n p
      nth_rw 1 [hk,pow_succ] at ref
      use p^k
      apply Nat.eq_of_mul_eq_mul_right pp.pos
      calc d*p = n := split.symm
           _ = p^k*p*ordCompl[p] n := ref.symm
           _ = _ := by ring
    have ord : orderOf (3:ZMod p) ∣ d := (order_cyclo pp hn.ne' pv).symm ▸ hc
    have xp : (x : ZMod p)=1 := by simpa [x] using orderOf_dvd_iff_pow_eq_one.mp ord
    have psub : (p:ℤ) ∣ x-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [xp]; simp)
    have npx : ¬(p:ℤ) ∣ x := by
      intro hp
      have cut := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp
      rw [xp] at cut
      exact one_ne_zero cut
    have mult := emultiplicity_geom_sum₂_eq_one (R:=ℤ) (x:=x) (y:=1)
      (Nat.prime_iff_prime_int.mp pp) (pp.odd_of_ne_two two) psub npx
    have notsq := (emultiplicity_eq_coe (n:=1)).mp (by simpa using mult)
    exact notsq.2 (by simpa using trouble)

/-- Every positive index divisible by four occurs as the exact
multiplicative order of three modulo a prime. -/
theorem primitive_three {n : ℕ} (hn : 0<n) (multiple : 4 ∣ n) :
    ∃ q : ℕ, q.Prime ∧ orderOf (3 : ZMod q)=n := by
  have four : 4≤n := Nat.le_of_dvd hn multiple
  have lower : 2^n.totient < cycloValue n := by
    simpa [cycloValue] using sub_one_pow_totient_lt_natAbs_cyclotomic_eval
      (n:=n) (q:=3) (by omega) (by decide)
  have big : 1<cycloValue n := (Nat.one_le_two_pow).trans_lt lower
  by_contra! failure
  have bad (r : ℕ) (hr : r.Prime) (rv : r ∣ cycloValue n) : r ∣ n := by
    by_contra nh
    apply failure r hr
    rw [order_cyclo hr hn.ne' rv]
    exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n hr).mpr (Or.inr nh)
  let p := (cycloValue n).minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pv : p ∣ cycloValue n := Nat.minFac_dvd _
  have pn := bad p pp pv
  have un : ∀ {r}, r.Prime → r ∣ cycloValue n → r=p := by
    intro r hr rv
    exact (dominant pp hr hn.ne' pv (bad r hr rv)).antisymm (dominant hr pp hn.ne' rv pn)
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : cycloValue n≠0) un
  have ns := bad_square pp hn multiple pn pv
  have le : (cycloValue n).primeFactorsList.length ≤ 1 := by
    by_contra! no
    exact ns (pure ▸ pow_dvd_pow p no)
  have eq : cycloValue n ≤ p := pure.le.trans (by simpa using Nat.pow_le_pow_right pp.pos le)
  have dl := Nat.totient_dvd_of_dvd pn
  rw [Nat.totient_prime pp] at dl
  have ll := Nat.le_of_dvd (Nat.totient_pos.mpr hn) dl
  have ple : p ≤ 2^n.totient := by
    have t := (p-1).lt_two_pow_self
    have h := Nat.pow_le_pow_right (by decide : 0<2) ll
    omega
  omega

end OrdowskiPrimes

#print axioms OrdowskiPrimes.primitive_three
