import IntervalMatchingPrior
import SylvesterPrior
import Quartile

/-! Strengthen the R5 short-lower bound by combining the full Sylvester–Schur
theorem with a product of two binomial coefficients. The prime-partner argument
in the structural lemma is adapted from @MBimrose, PR #133603. -/
namespace HarmonicIntervals
open Finset Erdos288.NL5

def separated (a b c d N : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
    (∑ x ∈ Icc a b, ((x:ℕ):ℚ)⁻¹) + (∑ x ∈ Icc c d, ((x:ℕ):ℚ)⁻¹) = (N:ℚ)

theorem short_structure {a b c d N : ℕ} (hS : separated a b c d N)
    (len : b-a ≤ d-c) :
    let L := d-c+1
    L<c ∧ (L-1)^2 ≤ c ∧ L^2 ≤ 2*c ∧
    (∀ q, q.Prime → L<q → q ∣ d.choose L → q ≤ 3*L ∧ ¬q^2 ∣ d.choose L) := by
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  have hcL := upper_start hS'
  set L := d - c + 1 with hLdef
  have hLd : L ≤ d := by omega
  have hc' : d + 1 - L = c := by omega
  have hd0 : 0 < d := by omega
  have hb3 : b ≤ 3*L := Erdos288.short_lower_len_third a b c d N hS' len
  have hlowU : ∀ q, L < q → ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, q ∣ x₁ → q ∣ x₂ → x₁=x₂ :=
    fun q hq x₁ hx₁ x₂ hx₂ h₁ h₂ => uniq_of_short hx₁ hx₂ (by omega) h₁ h₂
  have huniq_up : ∀ q y, L < q → y ∈ Icc c d → q ∣ y → ∀ z ∈ Icc c d, q ∣ z → z = y :=
    fun q y hq hy hqy z hz hqz => uniq_of_short hz hy (by omega) hqz hqy
  have huniq_low : ∀ q, L < q → ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, q ∣ x₁ → q ∣ x₂ → x₁ = x₂ :=
    hlowU
  have hmatch : ∀ q, q.Prime → L < q → q ∣ d.choose L →
      ∃ y ∈ Icc c d, q ∣ y ∧ ∃ x ∈ Icc a b, q ∣ x ∧ q ^ 2 ∣ x + y := by
    intro q hq hqL hqC
    have hqD : q ∣ d.descFactorial L := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hqC _
    obtain ⟨y, hy, hqy⟩ := prime_dvd_block hq hLd hqD
    rw [hc'] at hy
    obtain ⟨x, hx, hqx, hsq⟩ :=
      matching hS' hq hy hqy (huniq_up q y hqL hy hqy) (huniq_low q hqL)
    exact ⟨y, hy, hqy, x, hx, hqx, hsq⟩
  -- Sylvester–Schur: a prime `p > L` divides `C(d, L)`; matching forces `c ≳ L²/2`
  obtain ⟨p, hp, hpL, hpC⟩ := HarmonicIntervals.SylvesterSchurPrior.sylvester L d (by omega) (by omega)
  obtain ⟨y, hy, -, x, hx, -, hsq⟩ := hmatch p hp hpL hpC
  have hxy : p ^ 2 ≤ x + y := Nat.le_of_dvd (by rw [mem_Icc] at hy; omega) hsq
  have hp2 : (L + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hpL _
  rw [mem_Icc] at hx hy
  have hsqL : (L + 1) ^ 2 = L ^ 2 + 2 * L + 1 := by ring
  have hc2 : L ^ 2 ≤ 2 * c := by
    have : x + y + 2 ≤ 2 * c + L := by omega
    linarith
  have strengthen : (L-1)^2 ≤ c := by
    have xb : x ≤ 3*L := by omega
    have yd : y ≤ c+L-1 := by omega
    have le : (L+1)^2 ≤ x+y := hp2.trans (Nat.le_of_dvd (by omega) hsq)
    have lpos : 1 ≤ L := by omega
    have sub : L-1+1=L := Nat.sub_add_cancel lpos
    nlinarith only [le,xb,yd,sub,Nat.sub_le (c+L) 1]
  -- the `L`-rough part of `C(d, L)` is squarefree with primes `≤ 3L`
  have hrough : ∀ q, q.Prime → L < q → q ∣ d.choose L →
      q ≤ 3 * L ∧ ¬ q ^ 2 ∣ d.choose L := by
    intro q hq hqL hqC
    obtain ⟨y', hy', hqy', x', hx', hqx', hsq'⟩ := hmatch q hq hqL hqC
    have hx'' := mem_Icc.mp hx'
    have hqx : q ≤ x' := Nat.le_of_dvd (by omega) hqx'
    refine ⟨by omega, ?_⟩
    intro hq2
    have hq2D : q ^ 2 ∣ d.descFactorial L := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_of_dvd_right hq2 _
    have hy'' : y' ∈ Icc (d + 1 - L) d := by rw [hc']; exact hy'
    have hq2y : q ^ 2 ∣ y' :=
      sq_dvd_term hq hLd hy'' (by rw [hc']; exact huniq_up q y' hqL hy' hqy') hq2D
    have hq2x : q ^ 2 ∣ x' := (Nat.dvd_add_left hq2y).mp hsq'
    have h1 := Nat.le_of_dvd (by omega) hq2x
    have h2 : (L + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hqL _
    have h3 : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
    have h4 : x' ≤ 3 * L := by omega
    linarith

  exact ⟨hcL,strengthen,hc2,hrough⟩

theorem short_cutoff {a b c d N : ℕ} (sol : separated a b c d N) (short : b-a ≤ d-c) :
    d-c+1 ≤ 4096 := by
  let L := d-c+1
  obtain ⟨hc,_,lower,rough⟩ := short_structure sol short
  have h := sol.2.2.2.1
  change L<c at hc
  change L^2 ≤ 2*c at lower
  have lp : 0<L := by dsimp [L]; omega
  have dd : d<2*c := by dsimp [L] at hc; omega
  have dc : d+1-L=c := by dsimp [L]; omega
  have ld : L ≤ d := by omega
  set s := ((range (L+1)).filter Nat.Prime).card with hs
  by_contra! bad
  have sp : 4*s ≤ L := quarter_primes (by change 4096 ≤ d-c+1; omega)
  have r := choose_le_sharp (by omega : 0<d) ld rough
  have ub := r.trans (Nat.mul_le_mul_left _ (two_binomial_bound L))
  have low := Nat.pow_sub_le_descFactorial d L
  rw [dc,Nat.descFactorial_eq_factorial_mul_choose] at low
  have bound : c^L ≤ L^L * (d^s * 2^(5*L)) :=
    low.trans (Nat.mul_le_mul (Nat.factorial_le_pow L) ub)
  obtain ⟨F,fF⟩ : ∃ F : ℕ, F=2 := ⟨2,rfl⟩
  rw [← fF] at bound
  have powers : (c^4)^L ≤ (L^4*d*F^20)^L := by
    calc
      (c^4)^L = (c^L)^4 := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ (L^L*(d^s*F^(5*L)))^4 := Nat.pow_le_pow_left bound 4
      _ = (L^4)^L*d^(4*s)*(F^20)^L := by ring_nf
      _ ≤ (L^4)^L*d^L*(F^20)^L := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by omega) sp
      _ = _ := by rw [mul_pow,mul_pow]
  have fourth := (Nat.pow_le_pow_iff_left lp.ne').mp powers
  rw [fF] at fourth
  have scaled : c^3*c < (L^4*2^21)*c := by
    calc
      c^3*c = c^4 := by ring
      _ ≤ _ := fourth
      _ < L^4*(2*c)*2^20 := by
        exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left dd (by positivity)) (by positivity)
      _ = _ := by ring
  have cube := Nat.lt_of_mul_lt_mul_right scaled
  have sixth : L^2*L^4 < 4096^2*L^4 := by
    calc
      L^2*L^4 = (L^2)^3 := by ring
      _ ≤ (2*c)^3 := Nat.pow_le_pow_left lower _
      _ = 8*c^3 := by ring
      _ < 8*(L^4*2^21) := Nat.mul_lt_mul_of_pos_left cube (by decide)
      _ = _ := by ring
  have sq := Nat.lt_of_mul_lt_mul_right sixth
  have := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp sq
  change 4096 < L at bad
  omega

end HarmonicIntervals
#print axioms HarmonicIntervals.short_cutoff
