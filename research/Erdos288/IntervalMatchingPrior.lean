import Mathlib

/-! The short-lower length bound, Bertrand argument, and prime-partner
lemmas below are from @MBimrose's Erdos288 R5 (Left to Solve PR #133603).
The harmonic-sum infrastructure is credited there to @ppleskov and collaborators. -/
namespace Erdos288

lemma H_pos_nl2 (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    0 < (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) := by
  have hne : (Finset.Icc a b).Nonempty := Finset.nonempty_Icc.mpr hab
  exact Finset.sum_pos (fun x hx => by
    have hx1 : 1 ≤ x := le_trans ha (Finset.mem_Icc.mp hx).1
    have : (0:ℚ) < (x : ℚ) := by exact_mod_cast hx1
    positivity) hne

/-- `H a b ≤ (b + 1 - a) / a` for `a ≥ 1`: each term is at most `1/a`. -/
lemma H_le_card_div (a b : ℕ) (ha : 1 ≤ a) :
    (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
  have ha0 : (0:ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hterm : ∀ x ∈ Finset.Icc a b, ((x : ℚ))⁻¹ ≤ ((a : ℚ))⁻¹ := by
    intro x hx
    have hx1 : a ≤ x := (Finset.mem_Icc.mp hx).1
    exact inv_anti₀ (by positivity) (by exact_mod_cast hx1)
  calc (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ ∑ _x ∈ Finset.Icc a b, ((a : ℚ))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc a b).card : ℚ) * ((a : ℚ))⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) := by
          rw [Nat.card_Icc, div_eq_mul_inv]

/-- `short_lower_len_third`: `S a b c d N → b - a ≤ d - c → b ≤ 3 * (d - c + 1)`. -/
theorem short_lower_len_third :
    ∀ a b c d N : ℕ, (1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) → b - a ≤ d - c → b ≤ 3 * (d - c + 1) := by
  intro a b c d N hS hlen
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  by_contra hcon
  have hbN : 3 * (d - c + 1) < b := Nat.lt_of_not_le hcon
  have hc1 : 1 ≤ c := by omega
  have hLpos : 0 < d - c + 1 := by omega
  -- the lower block has length at most `L`
  have hell : b - a + 1 ≤ d - c + 1 := by omega
  -- numeric consequences of the assumed `3*L < b`
  have hb : 3 * (d - c + 1) + 1 ≤ b := by omega
  clear hbN
  have ha2 : 2 * (d - c + 1) + 2 ≤ a := by
    have hs : b - (b - a) = a := Nat.sub_sub_self hab
    have h1 : 3 * (d - c + 1) + 1 - (b - a) ≤ b - (b - a) :=
      Nat.sub_le_sub_right hb (b - a)
    omega
  have hc2 : 3 * (d - c + 1) + 2 ≤ c := by omega
  -- rational bounds
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hc0 : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc1
  have hstart : (b - a + 1 : ℕ) = b + 1 - a := by omega
  have hend : (d - c + 1 : ℕ) = d + 1 - c := by omega
  have hUpper : (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) ≤ (1 : ℚ) / 2 := by
    have hle := H_le_card_div a b ha
    have hstep : ((b + 1 - a : ℕ) : ℚ) ≤ ((d - c + 1 : ℕ) : ℚ) := by
      have : b + 1 - a = b - a + 1 := by omega
      rw [this]
      exact_mod_cast hell
    have hdiv : ((b + 1 - a : ℕ) : ℚ) / (a : ℚ) ≤ ((d - c + 1 : ℕ) : ℚ) / (a : ℚ) :=
      div_le_div_of_nonneg_right hstep (le_of_lt ha0)
    have h2 : ((d - c + 1 : ℕ) : ℚ) / (a : ℚ) ≤ (1 : ℚ) / 2 := by
      rw [div_le_iff₀ ha0]
      have ha2' : 2 * ((d - c + 1 : ℕ) : ℚ) + 2 ≤ (a : ℚ) := by exact_mod_cast ha2
      linarith
    linarith
  have hUpper2 : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) ≤ (1 : ℚ) / 3 := by
    have hle := H_le_card_div c d hc1
    have hstep : ((d + 1 - c : ℕ) : ℚ) = ((d - c + 1 : ℕ) : ℚ) := by
      have : d + 1 - c = d - c + 1 := by omega
      rw [this]
    rw [hstep] at hle
    have h2 : ((d - c + 1 : ℕ) : ℚ) / (c : ℚ) ≤ (1 : ℚ) / 3 := by
      rw [div_le_iff₀ hc0]
      have hc2' : 3 * ((d - c + 1 : ℕ) : ℚ) + 2 ≤ (c : ℚ) := by exact_mod_cast hc2
      linarith
    linarith
  -- `N` is a positive integer
  have hNpos : (0 : ℚ) < (N : ℚ) := by
    rw [← hsum]
    have hp1 := H_pos_nl2 a b ha hab
    have hp2 := H_pos_nl2 c d hc1 hcd
    linarith
  have hN1 : (1 : ℚ) ≤ (N : ℚ) := by
    have hne : N ≠ 0 := by
      intro h0
      rw [h0] at hNpos
      norm_num at hNpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hNsmall : (N : ℚ) ≤ 5 / 6 := by
    rw [← hsum]
    linarith
  linarith

namespace NL5

open Finset

/-`p`-integrality via the reduced denominator (`¬ p ∣ q.den`) -/

lemma PI_add {p : ℕ} (hp : p.Prime) {q r : ℚ} (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) :
    ¬ p ∣ (q + r).den := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp (dvd_trans h (Rat.add_den_dvd q r)) with h1 | h1
  exacts [hq h1, hr h1]

lemma PI_neg {p : ℕ} {q : ℚ} (hq : ¬ p ∣ q.den) : ¬ p ∣ (-q).den := by
  rwa [Rat.neg_den]

lemma PI_sub {p : ℕ} (hp : p.Prime) {q r : ℚ} (hq : ¬ p ∣ q.den) (hr : ¬ p ∣ r.den) :
    ¬ p ∣ (q - r).den := by
  rw [sub_eq_add_neg]; exact PI_add hp hq (PI_neg hr)

lemma PI_nat {p : ℕ} (hp : p.Prime) (n : ℕ) : ¬ p ∣ ((n : ℚ)).den := by
  rw [Rat.den_natCast]; exact hp.not_dvd_one

lemma PI_inv {p : ℕ} (hp : p.Prime) {z : ℕ} (hz : ¬ p ∣ z) : ¬ p ∣ (((z : ℚ)⁻¹)).den := by
  rw [Rat.inv_natCast_den]
  split_ifs
  · exact hp.not_dvd_one
  · exact hz

lemma PI_sum {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (hs : ∀ z ∈ s, ¬ p ∣ z) :
    ¬ p ∣ (∑ z ∈ s, (z : ℚ)⁻¹).den := by
  induction s using Finset.induction_on with
  | empty => simpa using PI_nat hp 0
  | insert z s hz ih =>
    rw [Finset.sum_insert hz]
    exact PI_add hp (PI_inv hp (hs z (mem_insert_self z s)))
      (ih fun w hw => hs w (mem_insert_of_mem hw))

lemma H_split {lo hi y : ℕ} (hy : y ∈ Icc lo hi) :
    (∑ x ∈ Finset.Icc lo hi, ((x : ℕ) : ℚ)⁻¹)
      = (y : ℚ)⁻¹ + ∑ z ∈ (Icc lo hi).erase y, (z : ℚ)⁻¹ := by
  exact (Finset.add_sum_erase _ _ hy).symm

/-- **Matching lemma.** If `y` is the only multiple of the prime `p` in the upper block and
`p` has at most one multiple in the lower block, then the lower block contains a multiple
`x` of `p` and `p² ∣ x + y`. -/
theorem matching {a b c d N p y : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) (hp : p.Prime)
    (hy : y ∈ Icc c d) (hpy : p ∣ y) (huy : ∀ z ∈ Icc c d, p ∣ z → z = y)
    (hux : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂) :
    ∃ x ∈ Icc a b, p ∣ x ∧ p ^ 2 ∣ x + y := by
  obtain ⟨ha, hab, hbc, hcd, hsum⟩ := hS
  have hy0 : 0 < y := by rw [mem_Icc] at hy; omega
  have hR : ¬ p ∣ (∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹).den := by
    apply PI_sum hp
    intro z hz hpz
    exact (Finset.ne_of_mem_erase hz) (huy z (Finset.mem_of_mem_erase hz) hpz)
  rw [H_split hy] at hsum
  by_cases hx : ∃ x ∈ Icc a b, p ∣ x
  · obtain ⟨x, hx, hpx⟩ := hx
    refine ⟨x, hx, hpx, ?_⟩
    have hx0 : 0 < x := by rw [mem_Icc] at hx; omega
    have hA : ¬ p ∣ (∑ z ∈ (Icc a b).erase x, (z : ℚ)⁻¹).den := by
      apply PI_sum hp
      intro z hz hpz
      exact (Finset.ne_of_mem_erase hz) (hux z (Finset.mem_of_mem_erase hz) x hx hpz hpx)
    rw [H_split hx] at hsum
    set q : ℚ := (x : ℚ)⁻¹ + (y : ℚ)⁻¹ with hq
    have hqPI : ¬ p ∣ q.den := by
      have : q = (N : ℚ) - ∑ z ∈ (Icc a b).erase x, (z : ℚ)⁻¹
          - ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by rw [hq]; linarith
      rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hA) hR
    have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx0.ne'
    have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy0.ne'
    have hqxy : q * ((x : ℚ) * y) = (x : ℚ) + y := by
      rw [hq]; field_simp; ring
    have hint : (q.num : ℤ) * ((x * y : ℕ) : ℤ) = ((x + y : ℕ) : ℤ) * (q.den : ℤ) := by
      have h1 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
      have h2 : ((q.num : ℤ) : ℚ) * ((x * y : ℕ) : ℚ) = ((x + y : ℕ) : ℚ) * (q.den : ℚ) := by
        rw [h1]; push_cast; rw [mul_right_comm, hqxy]
      exact_mod_cast h2
    have hpxy : p ^ 2 ∣ x * y := by rw [pow_two]; exact Nat.mul_dvd_mul hpx hpy
    have hZ : ((p ^ 2 : ℕ) : ℤ) ∣ (((x + y) * q.den : ℕ) : ℤ) := by
      rw [Nat.cast_mul, ← hint]
      exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hpxy) _
    have hN : p ^ 2 ∣ (x + y) * q.den := Int.natCast_dvd_natCast.mp hZ
    have hcop : Nat.Coprime (p ^ 2) q.den :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hqPI)
    exact hcop.dvd_of_dvd_mul_right hN
  · push Not at hx
    have hA : ¬ p ∣ (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹).den := PI_sum hp _ hx
    have hinv : ¬ p ∣ (((y : ℚ)⁻¹)).den := by
      have : (y : ℚ)⁻¹ = (N : ℚ) - (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹)
          - ∑ z ∈ (Icc c d).erase y, (z : ℚ)⁻¹ := by linarith
      rw [this]; exact PI_sub hp (PI_sub hp (PI_nat hp N) hA) hR
    exfalso
    apply hinv
    rw [Rat.inv_natCast_den, if_neg hy0.ne']
    exact hpy

/-- Two multiples of `p` in a block of length `< p` coincide. -/
lemma uniq_of_short {lo hi p u v : ℕ} (hu : u ∈ Icc lo hi) (hv : v ∈ Icc lo hi)
    (hshort : hi - lo < p) (hdu : p ∣ u) (hdv : p ∣ v) : u = v := by
  rw [mem_Icc] at hu hv
  rcases le_total u v with h | h
  · have h0 : v - u = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdv hdu) (by omega)
    omega
  · have h0 : u - v = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hdu hdv) (by omega)
    omega

/-- **Bertrand step.** In any solution the upper block is shorter than its start: `d-c+1 < c`. -/
lemma upper_start {a b c d N : ℕ}
    (hS : 1 ≤ a ∧ a ≤ b ∧ b < c ∧ c ≤ d ∧
      (∑ x ∈ Finset.Icc a b, ((x : ℕ) : ℚ)⁻¹) + (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
        = ((N : ℕ) : ℚ)) : d - c + 1 < c := by
  have hS' := hS
  obtain ⟨ha, hab, hbc, hcd, _⟩ := hS
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)
  have hpy : p ∈ Icc c d := mem_Icc.mpr ⟨by omega, by omega⟩
  have huy : ∀ z ∈ Icc c d, p ∣ z → z = p := by
    intro z hz hpz
    rw [mem_Icc] at hz
    obtain ⟨m, rfl⟩ := hpz
    rcases m with _ | _ | m
    · omega
    · simp
    · have h2 : 2 * p ≤ p * (m + 1 + 1) := by nlinarith
      omega
  have hux : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, p ∣ x₁ → p ∣ x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ _ hp1 _
    rw [mem_Icc] at hx₁
    have := Nat.le_of_dvd (by omega) hp1
    omega
  obtain ⟨x, hx, hpx, -⟩ := matching hS' hp hpy dvd_rfl huy hux
  rw [mem_Icc] at hx
  have := Nat.le_of_dvd (by omega) hpx
  omega

lemma prime_dvd_block {d L q : ℕ} (hq : q.Prime) (hLd : L ≤ d) (h : q ∣ d.descFactorial L) :
    ∃ y ∈ Icc (d + 1 - L) d, q ∣ y := by
  rw [Nat.descFactorial_eq_prod_range] at h
  obtain ⟨i, hi, hqi⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
  rw [mem_range] at hi
  exact ⟨d - i, mem_Icc.mpr ⟨by omega, by omega⟩, hqi⟩

/-- If `y` is the only multiple of `q` among `d+1-L, …, d` and `q² ∣ d(d-1)…(d-L+1)`,
then `q² ∣ y`. -/
lemma sq_dvd_term {d L q y : ℕ} (hq : q.Prime) (hLd : L ≤ d) (hy : y ∈ Icc (d + 1 - L) d)
    (huy : ∀ z ∈ Icc (d + 1 - L) d, q ∣ z → z = y) (h : q ^ 2 ∣ d.descFactorial L) :
    q ^ 2 ∣ y := by
  rw [Nat.descFactorial_eq_prod_range] at h
  have hy' := mem_Icc.mp hy
  have hi0 : d - y ∈ range L := by rw [mem_range]; omega
  rw [← Finset.mul_prod_erase _ _ hi0] at h
  have hdy : d - (d - y) = y := by omega
  rw [hdy] at h
  refine (Nat.Coprime.pow_left 2 ?_).dvd_of_dvd_mul_right h
  apply Nat.Coprime.prod_right
  intro i hi
  rw [Nat.Prime.coprime_iff_not_dvd hq]
  intro hqi
  have hi' := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
  have hne := Finset.ne_of_mem_erase hi
  have := huy (d - i) (mem_Icc.mpr ⟨by omega, by omega⟩) hqi
  omega

/-- **Size bound.** If every prime `q > L` dividing `C = d.choose L` satisfies `q ≤ B` and
`q² ∤ C`, then `C ≤ d^π(L) · 4^B`. -/
lemma choose_le {d L B : ℕ} (hd : 0 < d) (hLd : L ≤ d)
    (hrough : ∀ q, q.Prime → L < q → q ∣ d.choose L → q ≤ B ∧ ¬ q ^ 2 ∣ d.choose L) :
    d.choose L ≤ d ^ ((range (L + 1)).filter Nat.Prime).card * 4 ^ B := by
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
      _ ≤ d ^ ((range (L + 1)).filter Nat.Prime).card := by
          apply Nat.pow_le_pow_right hd
          apply Finset.card_le_card
          intro q hq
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
      _ ≤ ∏ q ∈ (range (B + 1)).filter Nat.Prime, q := by
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro q hq
            rw [Finset.mem_filter] at hq ⊢
            have hqp := Nat.prime_of_mem_primeFactors hq.1
            have hqd := Nat.dvd_of_mem_primeFactors hq.1
            exact ⟨Finset.mem_range.mpr (by
              have := (hrough q hqp (by omega) hqd).1; omega), hqp⟩
          · intro q hq _
            exact (Finset.mem_filter.mp hq).2.one_lt.le
      _ = primorial B := rfl
      _ ≤ 4 ^ B := primorial_le_four_pow B


end NL5
end Erdos288
