import LengthSearch

/-! Dyadic divisibility of the denominators in two intervals summing to
an integer. The valuation formula and its three auxiliary lemmas below
are taken from @MBimrose's Left to Solve PR #133603, based on the
Kürschák infrastructure of @ppleskov and collaborators. -/
namespace HarmonicIntervals
open scoped BigOperators

lemma padicValNat_den_of_val {p : ℕ} [hp : Fact p.Prime] (q : ℚ) (k : ℕ)
    (hq : padicValRat p q = -(k : ℤ)) : padicValNat p q.den = k := by
  have hdef : padicValRat p q = padicValInt p q.num - padicValNat p q.den := rfl
  rw [hdef] at hq
  have hnum : padicValInt p q.num = 0 := by
    by_contra hne
    have h1 : 0 < padicValInt p q.num := Nat.pos_of_ne_zero hne
    have hden : 0 < padicValNat p q.den := by omega
    have hd1 : p ∣ q.num.natAbs := dvd_of_one_le_padicValNat (p := p) (n := q.num.natAbs) h1
    have hd2 : p ∣ q.den := dvd_of_one_le_padicValNat hden
    have hcop := q.reduced
    have : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hd1 hd2
    rw [hcop] at this
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
  rw [hnum] at hq
  omega

/-- Write `y = 2^(v₂ y) * m` with `m` odd. -/
lemma two_adic_decomp (y : ℕ) (hy : y ≠ 0) :
    ∃ m, y = 2 ^ padicValNat 2 y * m ∧ ¬ 2 ∣ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 y ∣ y)
  refine ⟨m, hm, ?_⟩
  rintro ⟨r, rfl⟩
  apply pow_succ_padicValNat_not_dvd (p := 2) hy
  exact ⟨r, by conv_lhs => rw [hm]
               ring⟩

/-- In an interval of positive integers, the element of maximal 2-adic valuation is unique. -/
lemma two_adic_max_unique (c d y z : ℕ) (hc : 1 ≤ c) (hy : y ∈ Finset.Icc c d)
    (hz : z ∈ Finset.Icc c d) (hyz : padicValNat 2 y = padicValNat 2 z)
    (hmax : ∀ w ∈ Finset.Icc c d, padicValNat 2 w ≤ padicValNat 2 y) : y = z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Finset.mem_Icc] at hy hz
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  obtain ⟨m, hm, hmo⟩ := two_adic_decomp y hy0
  obtain ⟨n, hn, hno⟩ := two_adic_decomp z hz0
  set k := padicValNat 2 y with hk
  rw [← hyz] at hn
  have hpos : 0 < 2 ^ k := by positivity
  have key : ∀ m n : ℕ, ¬ 2 ∣ m → ¬ 2 ∣ n → m < n → c ≤ 2 ^ k * m → 2 ^ k * n ≤ d → False := by
    intro m n hmo hno hlt h1 h2
    have he : 2 ∣ m + 1 := by omega
    obtain ⟨r, hr⟩ := he
    set w := 2 ^ k * (m + 1) with hw
    have hwmem : w ∈ Finset.Icc c d := by
      rw [Finset.mem_Icc]
      constructor
      · have : 2 ^ k * m ≤ 2 ^ k * (m + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
      · have : 2 ^ k * (m + 1) ≤ 2 ^ k * n := Nat.mul_le_mul_left _ (by omega)
        omega
    have hw0 : w ≠ 0 := by positivity
    have hdvd : 2 ^ (k + 1) ∣ w := ⟨r, by rw [hw, hr, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le hw0).mp hdvd
    have := hmax w hwmem
    omega
  have hmn : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exact (key m n hmo hno h (hm ▸ hy.1) (hn ▸ hz.2)).elim
    · exact h
    · exact (key n m hno hmo h (hn ▸ hz.1) (hm ▸ hy.2)).elim
  rw [hm, hn, hmn]

/-- The 2-adic valuation of `den H(c,d)` is the maximal 2-adic valuation in `[c,d]`. -/
theorem two_adic_den_interval : ∀ c d : ℕ, 1 ≤ c → c ≤ d → ∃ y ∈ Finset.Icc c d,
    padicValNat 2 (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹).den = padicValNat 2 y ∧
      ∀ z ∈ Finset.Icc c d, padicValNat 2 z ≤ padicValNat 2 y := by
  intro c d hc hcd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (Finset.Icc c d).Nonempty := ⟨c, Finset.mem_Icc.mpr ⟨le_rfl, hcd⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (Finset.Icc c d) (padicValNat 2) hne
  refine ⟨y, hy, ?_, hmax⟩
  set k := padicValNat 2 y with hk
  have hy1 : 1 ≤ y := le_trans hc (Finset.mem_Icc.mp hy).1
  set T := (Finset.Icc c d).erase y with hT
  have hsplit : (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹)
      = ((y : ℕ) : ℚ)⁻¹ + ∑ x ∈ T, ((x : ℚ))⁻¹ := by
    rw [← Finset.add_sum_erase _ _ hy]
  let F : ℕ → ℚ := fun i => ((max i 1 : ℕ) : ℚ)⁻¹
  have hFT : ∑ x ∈ T, ((x : ℚ))⁻¹ = ∑ x ∈ T, F x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx1 : 1 ≤ x := le_trans hc (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hx)).1
    simp only [F, max_eq_left hx1]
  have hFy : F y = ((y : ℕ) : ℚ)⁻¹ := by simp only [F, max_eq_left hy1]
  have hvy : padicValRat 2 (((y : ℕ) : ℚ)⁻¹) = -(k : ℤ) := by
    rw [padicValRat.inv, padicValRat.of_nat]
  have hFpos : ∀ i, 0 < F i := by
    intro i
    have : 1 ≤ max i 1 := le_max_right _ _
    simp only [F]; positivity
  have hypos : (0 : ℚ) < ((y : ℕ) : ℚ)⁻¹ := by
    have : (0 : ℚ) < (y : ℚ) := by exact_mod_cast hy1
    positivity
  have hv : padicValRat 2 (∑ x ∈ Finset.Icc c d, ((x : ℕ) : ℚ)⁻¹) = -(k : ℤ) := by
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · rw [hsplit, hTe, Finset.sum_empty, add_zero, hvy]
    have hlt : padicValRat 2 (F y) < padicValRat 2 (∑ i ∈ T, F i) := by
      apply padicValRat.lt_sum_of_lt hTne _ hFpos
      intro i hi
      have hiI := Finset.mem_erase.mp hi
      have hi1 : 1 ≤ i := le_trans hc (Finset.mem_Icc.mp hiI.2).1
      have hFi : F i = ((i : ℕ) : ℚ)⁻¹ := by simp only [F, max_eq_left hi1]
      rw [hFy, hFi, hvy, padicValRat.inv, padicValRat.of_nat]
      have hle := hmax i hiI.2
      have hneq : padicValNat 2 i ≠ k := by
        intro heq
        exact hiI.1 (two_adic_max_unique c d y i hc hy hiI.2 heq.symm hmax).symm
      have : padicValNat 2 i < k := lt_of_le_of_ne hle hneq
      omega
    have hTpos : 0 < ∑ i ∈ T, F i := Finset.sum_pos (fun i _ => hFpos i) hTne
    rw [hsplit, hFT, ← hvy]
    apply padicValRat.add_eq_of_lt (by positivity) hypos.ne' hTpos.ne'
    rw [← hFy]; exact hlt
  exact padicValNat_den_of_val _ k hv

theorem window_Icc {a k : ℕ} (hk : 0<k) :
    window a k = ∑ x ∈ Finset.Icc a (a+k-1), ((x:ℕ):ℚ)⁻¹ := by
  have same : Finset.Icc a (a+k-1) = Finset.Ico a (a+k) := by
    ext x
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [same,Finset.sum_Ico_eq_sum_range,window_sum]
  simp

def meets (a k m : ℕ) : Prop := ∃ x ∈ Finset.Icc a (a+k-1), m ∣ x

theorem dyadic_window {a u e : ℕ} (ha : 0<a) (hu : 0<u) :
    meets a u (2^e) ↔ e ≤ padicValNat 2 (window a u).den := by
  obtain ⟨y,hy,eq,mx⟩ := two_adic_den_interval a (a+u-1) ha (by omega)
  rw [window_Icc hu,eq]
  constructor
  · rintro ⟨x,hx,div⟩
    have xpos := (Finset.mem_Icc.mp hx).1
    exact ((Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (by omega : x≠0)).mp div).trans (mx x hx)
  · intro h
    exact ⟨y,hy,(pow_dvd_pow 2 h).trans pow_padicValNat_dvd⟩

theorem dyadic_match {a u c v n : ℕ} (ha : 0<a) (hu : 0<u) (hc : 0<c) (hv : 0<v)
    (hit : window a u + window c v = n) (e : ℕ) :
    meets a u (2^e) ↔ meets c v (2^e) := by
  have eq : (window a u).den = (window c v).den := by
    have h : window a u = -(window c v) + (n:ℤ) := by push_cast; linarith
    rw [h,Rat.add_intCast_den,Rat.den_neg_eq_den]
  rw [dyadic_window ha hu,dyadic_window hc hv,eq]

theorem meets_of_length {a k m : ℕ} (ha : 0 < a) (hm : 0 < m) (enough : m ≤ k) : meets a k m := by
  let t := m*((a-1)/m+1)
  have split := Nat.div_add_mod (a-1) m
  have rem := Nat.mod_lt (a-1) hm
  have eq : t = m*((a-1)/m)+m := by dsimp [t]; ring
  exact ⟨t,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,dvd_mul_right ..⟩

/-- A complete classification for lengths below 2^e simultaneously applies
whenever either interval avoids all multiples of 2^e. -/
theorem classification_or_both_meet {a u c v n e : ℕ} (ha : 0<a) (ac : a≤c)
    (hu : 0<u) (hv : 0<v) (hit : window a u + window c v = n)
    (classified : u < 2^e → v < 2^e → known a u c v) :
    known a u c v ∨ (meets a u (2^e) ∧ meets c v (2^e)) := by
  have hc : 0<c := by omega
  have eq := dyadic_match ha hu hc hv hit e
  by_cases yes : meets a u (2^e)
  · exact Or.inr ⟨yes,eq.mp yes⟩
  · have no := fun h => yes (eq.mpr h)
    exact Or.inl (classified (lt_of_not_ge (fun h => yes (meets_of_length ha (by positivity) h)))
      (lt_of_not_ge (fun h => no (meets_of_length hc (by positivity) h))))

end HarmonicIntervals
#print axioms HarmonicIntervals.classification_or_both_meet
