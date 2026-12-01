import OMAStatements.S_oeis_a302987

/-! Verified binary powers and Lucas–Pratt certificates. The two generic
verifier lemmas are adapted from the A402459.R1.H1 and Erdős 473 proofs
in the Left to Solve library. The exponent bound is a parameter. -/
namespace OrdowskiPrimes.Certificates
def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e = 0 then 1 % m
    else ((residue m a k (e / 2)) ^ 2 * (if e % 2 = 1 then a else 1)) % m

lemma cast_residue (m a : ℕ) : ∀ k e, e < 2 ^ k →
    (residue m a k e : ZMod m) = (a : ZMod m) ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have hz : e = 0 := by simpa using he
    simp [residue, hz, ZMod.natCast_mod]
  | succ k ih =>
    intro e he
    rw [pow_succ] at he
    have hd : e / 2 < 2 ^ k := by omega
    by_cases hz : e = 0
    · simp [residue, hz, ZMod.natCast_mod]
    rw [residue, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hd, ← pow_mul]
    by_cases h : e % 2 = 1
    · rw [if_pos h, ← pow_succ, show e / 2 * 2 + 1 = e by omega]
    · rw [if_neg h, Nat.cast_one, mul_one, show e / 2 * 2 = e by omega]

lemma certify (fuel p a : ℕ) (fs : List ℕ) (hfs : ∀ q ∈ fs, q.Prime)
    (h : fs.prod = p - 1 ∧ p - 1 < 2 ^ fuel ∧ residue p a fuel (p - 1) = 1 ∧
      fs.all (fun q => decide (residue p a fuel ((p - 1) / q) % p ≠ 1 % p)) = true) :
    p.Prime := by
  rcases h with ⟨hprod, hbound, hfull, hparts⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_residue _ _ _ _ hbound, hfull, Nat.cast_one]
  · intro q hq hd
    rw [← hprod] at hd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hfs r hr)).mp hqr
    subst r
    have hn := of_decide_eq_true ((List.all_eq_true.mp hparts) q hr)
    intro one
    apply hn
    apply (ZMod.natCast_eq_natCast_iff' _ 1 p).mp
    rw [cast_residue _ _ _ _ ((Nat.div_le_self _ q).trans_lt hbound), one, Nat.cast_one]


lemma membership (fuel p : ℕ) (prime : p.Prime) (bound : p < 2^fuel)
    (h : (residue (p+3) 3 fuel p+3) % (p+3)=0) : p ∈ OMA.S_oeis_a302987.S := by
  refine ⟨prime,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  have hd := Nat.dvd_of_mod_eq_zero h
  have hc := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hc ⊢
  simpa only [cast_residue (p+3) 3 fuel p bound,Nat.cast_ofNat] using hc
end OrdowskiPrimes.Certificates
#print axioms OrdowskiPrimes.Certificates.membership
