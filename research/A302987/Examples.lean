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


namespace OrdowskiPrimes.Verified
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem prime_2003 : Nat.Prime 2003 := by
  apply certify 11 2003 5 [2, 7, 11, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2011 : Nat.Prime 2011 := by
  apply certify 11 2011 3 [2, 3, 5, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2027 : Nat.Prime 2027 := by
  apply certify 11 2027 2 [2, 1013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · decide

private theorem prime_2083 : Nat.Prime 2083 := by
  apply certify 12 2083 2 [2, 3, 347]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2099 : Nat.Prime 2099 := by
  apply certify 12 2099 2 [2, 1049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · decide

private theorem prime_2113 : Nat.Prime 2113 := by
  apply certify 12 2113 5 [2, 2, 2, 2, 2, 2, 3, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2129 : Nat.Prime 2129 := by
  apply certify 12 2129 3 [2, 2, 2, 2, 7, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2141 : Nat.Prime 2141 := by
  apply certify 12 2141 2 [2, 2, 5, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2143 : Nat.Prime 2143 := by
  apply certify 12 2143 3 [2, 3, 3, 7, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2153 : Nat.Prime 2153 := by
  apply certify 12 2153 3 [2, 2, 2, 269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2203 : Nat.Prime 2203 := by
  apply certify 12 2203 5 [2, 3, 367]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2221 : Nat.Prime 2221 := by
  apply certify 12 2221 2 [2, 2, 3, 5, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2237 : Nat.Prime 2237 := by
  apply certify 12 2237 2 [2, 2, 13, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2239 : Nat.Prime 2239 := by
  apply certify 12 2239 3 [2, 3, 373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2243 : Nat.Prime 2243 := by
  apply certify 12 2243 2 [2, 19, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2269 : Nat.Prime 2269 := by
  apply certify 12 2269 2 [2, 2, 3, 3, 3, 3, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2273 : Nat.Prime 2273 := by
  apply certify 12 2273 3 [2, 2, 2, 2, 2, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2293 : Nat.Prime 2293 := by
  apply certify 12 2293 2 [2, 2, 3, 191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2297 : Nat.Prime 2297 := by
  apply certify 12 2297 5 [2, 2, 2, 7, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2309 : Nat.Prime 2309 := by
  apply certify 12 2309 2 [2, 2, 577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2311 : Nat.Prime 2311 := by
  apply certify 12 2311 3 [2, 3, 5, 7, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2339 : Nat.Prime 2339 := by
  apply certify 12 2339 2 [2, 7, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2341 : Nat.Prime 2341 := by
  apply certify 12 2341 7 [2, 2, 3, 3, 5, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2347 : Nat.Prime 2347 := by
  apply certify 12 2347 3 [2, 3, 17, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2389 : Nat.Prime 2389 := by
  apply certify 12 2389 2 [2, 2, 3, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2393 : Nat.Prime 2393 := by
  apply certify 12 2393 3 [2, 2, 2, 13, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2399 : Nat.Prime 2399 := by
  apply certify 12 2399 11 [2, 11, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2423 : Nat.Prime 2423 := by
  apply certify 12 2423 5 [2, 7, 173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2447 : Nat.Prime 2447 := by
  apply certify 12 2447 5 [2, 1223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · decide

private theorem prime_2467 : Nat.Prime 2467 := by
  apply certify 12 2467 2 [2, 3, 3, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2473 : Nat.Prime 2473 := by
  apply certify 12 2473 5 [2, 2, 2, 3, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2477 : Nat.Prime 2477 := by
  apply certify 12 2477 2 [2, 2, 619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2503 : Nat.Prime 2503 := by
  apply certify 12 2503 3 [2, 3, 3, 139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2543 : Nat.Prime 2543 := by
  apply certify 12 2543 5 [2, 31, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2549 : Nat.Prime 2549 := by
  apply certify 12 2549 2 [2, 2, 7, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2551 : Nat.Prime 2551 := by
  apply certify 12 2551 6 [2, 3, 5, 5, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2557 : Nat.Prime 2557 := by
  apply certify 12 2557 2 [2, 2, 3, 3, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2579 : Nat.Prime 2579 := by
  apply certify 12 2579 2 [2, 1289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · decide

private theorem prime_2593 : Nat.Prime 2593 := by
  apply certify 12 2593 7 [2, 2, 2, 2, 2, 3, 3, 3, 3]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2633 : Nat.Prime 2633 := by
  apply certify 12 2633 3 [2, 2, 2, 7, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2647 : Nat.Prime 2647 := by
  apply certify 12 2647 3 [2, 3, 3, 3, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2677 : Nat.Prime 2677 := by
  apply certify 12 2677 2 [2, 2, 3, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2683 : Nat.Prime 2683 := by
  apply certify 12 2683 2 [2, 3, 3, 149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2693 : Nat.Prime 2693 := by
  apply certify 12 2693 2 [2, 2, 673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2699 : Nat.Prime 2699 := by
  apply certify 12 2699 2 [2, 19, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2719 : Nat.Prime 2719 := by
  apply certify 12 2719 3 [2, 3, 3, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2731 : Nat.Prime 2731 := by
  apply certify 12 2731 3 [2, 3, 5, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2753 : Nat.Prime 2753 := by
  apply certify 12 2753 3 [2, 2, 2, 2, 2, 2, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2819 : Nat.Prime 2819 := by
  apply certify 12 2819 2 [2, 1409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · decide

private theorem prime_2903 : Nat.Prime 2903 := by
  apply certify 12 2903 5 [2, 1451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · decide

private theorem prime_2953 : Nat.Prime 2953 := by
  apply certify 12 2953 13 [2, 2, 2, 3, 3, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2957 : Nat.Prime 2957 := by
  apply certify 12 2957 2 [2, 2, 739]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3001 : Nat.Prime 3001 := by
  apply certify 12 3001 14 [2, 2, 2, 3, 5, 5, 5]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3049 : Nat.Prime 3049 := by
  apply certify 12 3049 11 [2, 2, 2, 3, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3163 : Nat.Prime 3163 := by
  apply certify 12 3163 3 [2, 3, 17, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3167 : Nat.Prime 3167 := by
  apply certify 12 3167 5 [2, 1583]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · decide

private theorem prime_3169 : Nat.Prime 3169 := by
  apply certify 12 3169 7 [2, 2, 2, 2, 2, 3, 3, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3181 : Nat.Prime 3181 := by
  apply certify 12 3181 7 [2, 2, 3, 5, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3187 : Nat.Prime 3187 := by
  apply certify 12 3187 2 [2, 3, 3, 3, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3191 : Nat.Prime 3191 := by
  apply certify 12 3191 11 [2, 5, 11, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3229 : Nat.Prime 3229 := by
  apply certify 12 3229 6 [2, 2, 3, 269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3259 : Nat.Prime 3259 := by
  apply certify 12 3259 3 [2, 3, 3, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3299 : Nat.Prime 3299 := by
  apply certify 12 3299 2 [2, 17, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3323 : Nat.Prime 3323 := by
  apply certify 12 3323 2 [2, 11, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3347 : Nat.Prime 3347 := by
  apply certify 12 3347 2 [2, 7, 239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3373 : Nat.Prime 3373 := by
  apply certify 12 3373 5 [2, 2, 3, 281]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3391 : Nat.Prime 3391 := by
  apply certify 12 3391 3 [2, 3, 5, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3463 : Nat.Prime 3463 := by
  apply certify 12 3463 3 [2, 3, 577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3467 : Nat.Prime 3467 := by
  apply certify 12 3467 2 [2, 1733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · decide

private theorem prime_3491 : Nat.Prime 3491 := by
  apply certify 12 3491 2 [2, 5, 349]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3511 : Nat.Prime 3511 := by
  apply certify 12 3511 7 [2, 3, 3, 3, 5, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3527 : Nat.Prime 3527 := by
  apply certify 12 3527 5 [2, 41, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3547 : Nat.Prime 3547 := by
  apply certify 12 3547 2 [2, 3, 3, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3607 : Nat.Prime 3607 := by
  apply certify 12 3607 5 [2, 3, 601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3631 : Nat.Prime 3631 := by
  apply certify 12 3631 15 [2, 3, 5, 11, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3701 : Nat.Prime 3701 := by
  apply certify 12 3701 2 [2, 2, 5, 5, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3709 : Nat.Prime 3709 := by
  apply certify 12 3709 2 [2, 2, 3, 3, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3719 : Nat.Prime 3719 := by
  apply certify 12 3719 7 [2, 11, 13, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3733 : Nat.Prime 3733 := by
  apply certify 12 3733 2 [2, 2, 3, 311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3767 : Nat.Prime 3767 := by
  apply certify 12 3767 5 [2, 7, 269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3779 : Nat.Prime 3779 := by
  apply certify 12 3779 2 [2, 1889]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · decide

private theorem prime_3803 : Nat.Prime 3803 := by
  apply certify 12 3803 2 [2, 1901]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · norm_num
  · decide

private theorem prime_3823 : Nat.Prime 3823 := by
  apply certify 12 3823 3 [2, 3, 7, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3833 : Nat.Prime 3833 := by
  apply certify 12 3833 3 [2, 2, 2, 479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3847 : Nat.Prime 3847 := by
  apply certify 12 3847 5 [2, 3, 641]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3907 : Nat.Prime 3907 := by
  apply certify 12 3907 2 [2, 3, 3, 7, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4049 : Nat.Prime 4049 := by
  apply certify 12 4049 3 [2, 2, 2, 2, 11, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4093 : Nat.Prime 4093 := by
  apply certify 12 4093 2 [2, 2, 3, 11, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4157 : Nat.Prime 4157 := by
  apply certify 13 4157 2 [2, 2, 1039]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4231 : Nat.Prime 4231 := by
  apply certify 13 4231 3 [2, 3, 3, 5, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4253 : Nat.Prime 4253 := by
  apply certify 13 4253 2 [2, 2, 1063]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4259 : Nat.Prime 4259 := by
  apply certify 13 4259 2 [2, 2129]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_2129
  · decide

private theorem prime_4261 : Nat.Prime 4261 := by
  apply certify 13 4261 2 [2, 2, 3, 5, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4297 : Nat.Prime 4297 := by
  apply certify 13 4297 5 [2, 2, 2, 3, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4349 : Nat.Prime 4349 := by
  apply certify 13 4349 2 [2, 2, 1087]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4373 : Nat.Prime 4373 := by
  apply certify 13 4373 2 [2, 2, 1093]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4397 : Nat.Prime 4397 := by
  apply certify 13 4397 2 [2, 2, 7, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4423 : Nat.Prime 4423 := by
  apply certify 13 4423 3 [2, 3, 11, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4481 : Nat.Prime 4481 := by
  apply certify 13 4481 3 [2, 2, 2, 2, 2, 2, 2, 5, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4507 : Nat.Prime 4507 := by
  apply certify 13 4507 2 [2, 3, 751]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4561 : Nat.Prime 4561 := by
  apply certify 13 4561 11 [2, 2, 2, 2, 3, 5, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4621 : Nat.Prime 4621 := by
  apply certify 13 4621 2 [2, 2, 3, 5, 7, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4679 : Nat.Prime 4679 := by
  apply certify 13 4679 11 [2, 2339]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_2339
  · decide

private theorem prime_4729 : Nat.Prime 4729 := by
  apply certify 13 4729 17 [2, 2, 2, 3, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4787 : Nat.Prime 4787 := by
  apply certify 13 4787 2 [2, 2393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_2393
  · decide

private theorem prime_4871 : Nat.Prime 4871 := by
  apply certify 13 4871 11 [2, 5, 487]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4909 : Nat.Prime 4909 := by
  apply certify 13 4909 6 [2, 2, 3, 409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4999 : Nat.Prime 4999 := by
  apply certify 13 4999 3 [2, 3, 7, 7, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5003 : Nat.Prime 5003 := by
  apply certify 13 5003 2 [2, 41, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5051 : Nat.Prime 5051 := by
  apply certify 13 5051 2 [2, 5, 5, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5077 : Nat.Prime 5077 := by
  apply certify 13 5077 2 [2, 2, 3, 3, 3, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5081 : Nat.Prime 5081 := by
  apply certify 13 5081 3 [2, 2, 2, 5, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5189 : Nat.Prime 5189 := by
  apply certify 13 5189 2 [2, 2, 1297]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5279 : Nat.Prime 5279 := by
  apply certify 13 5279 7 [2, 7, 13, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5281 : Nat.Prime 5281 := by
  apply certify 13 5281 7 [2, 2, 2, 2, 2, 3, 5, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5351 : Nat.Prime 5351 := by
  apply certify 13 5351 11 [2, 5, 5, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5381 : Nat.Prime 5381 := by
  apply certify 13 5381 3 [2, 2, 5, 269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5399 : Nat.Prime 5399 := by
  apply certify 13 5399 7 [2, 2699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_2699
  · decide

private theorem prime_5431 : Nat.Prime 5431 := by
  apply certify 13 5431 3 [2, 3, 5, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5573 : Nat.Prime 5573 := by
  apply certify 13 5573 2 [2, 2, 7, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5639 : Nat.Prime 5639 := by
  apply certify 13 5639 7 [2, 2819]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_2819
  · decide

private theorem prime_5659 : Nat.Prime 5659 := by
  apply certify 13 5659 2 [2, 3, 23, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5689 : Nat.Prime 5689 := by
  apply certify 13 5689 11 [2, 2, 2, 3, 3, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5711 : Nat.Prime 5711 := by
  apply certify 13 5711 19 [2, 5, 571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5783 : Nat.Prime 5783 := by
  apply certify 13 5783 7 [2, 7, 7, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5827 : Nat.Prime 5827 := by
  apply certify 13 5827 2 [2, 3, 971]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5851 : Nat.Prime 5851 := by
  apply certify 13 5851 2 [2, 3, 3, 5, 5, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5861 : Nat.Prime 5861 := by
  apply certify 13 5861 3 [2, 2, 5, 293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5903 : Nat.Prime 5903 := by
  apply certify 13 5903 5 [2, 13, 227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_5987 : Nat.Prime 5987 := by
  apply certify 13 5987 2 [2, 41, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6029 : Nat.Prime 6029 := by
  apply certify 13 6029 2 [2, 2, 11, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6133 : Nat.Prime 6133 := by
  apply certify 13 6133 5 [2, 2, 3, 7, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6173 : Nat.Prime 6173 := by
  apply certify 13 6173 2 [2, 2, 1543]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6211 : Nat.Prime 6211 := by
  apply certify 13 6211 2 [2, 3, 3, 3, 5, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6217 : Nat.Prime 6217 := by
  apply certify 13 6217 5 [2, 2, 2, 3, 7, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6263 : Nat.Prime 6263 := by
  apply certify 13 6263 5 [2, 31, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6269 : Nat.Prime 6269 := by
  apply certify 13 6269 2 [2, 2, 1567]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6311 : Nat.Prime 6311 := by
  apply certify 13 6311 7 [2, 5, 631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6323 : Nat.Prime 6323 := by
  apply certify 13 6323 2 [2, 29, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6451 : Nat.Prime 6451 := by
  apply certify 13 6451 3 [2, 3, 5, 5, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6481 : Nat.Prime 6481 := by
  apply certify 13 6481 7 [2, 2, 2, 2, 3, 3, 3, 3, 5]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6547 : Nat.Prime 6547 := by
  apply certify 13 6547 2 [2, 3, 1091]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6563 : Nat.Prime 6563 := by
  apply certify 13 6563 5 [2, 17, 193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6571 : Nat.Prime 6571 := by
  apply certify 13 6571 3 [2, 3, 3, 5, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6599 : Nat.Prime 6599 := by
  apply certify 13 6599 13 [2, 3299]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_3299
  · decide

private theorem prime_6781 : Nat.Prime 6781 := by
  apply certify 13 6781 2 [2, 2, 3, 5, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6823 : Nat.Prime 6823 := by
  apply certify 13 6823 3 [2, 3, 3, 379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6917 : Nat.Prime 6917 := by
  apply certify 13 6917 2 [2, 2, 7, 13, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6983 : Nat.Prime 6983 := by
  apply certify 13 6983 5 [2, 3491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_3491
  · decide

private theorem prime_6997 : Nat.Prime 6997 := by
  apply certify 13 6997 5 [2, 2, 3, 11, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7013 : Nat.Prime 7013 := by
  apply certify 13 7013 2 [2, 2, 1753]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7039 : Nat.Prime 7039 := by
  apply certify 13 7039 3 [2, 3, 3, 17, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7121 : Nat.Prime 7121 := by
  apply certify 13 7121 3 [2, 2, 2, 2, 5, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7129 : Nat.Prime 7129 := by
  apply certify 13 7129 7 [2, 2, 2, 3, 3, 3, 3, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7151 : Nat.Prime 7151 := by
  apply certify 13 7151 7 [2, 5, 5, 11, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7243 : Nat.Prime 7243 := by
  apply certify 13 7243 2 [2, 3, 17, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7309 : Nat.Prime 7309 := by
  apply certify 13 7309 6 [2, 2, 3, 3, 7, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7321 : Nat.Prime 7321 := by
  apply certify 13 7321 7 [2, 2, 2, 3, 5, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7331 : Nat.Prime 7331 := by
  apply certify 13 7331 2 [2, 5, 733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7451 : Nat.Prime 7451 := by
  apply certify 13 7451 2 [2, 5, 5, 149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7561 : Nat.Prime 7561 := by
  apply certify 13 7561 13 [2, 2, 2, 3, 3, 3, 5, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7573 : Nat.Prime 7573 := by
  apply certify 13 7573 2 [2, 2, 3, 631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7603 : Nat.Prime 7603 := by
  apply certify 13 7603 2 [2, 3, 7, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7621 : Nat.Prime 7621 := by
  apply certify 13 7621 2 [2, 2, 3, 5, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7717 : Nat.Prime 7717 := by
  apply certify 13 7717 2 [2, 2, 3, 643]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7789 : Nat.Prime 7789 := by
  apply certify 13 7789 2 [2, 2, 3, 11, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7793 : Nat.Prime 7793 := by
  apply certify 13 7793 3 [2, 2, 2, 2, 487]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7883 : Nat.Prime 7883 := by
  apply certify 13 7883 2 [2, 7, 563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7901 : Nat.Prime 7901 := by
  apply certify 13 7901 2 [2, 2, 5, 5, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7937 : Nat.Prime 7937 := by
  apply certify 13 7937 3 [2, 2, 2, 2, 2, 2, 2, 2, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8111 : Nat.Prime 8111 := by
  apply certify 13 8111 11 [2, 5, 811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8191 : Nat.Prime 8191 := by
  apply certify 13 8191 17 [2, 3, 3, 5, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8219 : Nat.Prime 8219 := by
  apply certify 14 8219 2 [2, 7, 587]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8291 : Nat.Prime 8291 := by
  apply certify 14 8291 2 [2, 5, 829]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8353 : Nat.Prime 8353 := by
  apply certify 14 8353 5 [2, 2, 2, 2, 2, 3, 3, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8627 : Nat.Prime 8627 := by
  apply certify 14 8627 2 [2, 19, 227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8681 : Nat.Prime 8681 := by
  apply certify 14 8681 15 [2, 2, 2, 5, 7, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8689 : Nat.Prime 8689 := by
  apply certify 14 8689 13 [2, 2, 2, 2, 3, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8707 : Nat.Prime 8707 := by
  apply certify 14 8707 5 [2, 3, 1451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8741 : Nat.Prime 8741 := by
  apply certify 14 8741 2 [2, 2, 5, 19, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8821 : Nat.Prime 8821 := by
  apply certify 14 8821 2 [2, 2, 3, 3, 5, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8929 : Nat.Prime 8929 := by
  apply certify 14 8929 11 [2, 2, 2, 2, 2, 3, 3, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_9157 : Nat.Prime 9157 := by
  apply certify 14 9157 6 [2, 2, 3, 7, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_9173 : Nat.Prime 9173 := by
  apply certify 14 9173 2 [2, 2, 2293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2293
  · decide

private theorem prime_9281 : Nat.Prime 9281 := by
  apply certify 14 9281 3 [2, 2, 2, 2, 2, 2, 5, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_9293 : Nat.Prime 9293 := by
  apply certify 14 9293 2 [2, 2, 23, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_9521 : Nat.Prime 9521 := by
  apply certify 14 9521 3 [2, 2, 2, 2, 5, 7, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_9623 : Nat.Prime 9623 := by
  apply certify 14 9623 5 [2, 17, 283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_9769 : Nat.Prime 9769 := by
  apply certify 14 9769 13 [2, 2, 2, 3, 11, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_9967 : Nat.Prime 9967 := by
  apply certify 14 9967 3 [2, 3, 11, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_10039 : Nat.Prime 10039 := by
  apply certify 14 10039 3 [2, 3, 7, 239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_10151 : Nat.Prime 10151 := by
  apply certify 14 10151 7 [2, 5, 5, 7, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_10181 : Nat.Prime 10181 := by
  apply certify 14 10181 2 [2, 2, 5, 509]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_10243 : Nat.Prime 10243 := by
  apply certify 14 10243 7 [2, 3, 3, 569]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_10247 : Nat.Prime 10247 := by
  apply certify 14 10247 5 [2, 47, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_10639 : Nat.Prime 10639 := by
  apply certify 14 10639 6 [2, 3, 3, 3, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_10687 : Nat.Prime 10687 := by
  apply certify 14 10687 5 [2, 3, 13, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_10709 : Nat.Prime 10709 := by
  apply certify 14 10709 2 [2, 2, 2677]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2677
  · decide

private theorem prime_10973 : Nat.Prime 10973 := by
  apply certify 14 10973 2 [2, 2, 13, 211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_11057 : Nat.Prime 11057 := by
  apply certify 14 11057 3 [2, 2, 2, 2, 691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_11171 : Nat.Prime 11171 := by
  apply certify 14 11171 2 [2, 5, 1117]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_11311 : Nat.Prime 11311 := by
  apply certify 14 11311 3 [2, 3, 5, 13, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_11369 : Nat.Prime 11369 := by
  apply certify 14 11369 3 [2, 2, 2, 7, 7, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_11467 : Nat.Prime 11467 := by
  apply certify 14 11467 5 [2, 3, 3, 7, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_11519 : Nat.Prime 11519 := by
  apply certify 14 11519 7 [2, 13, 443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_11719 : Nat.Prime 11719 := by
  apply certify 14 11719 6 [2, 3, 3, 3, 7, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_11959 : Nat.Prime 11959 := by
  apply certify 14 11959 3 [2, 3, 1993]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_11969 : Nat.Prime 11969 := by
  apply certify 14 11969 3 [2, 2, 2, 2, 2, 2, 11, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_11971 : Nat.Prime 11971 := by
  apply certify 14 11971 10 [2, 3, 3, 5, 7, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_12007 : Nat.Prime 12007 := by
  apply certify 14 12007 13 [2, 3, 3, 23, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_12097 : Nat.Prime 12097 := by
  apply certify 14 12097 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_12281 : Nat.Prime 12281 := by
  apply certify 14 12281 3 [2, 2, 2, 5, 307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_12527 : Nat.Prime 12527 := by
  apply certify 14 12527 5 [2, 6263]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_6263
  · decide

private theorem prime_12539 : Nat.Prime 12539 := by
  apply certify 14 12539 2 [2, 6269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_6269
  · decide

private theorem prime_12689 : Nat.Prime 12689 := by
  apply certify 14 12689 3 [2, 2, 2, 2, 13, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_12853 : Nat.Prime 12853 := by
  apply certify 14 12853 5 [2, 2, 3, 3, 3, 7, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_12917 : Nat.Prime 12917 := by
  apply certify 14 12917 2 [2, 2, 3229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3229
  · decide

private theorem prime_12973 : Nat.Prime 12973 := by
  apply certify 14 12973 14 [2, 2, 3, 23, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_13001 : Nat.Prime 13001 := by
  apply certify 14 13001 3 [2, 2, 2, 5, 5, 5, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_13249 : Nat.Prime 13249 := by
  apply certify 14 13249 7 [2, 2, 2, 2, 2, 2, 3, 3, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_13417 : Nat.Prime 13417 := by
  apply certify 14 13417 5 [2, 2, 2, 3, 13, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_13477 : Nat.Prime 13477 := by
  apply certify 14 13477 2 [2, 2, 3, 1123]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_13901 : Nat.Prime 13901 := by
  apply certify 14 13901 2 [2, 2, 5, 5, 139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_13967 : Nat.Prime 13967 := by
  apply certify 14 13967 5 [2, 6983]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_6983
  · decide

private theorem prime_14407 : Nat.Prime 14407 := by
  apply certify 14 14407 19 [2, 3, 7, 7, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_14519 : Nat.Prime 14519 := by
  apply certify 14 14519 13 [2, 7, 17, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_14821 : Nat.Prime 14821 := by
  apply certify 14 14821 2 [2, 2, 3, 5, 13, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_14951 : Nat.Prime 14951 := by
  apply certify 14 14951 19 [2, 5, 5, 13, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_15031 : Nat.Prime 15031 := by
  apply certify 14 15031 3 [2, 3, 3, 5, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_15217 : Nat.Prime 15217 := by
  apply certify 14 15217 10 [2, 2, 2, 2, 3, 317]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_15319 : Nat.Prime 15319 := by
  apply certify 14 15319 3 [2, 3, 3, 23, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_15467 : Nat.Prime 15467 := by
  apply certify 14 15467 5 [2, 11, 19, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_15619 : Nat.Prime 15619 := by
  apply certify 14 15619 7 [2, 3, 19, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_15629 : Nat.Prime 15629 := by
  apply certify 14 15629 2 [2, 2, 3907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3907
  · decide

private theorem prime_15767 : Nat.Prime 15767 := by
  apply certify 14 15767 5 [2, 7883]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_7883
  · decide

private theorem prime_15803 : Nat.Prime 15803 := by
  apply certify 14 15803 2 [2, 7901]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_7901
  · decide

private theorem prime_15823 : Nat.Prime 15823 := by
  apply certify 14 15823 3 [2, 3, 3, 3, 293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_16223 : Nat.Prime 16223 := by
  apply certify 14 16223 5 [2, 8111]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_8111
  · decide

private theorem prime_16369 : Nat.Prime 16369 := by
  apply certify 14 16369 7 [2, 2, 2, 2, 3, 11, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_16381 : Nat.Prime 16381 := by
  apply certify 14 16381 2 [2, 2, 3, 3, 5, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_16573 : Nat.Prime 16573 := by
  apply certify 15 16573 2 [2, 2, 3, 1381]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_16633 : Nat.Prime 16633 := by
  apply certify 15 16633 15 [2, 2, 2, 3, 3, 3, 7, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_17053 : Nat.Prime 17053 := by
  apply certify 15 17053 2 [2, 2, 3, 7, 7, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_17159 : Nat.Prime 17159 := by
  apply certify 15 17159 7 [2, 23, 373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_17257 : Nat.Prime 17257 := by
  apply certify 15 17257 5 [2, 2, 2, 3, 719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_17359 : Nat.Prime 17359 := by
  apply certify 15 17359 3 [2, 3, 11, 263]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_17477 : Nat.Prime 17477 := by
  apply certify 15 17477 2 [2, 2, 17, 257]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_17569 : Nat.Prime 17569 := by
  apply certify 15 17569 11 [2, 2, 2, 2, 2, 3, 3, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_17579 : Nat.Prime 17579 := by
  apply certify 15 17579 2 [2, 11, 17, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_18229 : Nat.Prime 18229 := by
  apply certify 15 18229 2 [2, 2, 3, 7, 7, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_18433 : Nat.Prime 18433 := by
  apply certify 15 18433 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_18617 : Nat.Prime 18617 := by
  apply certify 15 18617 3 [2, 2, 2, 13, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_18671 : Nat.Prime 18671 := by
  apply certify 15 18671 7 [2, 5, 1867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_19319 : Nat.Prime 19319 := by
  apply certify 15 19319 11 [2, 13, 743]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_19609 : Nat.Prime 19609 := by
  apply certify 15 19609 13 [2, 2, 2, 3, 19, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_19777 : Nat.Prime 19777 := by
  apply certify 15 19777 11 [2, 2, 2, 2, 2, 2, 3, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_20107 : Nat.Prime 20107 := by
  apply certify 15 20107 2 [2, 3, 3, 1117]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_20177 : Nat.Prime 20177 := by
  apply certify 15 20177 3 [2, 2, 2, 2, 13, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_20333 : Nat.Prime 20333 := by
  apply certify 15 20333 3 [2, 2, 13, 17, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_20369 : Nat.Prime 20369 := by
  apply certify 15 20369 3 [2, 2, 2, 2, 19, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_20681 : Nat.Prime 20681 := by
  apply certify 15 20681 3 [2, 2, 2, 5, 11, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_21419 : Nat.Prime 21419 := by
  apply certify 15 21419 2 [2, 10709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_10709
  · decide

private theorem prime_21517 : Nat.Prime 21517 := by
  apply certify 15 21517 5 [2, 2, 3, 11, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_22031 : Nat.Prime 22031 := by
  apply certify 15 22031 7 [2, 5, 2203]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2203
  · decide

private theorem prime_22273 : Nat.Prime 22273 := by
  apply certify 15 22273 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_22651 : Nat.Prime 22651 := by
  apply certify 15 22651 3 [2, 3, 5, 5, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_22937 : Nat.Prime 22937 := by
  apply certify 15 22937 3 [2, 2, 2, 47, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_23021 : Nat.Prime 23021 := by
  apply certify 15 23021 2 [2, 2, 5, 1151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_23039 : Nat.Prime 23039 := by
  apply certify 15 23039 7 [2, 11519]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_11519
  · decide

private theorem prime_23057 : Nat.Prime 23057 := by
  apply certify 15 23057 5 [2, 2, 2, 2, 11, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_23773 : Nat.Prime 23773 := by
  apply certify 15 23773 5 [2, 2, 3, 7, 283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_23801 : Nat.Prime 23801 := by
  apply certify 15 23801 3 [2, 2, 2, 5, 5, 7, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_24133 : Nat.Prime 24133 := by
  apply certify 15 24133 6 [2, 2, 3, 2011]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2011
  · decide

private theorem prime_24533 : Nat.Prime 24533 := by
  apply certify 15 24533 2 [2, 2, 6133]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6133
  · decide

private theorem prime_26177 : Nat.Prime 26177 := by
  apply certify 15 26177 3 [2, 2, 2, 2, 2, 2, 409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_26879 : Nat.Prime 26879 := by
  apply certify 15 26879 13 [2, 89, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_27611 : Nat.Prime 27611 := by
  apply certify 15 27611 2 [2, 5, 11, 251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_29129 : Nat.Prime 29129 := by
  apply certify 15 29129 3 [2, 2, 2, 11, 331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_29311 : Nat.Prime 29311 := by
  apply certify 15 29311 3 [2, 3, 5, 977]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_29453 : Nat.Prime 29453 := by
  apply certify 15 29453 2 [2, 2, 37, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_30133 : Nat.Prime 30133 := by
  apply certify 15 30133 5 [2, 2, 3, 3, 3, 3, 3, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_30307 : Nat.Prime 30307 := by
  apply certify 15 30307 2 [2, 3, 5051]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5051
  · decide

private theorem prime_30881 : Nat.Prime 30881 := by
  apply certify 15 30881 3 [2, 2, 2, 2, 2, 5, 193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_31153 : Nat.Prime 31153 := by
  apply certify 15 31153 10 [2, 2, 2, 2, 3, 11, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_31259 : Nat.Prime 31259 := by
  apply certify 15 31259 2 [2, 15629]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_15629
  · decide

private theorem prime_32191 : Nat.Prime 32191 := by
  apply certify 15 32191 6 [2, 3, 5, 29, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_32377 : Nat.Prime 32377 := by
  apply certify 15 32377 5 [2, 2, 2, 3, 19, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_32561 : Nat.Prime 32561 := by
  apply certify 15 32561 6 [2, 2, 2, 2, 5, 11, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_35089 : Nat.Prime 35089 := by
  apply certify 16 35089 11 [2, 2, 2, 2, 3, 17, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_35099 : Nat.Prime 35099 := by
  apply certify 16 35099 2 [2, 7, 23, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_35159 : Nat.Prime 35159 := by
  apply certify 16 35159 11 [2, 17579]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_17579
  · decide

private theorem prime_35491 : Nat.Prime 35491 := by
  apply certify 16 35491 7 [2, 3, 5, 7, 13, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_35911 : Nat.Prime 35911 := by
  apply certify 16 35911 12 [2, 3, 3, 3, 5, 7, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_36061 : Nat.Prime 36061 := by
  apply certify 16 36061 2 [2, 2, 3, 5, 601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_36691 : Nat.Prime 36691 := by
  apply certify 16 36691 2 [2, 3, 5, 1223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_36713 : Nat.Prime 36713 := by
  apply certify 16 36713 3 [2, 2, 2, 13, 353]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_37549 : Nat.Prime 37549 := by
  apply certify 16 37549 2 [2, 2, 3, 3, 7, 149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_38039 : Nat.Prime 38039 := by
  apply certify 16 38039 7 [2, 7, 11, 13, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_38231 : Nat.Prime 38231 := by
  apply certify 16 38231 13 [2, 5, 3823]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3823
  · decide

private theorem prime_38639 : Nat.Prime 38639 := by
  apply certify 16 38639 29 [2, 19319]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_19319
  · decide

private theorem prime_38707 : Nat.Prime 38707 := by
  apply certify 16 38707 2 [2, 3, 6451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6451
  · decide

private theorem prime_39161 : Nat.Prime 39161 := by
  apply certify 16 39161 3 [2, 2, 2, 5, 11, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_39251 : Nat.Prime 39251 := by
  apply certify 16 39251 2 [2, 5, 5, 5, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_39409 : Nat.Prime 39409 := by
  apply certify 16 39409 7 [2, 2, 2, 2, 3, 821]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_39631 : Nat.Prime 39631 := by
  apply certify 16 39631 3 [2, 3, 5, 1321]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_40151 : Nat.Prime 40151 := by
  apply certify 16 40151 11 [2, 5, 5, 11, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_40487 : Nat.Prime 40487 := by
  apply certify 16 40487 5 [2, 31, 653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_40867 : Nat.Prime 40867 := by
  apply certify 16 40867 2 [2, 3, 7, 7, 139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_41357 : Nat.Prime 41357 := by
  apply certify 16 41357 2 [2, 2, 7, 7, 211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_41969 : Nat.Prime 41969 := by
  apply certify 16 41969 3 [2, 2, 2, 2, 43, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_43049 : Nat.Prime 43049 := by
  apply certify 16 43049 3 [2, 2, 2, 5381]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5381
  · decide

private theorem prime_43133 : Nat.Prime 43133 := by
  apply certify 16 43133 2 [2, 2, 41, 263]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_44017 : Nat.Prime 44017 := by
  apply certify 16 44017 11 [2, 2, 2, 2, 3, 7, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_44089 : Nat.Prime 44089 := by
  apply certify 16 44089 13 [2, 2, 2, 3, 11, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_45179 : Nat.Prime 45179 := by
  apply certify 16 45179 6 [2, 7, 7, 461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_45389 : Nat.Prime 45389 := by
  apply certify 16 45389 2 [2, 2, 7, 1621]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_45439 : Nat.Prime 45439 := by
  apply certify 16 45439 3 [2, 3, 7573]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_7573
  · decide

private theorem prime_51061 : Nat.Prime 51061 := by
  apply certify 16 51061 2 [2, 2, 3, 5, 23, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_52201 : Nat.Prime 52201 := by
  apply certify 16 52201 17 [2, 2, 2, 3, 3, 5, 5, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_52457 : Nat.Prime 52457 := by
  apply certify 16 52457 3 [2, 2, 2, 79, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_52859 : Nat.Prime 52859 := by
  apply certify 16 52859 6 [2, 13, 19, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_53819 : Nat.Prime 53819 := by
  apply certify 16 53819 2 [2, 71, 379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_56149 : Nat.Prime 56149 := by
  apply certify 16 56149 6 [2, 2, 3, 4679]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4679
  · decide

private theorem prime_56809 : Nat.Prime 56809 := by
  apply certify 16 56809 17 [2, 2, 2, 3, 3, 3, 263]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_58369 : Nat.Prime 58369 := by
  apply certify 16 58369 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_58711 : Nat.Prime 58711 := by
  apply certify 16 58711 6 [2, 3, 5, 19, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_59009 : Nat.Prime 59009 := by
  apply certify 16 59009 3 [2, 2, 2, 2, 2, 2, 2, 461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_59729 : Nat.Prime 59729 := by
  apply certify 16 59729 3 [2, 2, 2, 2, 3733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3733
  · decide

private theorem prime_60161 : Nat.Prime 60161 := by
  apply certify 16 60161 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_60811 : Nat.Prime 60811 := by
  apply certify 16 60811 2 [2, 3, 5, 2027]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2027
  · decide

private theorem prime_61559 : Nat.Prime 61559 := by
  apply certify 16 61559 7 [2, 7, 4397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_4397
  · decide

private theorem prime_61673 : Nat.Prime 61673 := by
  apply certify 16 61673 5 [2, 2, 2, 13, 593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_62137 : Nat.Prime 62137 := by
  apply certify 16 62137 7 [2, 2, 2, 3, 3, 863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_62873 : Nat.Prime 62873 := by
  apply certify 16 62873 3 [2, 2, 2, 29, 271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_63337 : Nat.Prime 63337 := by
  apply certify 16 63337 5 [2, 2, 2, 3, 7, 13, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_64609 : Nat.Prime 64609 := by
  apply certify 16 64609 35 [2, 2, 2, 2, 2, 3, 673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_65171 : Nat.Prime 65171 := by
  apply certify 16 65171 2 [2, 5, 7, 7, 7, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_65393 : Nat.Prime 65393 := by
  apply certify 16 65393 3 [2, 2, 2, 2, 61, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_66533 : Nat.Prime 66533 := by
  apply certify 17 66533 2 [2, 2, 16633]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_16633
  · decide

private theorem prime_70199 : Nat.Prime 70199 := by
  apply certify 17 70199 17 [2, 35099]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_35099
  · decide

private theorem prime_70841 : Nat.Prime 70841 := by
  apply certify 17 70841 3 [2, 2, 2, 5, 7, 11, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_72671 : Nat.Prime 72671 := by
  apply certify 17 72671 7 [2, 5, 13, 13, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_72953 : Nat.Prime 72953 := by
  apply certify 17 72953 3 [2, 2, 2, 11, 829]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_74071 : Nat.Prime 74071 := by
  apply certify 17 74071 14 [2, 3, 3, 5, 823]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_74353 : Nat.Prime 74353 := by
  apply certify 17 74353 5 [2, 2, 2, 2, 3, 1549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_75013 : Nat.Prime 75013 := by
  apply certify 17 75013 2 [2, 2, 3, 7, 19, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_75553 : Nat.Prime 75553 := by
  apply certify 17 75553 5 [2, 2, 2, 2, 2, 3, 787]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_76463 : Nat.Prime 76463 := by
  apply certify 17 76463 5 [2, 38231]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_38231
  · decide

private theorem prime_77171 : Nat.Prime 77171 := by
  apply certify 17 77171 2 [2, 5, 7717]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_7717
  · decide

private theorem prime_78691 : Nat.Prime 78691 := by
  apply certify 17 78691 7 [2, 3, 5, 43, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_78901 : Nat.Prime 78901 := by
  apply certify 17 78901 10 [2, 2, 3, 5, 5, 263]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_80657 : Nat.Prime 80657 := by
  apply certify 17 80657 3 [2, 2, 2, 2, 71, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_82007 : Nat.Prime 82007 := by
  apply certify 17 82007 5 [2, 131, 313]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_83563 : Nat.Prime 83563 := by
  apply certify 17 83563 2 [2, 3, 19, 733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_83639 : Nat.Prime 83639 := by
  apply certify 17 83639 19 [2, 19, 31, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_83939 : Nat.Prime 83939 := by
  apply certify 17 83939 2 [2, 41969]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_41969
  · decide

private theorem prime_84407 : Nat.Prime 84407 := by
  apply certify 17 84407 5 [2, 7, 6029]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6029
  · decide

private theorem prime_84463 : Nat.Prime 84463 := by
  apply certify 17 84463 5 [2, 3, 7, 2011]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2011
  · decide

private theorem prime_86069 : Nat.Prime 86069 := by
  apply certify 17 86069 2 [2, 2, 21517]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_21517
  · decide

private theorem prime_87313 : Nat.Prime 87313 := by
  apply certify 17 87313 5 [2, 2, 2, 2, 3, 17, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_87853 : Nat.Prime 87853 := by
  apply certify 17 87853 2 [2, 2, 3, 7321]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7321
  · decide

private theorem prime_87973 : Nat.Prime 87973 := by
  apply certify 17 87973 2 [2, 2, 3, 7331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7331
  · decide

private theorem prime_88069 : Nat.Prime 88069 := by
  apply certify 17 88069 2 [2, 2, 3, 41, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_88397 : Nat.Prime 88397 := by
  apply certify 17 88397 2 [2, 2, 7, 7, 11, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_88427 : Nat.Prime 88427 := by
  apply certify 17 88427 2 [2, 13, 19, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_90359 : Nat.Prime 90359 := by
  apply certify 17 90359 11 [2, 45179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_45179
  · decide

private theorem prime_92821 : Nat.Prime 92821 := by
  apply certify 17 92821 6 [2, 2, 3, 5, 7, 13, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_93131 : Nat.Prime 93131 := by
  apply certify 17 93131 6 [2, 5, 67, 139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_94207 : Nat.Prime 94207 := by
  apply certify 17 94207 6 [2, 3, 7, 2243]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2243
  · decide

private theorem prime_94613 : Nat.Prime 94613 := by
  apply certify 17 94613 3 [2, 2, 7, 31, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_94949 : Nat.Prime 94949 := by
  apply certify 17 94949 2 [2, 2, 7, 3391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3391
  · decide

private theorem prime_97241 : Nat.Prime 97241 := by
  apply certify 17 97241 3 [2, 2, 2, 5, 11, 13, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_97607 : Nat.Prime 97607 := by
  apply certify 17 97607 5 [2, 37, 1319]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_99581 : Nat.Prime 99581 := by
  apply certify 17 99581 2 [2, 2, 5, 13, 383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_100237 : Nat.Prime 100237 := by
  apply certify 17 100237 5 [2, 2, 3, 8353]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8353
  · decide

private theorem prime_100493 : Nat.Prime 100493 := by
  apply certify 17 100493 2 [2, 2, 7, 37, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_103333 : Nat.Prime 103333 := by
  apply certify 17 103333 2 [2, 2, 3, 79, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_111799 : Nat.Prime 111799 := by
  apply certify 17 111799 7 [2, 3, 3, 6211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6211
  · decide

private theorem prime_117191 : Nat.Prime 117191 := by
  apply certify 17 117191 7 [2, 5, 11719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_11719
  · decide

private theorem prime_124121 : Nat.Prime 124121 := by
  apply certify 17 124121 3 [2, 2, 2, 5, 29, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_127481 : Nat.Prime 127481 := by
  apply certify 17 127481 3 [2, 2, 2, 5, 3187]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3187
  · decide

private theorem prime_130079 : Nat.Prime 130079 := by
  apply certify 17 130079 11 [2, 13, 5003]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5003
  · decide

private theorem prime_130787 : Nat.Prime 130787 := by
  apply certify 17 130787 2 [2, 65393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_65393
  · decide

private theorem prime_130981 : Nat.Prime 130981 := by
  apply certify 17 130981 6 [2, 2, 3, 5, 37, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_131909 : Nat.Prime 131909 := by
  apply certify 18 131909 2 [2, 2, 7, 7, 673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_138157 : Nat.Prime 138157 := by
  apply certify 18 138157 2 [2, 2, 3, 29, 397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_138493 : Nat.Prime 138493 := by
  apply certify 18 138493 2 [2, 2, 3, 3, 3847]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3847
  · decide

private theorem prime_151091 : Nat.Prime 151091 := by
  apply certify 18 151091 2 [2, 5, 29, 521]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_152791 : Nat.Prime 152791 := by
  apply certify 18 152791 3 [2, 3, 5, 11, 463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_154127 : Nat.Prime 154127 := by
  apply certify 18 154127 5 [2, 7, 101, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_155299 : Nat.Prime 155299 := by
  apply certify 18 155299 3 [2, 3, 11, 13, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_158617 : Nat.Prime 158617 := by
  apply certify 18 158617 5 [2, 2, 2, 3, 3, 2203]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2203
  · decide

private theorem prime_160753 : Nat.Prime 160753 := by
  apply certify 18 160753 5 [2, 2, 2, 2, 3, 17, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_165449 : Nat.Prime 165449 := by
  apply certify 18 165449 3 [2, 2, 2, 20681]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_20681
  · decide

private theorem prime_167611 : Nat.Prime 167611 := by
  apply certify 18 167611 2 [2, 3, 5, 37, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_171697 : Nat.Prime 171697 := by
  apply certify 18 171697 15 [2, 2, 2, 2, 3, 7, 7, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_172153 : Nat.Prime 172153 := by
  apply certify 18 172153 5 [2, 2, 2, 3, 3, 3, 797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_173671 : Nat.Prime 173671 := by
  apply certify 18 173671 3 [2, 3, 5, 7, 827]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_173729 : Nat.Prime 173729 := by
  apply certify 18 173729 3 [2, 2, 2, 2, 2, 61, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_176357 : Nat.Prime 176357 := by
  apply certify 18 176357 2 [2, 2, 44089]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_44089
  · decide

private theorem prime_176921 : Nat.Prime 176921 := by
  apply certify 18 176921 6 [2, 2, 2, 5, 4423]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4423
  · decide

private theorem prime_180259 : Nat.Prime 180259 := by
  apply certify 18 180259 2 [2, 3, 13, 2311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2311
  · decide

private theorem prime_182599 : Nat.Prime 182599 := by
  apply certify 18 182599 3 [2, 3, 13, 2341]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2341
  · decide

private theorem prime_186601 : Nat.Prime 186601 := by
  apply certify 18 186601 19 [2, 2, 2, 3, 5, 5, 311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_190409 : Nat.Prime 190409 := by
  apply certify 18 190409 3 [2, 2, 2, 23801]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_23801
  · decide

private theorem prime_194483 : Nat.Prime 194483 := by
  apply certify 18 194483 2 [2, 97241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_97241
  · decide

private theorem prime_195691 : Nat.Prime 195691 := by
  apply certify 18 195691 3 [2, 3, 5, 11, 593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_197713 : Nat.Prime 197713 := by
  apply certify 18 197713 5 [2, 2, 2, 2, 3, 3, 1373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_200363 : Nat.Prime 200363 := by
  apply certify 18 200363 2 [2, 17, 71, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_209659 : Nat.Prime 209659 := by
  apply certify 18 209659 2 [2, 3, 83, 421]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_213281 : Nat.Prime 213281 := by
  apply certify 18 213281 3 [2, 2, 2, 2, 2, 5, 31, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_214129 : Nat.Prime 214129 := by
  apply certify 18 214129 7 [2, 2, 2, 2, 3, 3, 1487]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_218233 : Nat.Prime 218233 := by
  apply certify 18 218233 13 [2, 2, 2, 3, 3, 7, 433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_218287 : Nat.Prime 218287 := by
  apply certify 18 218287 5 [2, 3, 3, 67, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_220793 : Nat.Prime 220793 := by
  apply certify 18 220793 3 [2, 2, 2, 11, 13, 193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_223549 : Nat.Prime 223549 := by
  apply certify 18 223549 2 [2, 2, 3, 13, 1433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_224501 : Nat.Prime 224501 := by
  apply certify 18 224501 2 [2, 2, 5, 5, 5, 449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_225601 : Nat.Prime 225601 := by
  apply certify 18 225601 7 [2, 2, 2, 2, 2, 2, 3, 5, 5, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_230213 : Nat.Prime 230213 := by
  apply certify 18 230213 2 [2, 2, 67, 859]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_230221 : Nat.Prime 230221 := by
  apply certify 18 230221 6 [2, 2, 3, 3, 5, 1279]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_233477 : Nat.Prime 233477 := by
  apply certify 18 233477 2 [2, 2, 58369]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_58369
  · decide

private theorem prime_237071 : Nat.Prime 237071 := by
  apply certify 18 237071 7 [2, 5, 151, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_248389 : Nat.Prime 248389 := by
  apply certify 18 248389 2 [2, 2, 3, 7, 2957]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2957
  · decide

private theorem prime_249421 : Nat.Prime 249421 := by
  apply certify 18 249421 6 [2, 2, 3, 5, 4157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4157
  · decide

private theorem prime_251737 : Nat.Prime 251737 := by
  apply certify 18 251737 10 [2, 2, 2, 3, 17, 617]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_262391 : Nat.Prime 262391 := by
  apply certify 19 262391 19 [2, 5, 19, 1381]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_263429 : Nat.Prime 263429 := by
  apply certify 19 263429 2 [2, 2, 11, 5987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5987
  · decide

private theorem prime_270451 : Nat.Prime 270451 := by
  apply certify 19 270451 2 [2, 3, 3, 5, 5, 601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_273131 : Nat.Prime 273131 := by
  apply certify 19 273131 2 [2, 5, 11, 13, 191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_284131 : Nat.Prime 284131 := by
  apply certify 19 284131 10 [2, 3, 3, 5, 7, 11, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_284723 : Nat.Prime 284723 := by
  apply certify 19 284723 2 [2, 29, 4909]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_4909
  · decide

private theorem prime_289637 : Nat.Prime 289637 := by
  apply certify 19 289637 2 [2, 2, 19, 37, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_296833 : Nat.Prime 296833 := by
  apply certify 19 296833 5 [2, 2, 2, 2, 2, 2, 2, 3, 773]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_301753 : Nat.Prime 301753 := by
  apply certify 19 301753 10 [2, 2, 2, 3, 3, 3, 11, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_305971 : Nat.Prime 305971 := by
  apply certify 19 305971 2 [2, 3, 5, 7, 31, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_306367 : Nat.Prime 306367 := by
  apply certify 19 306367 5 [2, 3, 51061]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_51061
  · decide

private theorem prime_321779 : Nat.Prime 321779 := by
  apply certify 19 321779 2 [2, 349, 461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_321911 : Nat.Prime 321911 := by
  apply certify 19 321911 13 [2, 5, 32191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_32191
  · decide

private theorem prime_330289 : Nat.Prime 330289 := by
  apply certify 19 330289 13 [2, 2, 2, 2, 3, 7, 983]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_330857 : Nat.Prime 330857 := by
  apply certify 19 330857 3 [2, 2, 2, 41357]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_41357
  · decide

private theorem prime_337853 : Nat.Prime 337853 := by
  apply certify 19 337853 2 [2, 2, 84463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_84463
  · decide

private theorem prime_341443 : Nat.Prime 341443 := by
  apply certify 19 341443 2 [2, 3, 3, 3, 6323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6323
  · decide

private theorem prime_344863 : Nat.Prime 344863 := by
  apply certify 19 344863 3 [2, 3, 3, 7, 7, 17, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_345769 : Nat.Prime 345769 := by
  apply certify 19 345769 11 [2, 2, 2, 3, 14407]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_14407
  · decide

private theorem prime_352349 : Nat.Prime 352349 := by
  apply certify 19 352349 2 [2, 2, 59, 1493]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_374797 : Nat.Prime 374797 := by
  apply certify 19 374797 2 [2, 2, 3, 3, 29, 359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_381937 : Nat.Prime 381937 := by
  apply certify 19 381937 5 [2, 2, 2, 2, 3, 73, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_406327 : Nat.Prime 406327 := by
  apply certify 19 406327 3 [2, 3, 241, 281]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_420097 : Nat.Prime 420097 := by
  apply certify 19 420097 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 547]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_431251 : Nat.Prime 431251 := by
  apply certify 19 431251 2 [2, 3, 5, 5, 5, 5, 5, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_444443 : Nat.Prime 444443 := by
  apply certify 19 444443 2 [2, 359, 619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_456349 : Nat.Prime 456349 := by
  apply certify 19 456349 6 [2, 2, 3, 17, 2237]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2237
  · decide

private theorem prime_474143 : Nat.Prime 474143 := by
  apply certify 19 474143 5 [2, 237071]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_237071
  · decide

private theorem prime_521051 : Nat.Prime 521051 := by
  apply certify 19 521051 2 [2, 5, 5, 17, 613]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_526859 : Nat.Prime 526859 := by
  apply certify 20 526859 2 [2, 263429]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_263429
  · decide

private theorem prime_533177 : Nat.Prime 533177 := by
  apply certify 20 533177 3 [2, 2, 2, 7, 9521]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_9521
  · decide

private theorem prime_548749 : Nat.Prime 548749 := by
  apply certify 20 548749 2 [2, 2, 3, 3, 3, 5081]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5081
  · decide

private theorem prime_551723 : Nat.Prime 551723 := by
  apply certify 20 551723 2 [2, 19, 14519]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_14519
  · decide

private theorem prime_556459 : Nat.Prime 556459 := by
  apply certify 20 556459 7 [2, 3, 7, 13249]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_13249
  · decide

private theorem prime_569447 : Nat.Prime 569447 := by
  apply certify 20 569447 5 [2, 284723]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_284723
  · decide

private theorem prime_572093 : Nat.Prime 572093 := by
  apply certify 20 572093 2 [2, 2, 89, 1607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_575893 : Nat.Prime 575893 := by
  apply certify 20 575893 5 [2, 2, 3, 3, 17, 941]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_588911 : Nat.Prime 588911 := by
  apply certify 20 588911 7 [2, 5, 7, 47, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_605261 : Nat.Prime 605261 := by
  apply certify 20 605261 2 [2, 2, 5, 53, 571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_609991 : Nat.Prime 609991 := by
  apply certify 20 609991 3 [2, 3, 5, 20333]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_20333
  · decide

private theorem prime_611729 : Nat.Prime 611729 := by
  apply certify 20 611729 3 [2, 2, 2, 2, 13, 17, 173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_618463 : Nat.Prime 618463 := by
  apply certify 20 618463 3 [2, 3, 3, 3, 13, 881]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_633337 : Nat.Prime 633337 := by
  apply certify 20 633337 5 [2, 2, 2, 3, 11, 2399]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2399
  · decide

private theorem prime_644843 : Nat.Prime 644843 := by
  apply certify 20 644843 2 [2, 11, 29311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_29311
  · decide

private theorem prime_649087 : Nat.Prime 649087 := by
  apply certify 20 649087 3 [2, 3, 251, 431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_690269 : Nat.Prime 690269 := by
  apply certify 20 690269 2 [2, 2, 17, 10151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10151
  · decide

private theorem prime_694481 : Nat.Prime 694481 := by
  apply certify 20 694481 3 [2, 2, 2, 2, 5, 8681]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8681
  · decide

private theorem prime_707177 : Nat.Prime 707177 := by
  apply certify 20 707177 3 [2, 2, 2, 88397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_88397
  · decide

private theorem prime_708109 : Nat.Prime 708109 := by
  apply certify 20 708109 2 [2, 2, 3, 59009]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_59009
  · decide

private theorem prime_725891 : Nat.Prime 725891 := by
  apply certify 20 725891 2 [2, 5, 11, 6599]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6599
  · decide

private theorem prime_753499 : Nat.Prime 753499 := by
  apply certify 20 753499 2 [2, 3, 3, 41, 1021]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_758707 : Nat.Prime 758707 := by
  apply certify 20 758707 2 [2, 3, 13, 71, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_762001 : Nat.Prime 762001 := by
  apply certify 20 762001 17 [2, 2, 2, 2, 3, 5, 5, 5, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_769799 : Nat.Prime 769799 := by
  apply certify 20 769799 7 [2, 151, 2549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2549
  · decide

private theorem prime_784627 : Nat.Prime 784627 := by
  apply certify 20 784627 2 [2, 3, 251, 521]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_784723 : Nat.Prime 784723 := by
  apply certify 20 784723 3 [2, 3, 130787]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_130787
  · decide

private theorem prime_785623 : Nat.Prime 785623 := by
  apply certify 20 785623 3 [2, 3, 127, 1031]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_798691 : Nat.Prime 798691 := by
  apply certify 20 798691 2 [2, 3, 5, 79, 337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_814889 : Nat.Prime 814889 := by
  apply certify 20 814889 3 [2, 2, 2, 37, 2753]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2753
  · decide

private theorem prime_820597 : Nat.Prime 820597 := by
  apply certify 20 820597 2 [2, 2, 3, 7, 9769]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_9769
  · decide

private theorem prime_857539 : Nat.Prime 857539 := by
  apply certify 20 857539 3 [2, 3, 3, 11, 61, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_865757 : Nat.Prime 865757 := by
  apply certify 20 865757 2 [2, 2, 41, 5279]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5279
  · decide

private theorem prime_874063 : Nat.Prime 874063 := by
  apply certify 20 874063 3 [2, 3, 3, 7, 7, 991]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_890111 : Nat.Prime 890111 := by
  apply certify 20 890111 37 [2, 5, 13, 41, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_936161 : Nat.Prime 936161 := by
  apply certify 20 936161 3 [2, 2, 2, 2, 2, 5, 5851]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5851
  · decide

private theorem prime_948287 : Nat.Prime 948287 := by
  apply certify 20 948287 5 [2, 474143]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_474143
  · decide

private theorem prime_976411 : Nat.Prime 976411 := by
  apply certify 20 976411 3 [2, 3, 3, 5, 19, 571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_993557 : Nat.Prime 993557 := by
  apply certify 20 993557 2 [2, 2, 248389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_248389
  · decide

private theorem prime_1024523 : Nat.Prime 1024523 := by
  apply certify 20 1024523 2 [2, 17, 30133]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_30133
  · decide

private theorem prime_1052663 : Nat.Prime 1052663 := by
  apply certify 21 1052663 5 [2, 13, 40487]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_40487
  · decide

private theorem prime_1080613 : Nat.Prime 1080613 := by
  apply certify 21 1080613 2 [2, 2, 3, 3, 13, 2309]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2309
  · decide

private theorem prime_1085779 : Nat.Prime 1085779 := by
  apply certify 21 1085779 2 [2, 3, 3, 3, 20107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_20107
  · decide

private theorem prime_1175959 : Nat.Prime 1175959 := by
  apply certify 21 1175959 3 [2, 3, 3, 3, 3, 7, 17, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_1208849 : Nat.Prime 1208849 := by
  apply certify 21 1208849 3 [2, 2, 2, 2, 75553]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_75553
  · decide

private theorem prime_1210523 : Nat.Prime 1210523 := by
  apply certify 21 1210523 2 [2, 605261]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_605261
  · decide

private theorem prime_1250629 : Nat.Prime 1250629 := by
  apply certify 21 1250629 2 [2, 2, 3, 89, 1171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_1292591 : Nat.Prime 1292591 := by
  apply certify 21 1292591 11 [2, 5, 13, 61, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_1304249 : Nat.Prime 1304249 := by
  apply certify 21 1304249 3 [2, 2, 2, 11, 14821]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_14821
  · decide

private theorem prime_1305137 : Nat.Prime 1305137 := by
  apply certify 21 1305137 3 [2, 2, 2, 2, 7, 43, 271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_1309811 : Nat.Prime 1309811 := by
  apply certify 21 1309811 2 [2, 5, 130981]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_130981
  · decide

private theorem prime_1334719 : Nat.Prime 1334719 := by
  apply certify 21 1334719 3 [2, 3, 3, 3, 3, 7, 11, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_1388963 : Nat.Prime 1388963 := by
  apply certify 21 1388963 2 [2, 694481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_694481
  · decide

private theorem prime_1391713 : Nat.Prime 1391713 := by
  apply certify 21 1391713 5 [2, 2, 2, 2, 2, 3, 7, 19, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_1419641 : Nat.Prime 1419641 := by
  apply certify 21 1419641 7 [2, 2, 2, 5, 35491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_35491
  · decide

private theorem prime_1435339 : Nat.Prime 1435339 := by
  apply certify 21 1435339 2 [2, 3, 3, 23, 3467]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3467
  · decide

private theorem prime_1491571 : Nat.Prime 1491571 := by
  apply certify 21 1491571 2 [2, 3, 3, 5, 16573]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_16573
  · decide

private theorem prime_1548961 : Nat.Prime 1548961 := by
  apply certify 21 1548961 11 [2, 2, 2, 2, 2, 3, 5, 7, 461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_1568419 : Nat.Prime 1568419 := by
  apply certify 21 1568419 2 [2, 3, 173, 1511]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_1750873 : Nat.Prime 1750873 := by
  apply certify 21 1750873 7 [2, 2, 2, 3, 72953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_72953
  · decide

private theorem prime_1796009 : Nat.Prime 1796009 := by
  apply certify 21 1796009 3 [2, 2, 2, 224501]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_224501
  · decide

private theorem prime_1860923 : Nat.Prime 1860923 := by
  apply certify 21 1860923 2 [2, 7, 7, 17, 1117]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2084749 : Nat.Prime 2084749 := by
  apply certify 21 2084749 6 [2, 2, 3, 173729]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_173729
  · decide

private theorem prime_2143391 : Nat.Prime 2143391 := by
  apply certify 22 2143391 17 [2, 5, 19, 29, 389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2273311 : Nat.Prime 2273311 := by
  apply certify 22 2273311 3 [2, 3, 3, 5, 13, 29, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2350589 : Nat.Prime 2350589 := by
  apply certify 22 2350589 2 [2, 2, 199, 2953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2953
  · decide

private theorem prime_2363783 : Nat.Prime 2363783 := by
  apply certify 22 2363783 5 [2, 17, 37, 1879]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2369291 : Nat.Prime 2369291 := by
  apply certify 22 2369291 6 [2, 5, 7, 11, 17, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2438203 : Nat.Prime 2438203 := by
  apply certify 22 2438203 2 [2, 3, 13, 31259]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_31259
  · decide

private theorem prime_2454337 : Nat.Prime 2454337 := by
  apply certify 22 2454337 5 [2, 2, 2, 2, 2, 2, 3, 3, 4261]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4261
  · decide

private theorem prime_2505611 : Nat.Prime 2505611 := by
  apply certify 22 2505611 2 [2, 5, 43, 5827]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5827
  · decide

private theorem prime_2527981 : Nat.Prime 2527981 := by
  apply certify 22 2527981 2 [2, 2, 3, 5, 7, 13, 463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_2636357 : Nat.Prime 2636357 := by
  apply certify 22 2636357 2 [2, 2, 59, 11171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11171
  · decide

private theorem prime_2665727 : Nat.Prime 2665727 := by
  apply certify 22 2665727 5 [2, 7, 190409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_190409
  · decide

private theorem prime_2696843 : Nat.Prime 2696843 := by
  apply certify 22 2696843 2 [2, 23, 23, 2549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2549
  · decide

private theorem prime_2712067 : Nat.Prime 2712067 := by
  apply certify 22 2712067 3 [2, 3, 7, 31, 2083]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2083
  · decide

private theorem prime_2784479 : Nat.Prime 2784479 := by
  apply certify 22 2784479 11 [2, 71, 19609]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_19609
  · decide

private theorem prime_2975279 : Nat.Prime 2975279 := by
  apply certify 22 2975279 13 [2, 181, 8219]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_8219
  · decide

private theorem prime_3037213 : Nat.Prime 3037213 := by
  apply certify 22 3037213 5 [2, 2, 3, 3, 239, 353]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3161209 : Nat.Prime 3161209 := by
  apply certify 22 3161209 11 [2, 2, 2, 3, 107, 1231]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3167149 : Nat.Prime 3167149 := by
  apply certify 22 3167149 2 [2, 2, 3, 19, 29, 479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3443441 : Nat.Prime 3443441 := by
  apply certify 22 3443441 15 [2, 2, 2, 2, 5, 7, 11, 13, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3445597 : Nat.Prime 3445597 := by
  apply certify 22 3445597 2 [2, 2, 3, 3, 7, 11, 11, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3488209 : Nat.Prime 3488209 := by
  apply certify 22 3488209 19 [2, 2, 2, 2, 3, 72671]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_72671
  · decide

private theorem prime_3721847 : Nat.Prime 3721847 := by
  apply certify 22 3721847 5 [2, 1860923]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_1860923
  · decide

private theorem prime_3736219 : Nat.Prime 3736219 := by
  apply certify 22 3736219 2 [2, 3, 47, 13249]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_13249
  · decide

private theorem prime_3847777 : Nat.Prime 3847777 := by
  apply certify 22 3847777 11 [2, 2, 2, 2, 2, 3, 149, 269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_3853937 : Nat.Prime 3853937 := by
  apply certify 22 3853937 3 [2, 2, 2, 2, 79, 3049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3049
  · decide

private theorem prime_3862933 : Nat.Prime 3862933 := by
  apply certify 22 3862933 2 [2, 2, 3, 321911]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_321911
  · decide

private theorem prime_3910261 : Nat.Prime 3910261 := by
  apply certify 22 3910261 2 [2, 2, 3, 5, 65171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_65171
  · decide

private theorem prime_3928367 : Nat.Prime 3928367 := by
  apply certify 22 3928367 5 [2, 13, 151091]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_151091
  · decide

private theorem prime_4016119 : Nat.Prime 4016119 := by
  apply certify 22 4016119 3 [2, 3, 61, 10973]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10973
  · decide

private theorem prime_4060481 : Nat.Prime 4060481 := by
  apply certify 22 4060481 3 [2, 2, 2, 2, 2, 2, 5, 12689]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_12689
  · decide

private theorem prime_4062631 : Nat.Prime 4062631 := by
  apply certify 22 4062631 6 [2, 3, 5, 11, 13, 947]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4172789 : Nat.Prime 4172789 := by
  apply certify 22 4172789 2 [2, 2, 659, 1583]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4178773 : Nat.Prime 4178773 := by
  apply certify 22 4178773 2 [2, 2, 3, 3, 13, 8929]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8929
  · decide

private theorem prime_4229129 : Nat.Prime 4229129 := by
  apply certify 23 4229129 3 [2, 2, 2, 29, 18229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_18229
  · decide

private theorem prime_4349687 : Nat.Prime 4349687 := by
  apply certify 23 4349687 5 [2, 11, 197713]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_197713
  · decide

private theorem prime_4431103 : Nat.Prime 4431103 := by
  apply certify 23 4431103 3 [2, 3, 13, 56809]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_56809
  · decide

private theorem prime_4713739 : Nat.Prime 4713739 := by
  apply certify 23 4713739 2 [2, 3, 785623]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_785623
  · decide

private theorem prime_4728013 : Nat.Prime 4728013 := by
  apply certify 23 4728013 5 [2, 2, 3, 47, 83, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_4797563 : Nat.Prime 4797563 := by
  apply certify 23 4797563 2 [2, 7, 11, 31153]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_31153
  · decide

private theorem prime_5108003 : Nat.Prime 5108003 := by
  apply certify 23 5108003 2 [2, 29, 88069]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_88069
  · decide

private theorem prime_5164591 : Nat.Prime 5164591 := by
  apply certify 23 5164591 3 [2, 3, 5, 172153]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_172153
  · decide

private theorem prime_5206447 : Nat.Prime 5206447 := by
  apply certify 23 5206447 5 [2, 3, 3, 7, 7, 5903]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5903
  · decide

private theorem prime_5297939 : Nat.Prime 5297939 := by
  apply certify 23 5297939 2 [2, 41, 64609]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_64609
  · decide

private theorem prime_5623207 : Nat.Prime 5623207 := by
  apply certify 23 5623207 3 [2, 3, 383, 2447]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2447
  · decide

private theorem prime_5727199 : Nat.Prime 5727199 := by
  apply certify 23 5727199 3 [2, 3, 17, 56149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_56149
  · decide

private theorem prime_6066317 : Nat.Prime 6066317 := by
  apply certify 23 6066317 2 [2, 2, 199, 7621]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7621
  · decide

private theorem prime_6238703 : Nat.Prime 6238703 := by
  apply certify 23 6238703 5 [2, 359, 8689]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_8689
  · decide

private theorem prime_6395867 : Nat.Prime 6395867 := by
  apply certify 23 6395867 2 [2, 157, 20369]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_20369
  · decide

private theorem prime_7201637 : Nat.Prime 7201637 := by
  apply certify 23 7201637 2 [2, 2, 13, 138493]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_138493
  · decide

private theorem prime_7238089 : Nat.Prime 7238089 := by
  apply certify 23 7238089 7 [2, 2, 2, 3, 3, 11, 13, 19, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_7541731 : Nat.Prime 7541731 := by
  apply certify 23 7541731 13 [2, 3, 3, 5, 7, 11971]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11971
  · decide

private theorem prime_7555243 : Nat.Prime 7555243 := by
  apply certify 23 7555243 2 [2, 3, 17, 74071]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_74071
  · decide

private theorem prime_7587071 : Nat.Prime 7587071 := by
  apply certify 23 7587071 7 [2, 5, 758707]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_758707
  · decide

private theorem prime_8020273 : Nat.Prime 8020273 := by
  apply certify 23 8020273 5 [2, 2, 2, 2, 3, 13, 12853]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_12853
  · decide

private theorem prime_8219023 : Nat.Prime 8219023 := by
  apply certify 23 8219023 3 [2, 3, 7, 195691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_195691
  · decide

private theorem prime_8220139 : Nat.Prime 8220139 := by
  apply certify 23 8220139 2 [2, 3, 43, 151, 211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8290561 : Nat.Prime 8290561 := by
  apply certify 23 8290561 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_8561213 : Nat.Prime 8561213 := by
  apply certify 24 8561213 2 [2, 2, 11, 179, 1087]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_9024779 : Nat.Prime 9024779 := by
  apply certify 24 9024779 2 [2, 7, 89, 7243]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7243
  · decide

private theorem prime_9290863 : Nat.Prime 9290863 := by
  apply certify 24 9290863 5 [2, 3, 3, 3, 3, 3, 7, 2731]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2731
  · decide

private theorem prime_9569107 : Nat.Prime 9569107 := by
  apply certify 24 9569107 3 [2, 3, 3, 47, 11311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11311
  · decide

private theorem prime_11721607 : Nat.Prime 11721607 := by
  apply certify 24 11721607 6 [2, 3, 13, 103, 1459]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_11759591 : Nat.Prime 11759591 := by
  apply certify 24 11759591 7 [2, 5, 1175959]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1175959
  · decide

private theorem prime_11873321 : Nat.Prime 11873321 := by
  apply certify 24 11873321 3 [2, 2, 2, 5, 296833]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_296833
  · decide

private theorem prime_12120599 : Nat.Prime 12120599 := by
  apply certify 24 12120599 7 [2, 7, 865757]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_865757
  · decide

private theorem prime_12768517 : Nat.Prime 12768517 := by
  apply certify 24 12768517 2 [2, 2, 3, 3, 3, 3, 39409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_39409
  · decide

private theorem prime_13639867 : Nat.Prime 13639867 := by
  apply certify 24 13639867 2 [2, 3, 2273311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2273311
  · decide

private theorem prime_14020297 : Nat.Prime 14020297 := by
  apply certify 24 14020297 5 [2, 2, 2, 3, 229, 2551]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2551
  · decide

private theorem prime_14386717 : Nat.Prime 14386717 := by
  apply certify 24 14386717 2 [2, 2, 3, 3, 167, 2393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2393
  · decide

private theorem prime_15012953 : Nat.Prime 15012953 := by
  apply certify 24 15012953 3 [2, 2, 2, 29, 163, 397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_15362623 : Nat.Prime 15362623 := by
  apply certify 24 15362623 6 [2, 3, 3, 3, 3, 11, 37, 233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_15622577 : Nat.Prime 15622577 := by
  apply certify 24 15622577 3 [2, 2, 2, 2, 976411]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_976411
  · decide

private theorem prime_16556503 : Nat.Prime 16556503 := by
  apply certify 24 16556503 3 [2, 3, 47, 58711]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_58711
  · decide

private theorem prime_16814533 : Nat.Prime 16814533 := by
  apply certify 25 16814533 2 [2, 2, 3, 7, 47, 4259]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4259
  · decide

private theorem prime_17038037 : Nat.Prime 17038037 := by
  apply certify 25 17038037 2 [2, 2, 1511, 2819]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2819
  · decide

private theorem prime_17275147 : Nat.Prime 17275147 := by
  apply certify 25 17275147 2 [2, 3, 7, 7, 67, 877]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_18400633 : Nat.Prime 18400633 := by
  apply certify 25 18400633 5 [2, 2, 2, 3, 769, 997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_18464573 : Nat.Prime 18464573 := by
  apply certify 25 18464573 2 [2, 2, 7, 7, 94207]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_94207
  · decide

private theorem prime_18587533 : Nat.Prime 18587533 := by
  apply certify 25 18587533 6 [2, 2, 3, 1548961]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1548961
  · decide

private theorem prime_19343173 : Nat.Prime 19343173 := by
  apply certify 25 19343173 5 [2, 2, 3, 229, 7039]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7039
  · decide

private theorem prime_19445483 : Nat.Prime 19445483 := by
  apply certify 25 19445483 2 [2, 7, 1388963]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1388963
  · decide

private theorem prime_19645831 : Nat.Prime 19645831 := by
  apply certify 25 19645831 6 [2, 3, 3, 5, 218287]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_218287
  · decide

private theorem prime_21328763 : Nat.Prime 21328763 := by
  apply certify 25 21328763 2 [2, 7, 13, 117191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_117191
  · decide

private theorem prime_21546683 : Nat.Prime 21546683 := by
  apply certify 25 21546683 2 [2, 59, 182599]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_182599
  · decide

private theorem prime_23074141 : Nat.Prime 23074141 := by
  apply certify 25 23074141 2 [2, 2, 3, 5, 29, 89, 149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_23172367 : Nat.Prime 23172367 := by
  apply certify 25 23172367 3 [2, 3, 7, 551723]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_551723
  · decide

private theorem prime_23481727 : Nat.Prime 23481727 := by
  apply certify 25 23481727 5 [2, 3, 17, 230213]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_230213
  · decide

private theorem prime_23754631 : Nat.Prime 23754631 := by
  apply certify 25 23754631 3 [2, 3, 5, 23, 173, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_24642997 : Nat.Prime 24642997 := by
  apply certify 25 24642997 2 [2, 2, 3, 7, 17, 17257]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_17257
  · decide

private theorem prime_25946861 : Nat.Prime 25946861 := by
  apply certify 25 25946861 2 [2, 2, 5, 149, 8707]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8707
  · decide

private theorem prime_25989881 : Nat.Prime 25989881 := by
  apply certify 25 25989881 12 [2, 2, 2, 5, 7, 92821]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_92821
  · decide

private theorem prime_26347253 : Nat.Prime 26347253 := by
  apply certify 25 26347253 2 [2, 2, 107, 61559]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_61559
  · decide

private theorem prime_26469437 : Nat.Prime 26469437 := by
  apply certify 25 26469437 2 [2, 2, 7, 41, 23057]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_23057
  · decide

private theorem prime_28337971 : Nat.Prime 28337971 := by
  apply certify 25 28337971 2 [2, 3, 5, 41, 23039]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_23039
  · decide

private theorem prime_30067333 : Nat.Prime 30067333 := by
  apply certify 25 30067333 2 [2, 2, 3, 2505611]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2505611
  · decide

private theorem prime_30613433 : Nat.Prime 30613433 := by
  apply certify 25 30613433 3 [2, 2, 2, 839, 4561]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4561
  · decide

private theorem prime_31441909 : Nat.Prime 31441909 := by
  apply certify 25 31441909 2 [2, 2, 3, 17, 154127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_154127
  · decide

private theorem prime_31937921 : Nat.Prime 31937921 := by
  apply certify 25 31937921 3 [2, 2, 2, 2, 2, 2, 2, 5, 7, 7129]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7129
  · decide

private theorem prime_32219827 : Nat.Prime 32219827 := by
  apply certify 25 32219827 3 [2, 3, 23, 233477]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_233477
  · decide

private theorem prime_34229009 : Nat.Prime 34229009 := by
  apply certify 26 34229009 3 [2, 2, 2, 2, 11, 194483]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_194483
  · decide

private theorem prime_37589777 : Nat.Prime 37589777 := by
  apply certify 26 37589777 3 [2, 2, 2, 2, 7, 101, 3323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3323
  · decide

private theorem prime_37828391 : Nat.Prime 37828391 := by
  apply certify 26 37828391 29 [2, 5, 43, 87973]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_87973
  · decide

private theorem prime_37951651 : Nat.Prime 37951651 := by
  apply certify 26 37951651 2 [2, 3, 3, 5, 5, 11, 11, 17, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_41341589 : Nat.Prime 41341589 := by
  apply certify 26 41341589 3 [2, 2, 29, 593, 601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_41362913 : Nat.Prime 41362913 := by
  apply certify 26 41362913 3 [2, 2, 2, 2, 2, 1292591]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1292591
  · decide

private theorem prime_41569147 : Nat.Prime 41569147 := by
  apply certify 26 41569147 2 [2, 3, 3, 3, 769799]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_769799
  · decide

private theorem prime_42290681 : Nat.Prime 42290681 := by
  apply certify 26 42290681 3 [2, 2, 2, 5, 41, 107, 241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_42951383 : Nat.Prime 42951383 := by
  apply certify 26 42951383 5 [2, 257, 83563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_83563
  · decide

private theorem prime_43662299 : Nat.Prime 43662299 := by
  apply certify 26 43662299 2 [2, 359, 60811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_60811
  · decide

private theorem prime_46821119 : Nat.Prime 46821119 := by
  apply certify 26 46821119 7 [2, 47, 199, 2503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2503
  · decide

private theorem prime_48828679 : Nat.Prime 48828679 := by
  apply certify 26 48828679 3 [2, 3, 23, 37, 73, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_53019773 : Nat.Prime 53019773 := by
  apply certify 26 53019773 2 [2, 2, 13, 29, 35159]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_35159
  · decide

private theorem prime_53325059 : Nat.Prime 53325059 := by
  apply certify 26 53325059 2 [2, 19, 137, 10243]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10243
  · decide

private theorem prime_53388761 : Nat.Prime 53388761 := by
  apply certify 26 53388761 6 [2, 2, 2, 5, 1334719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1334719
  · decide

private theorem prime_60816263 : Nat.Prime 60816263 := by
  apply certify 26 60816263 5 [2, 13, 233, 10039]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10039
  · decide

private theorem prime_64361989 : Nat.Prime 64361989 := by
  apply certify 26 64361989 2 [2, 2, 3, 3, 47, 38039]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_38039
  · decide

private theorem prime_64446653 : Nat.Prime 64446653 := by
  apply certify 26 64446653 2 [2, 2, 173, 93131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_93131
  · decide

private theorem prime_70329643 : Nat.Prime 70329643 := by
  apply certify 27 70329643 2 [2, 3, 11721607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_11721607
  · decide

private theorem prime_76734761 : Nat.Prime 76734761 := by
  apply certify 27 76734761 3 [2, 2, 2, 5, 97, 19777]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_19777
  · decide

private theorem prime_80382481 : Nat.Prime 80382481 := by
  apply certify 27 80382481 41 [2, 2, 2, 2, 3, 5, 43, 7789]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7789
  · decide

private theorem prime_89000257 : Nat.Prime 89000257 := by
  apply certify 27 89000257 5 [2, 2, 2, 2, 2, 2, 3, 19, 31, 787]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_91115509 : Nat.Prime 91115509 := by
  apply certify 27 91115509 2 [2, 2, 3, 11, 690269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_690269
  · decide

private theorem prime_95769001 : Nat.Prime 95769001 := by
  apply certify 27 95769001 7 [2, 2, 2, 3, 3, 3, 5, 5, 5, 3547]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3547
  · decide

private theorem prime_100822919 : Nat.Prime 100822919 := by
  apply certify 27 100822919 7 [2, 7, 7201637]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_7201637
  · decide

private theorem prime_105411661 : Nat.Prime 105411661 := by
  apply certify 27 105411661 2 [2, 2, 3, 5, 61, 83, 347]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_106551671 : Nat.Prime 106551671 := by
  apply certify 27 106551671 7 [2, 5, 107, 99581]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_99581
  · decide

private theorem prime_120947473 : Nat.Prime 120947473 := by
  apply certify 27 120947473 5 [2, 2, 2, 2, 3, 3, 3, 149, 1879]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_150174767 : Nat.Prime 150174767 := by
  apply certify 28 150174767 5 [2, 7, 139, 77171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_77171
  · decide

private theorem prime_170268359 : Nat.Prime 170268359 := by
  apply certify 28 170268359 7 [2, 13, 83, 78901]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_78901
  · decide

private theorem prime_172755379 : Nat.Prime 172755379 := by
  apply certify 28 172755379 2 [2, 3, 3, 29, 173, 1913]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_192285791 : Nat.Prime 192285791 := by
  apply certify 28 192285791 11 [2, 5, 197, 97607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_97607
  · decide

private theorem prime_225852337 : Nat.Prime 225852337 := by
  apply certify 28 225852337 5 [2, 2, 2, 2, 3, 3, 1568419]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1568419
  · decide

private theorem prime_235440703 : Nat.Prime 235440703 := by
  apply certify 28 235440703 5 [2, 3, 3, 3, 7, 139, 4481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4481
  · decide

private theorem prime_238583269 : Nat.Prime 238583269 := by
  apply certify 28 238583269 10 [2, 2, 3, 3, 7, 11, 86069]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_86069
  · decide

private theorem prime_253744087 : Nat.Prime 253744087 := by
  apply certify 28 253744087 3 [2, 3, 42290681]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_42290681
  · decide

private theorem prime_264385631 : Nat.Prime 264385631 := by
  apply certify 28 264385631 11 [2, 5, 41, 644843]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_644843
  · decide

private theorem prime_274105387 : Nat.Prime 274105387 := by
  apply certify 29 274105387 2 [2, 3, 3, 59, 199, 1297]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_311049161 : Nat.Prime 311049161 := by
  apply certify 29 311049161 3 [2, 2, 2, 5, 577, 13477]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_13477
  · decide

private theorem prime_325298833 : Nat.Prime 325298833 := by
  apply certify 29 325298833 5 [2, 2, 2, 2, 3, 107, 63337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_63337
  · decide

private theorem prime_328119553 : Nat.Prime 328119553 := by
  apply certify 29 328119553 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 37, 1283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_370662527 : Nat.Prime 370662527 := by
  apply certify 29 370662527 5 [2, 13, 17, 19, 19, 23, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_383614981 : Nat.Prime 383614981 := by
  apply certify 29 383614981 2 [2, 2, 3, 5, 7, 139, 6571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6571
  · decide

private theorem prime_447098881 : Nat.Prime 447098881 := by
  apply certify 29 447098881 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 19, 383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_459362621 : Nat.Prime 459362621 := by
  apply certify 29 459362621 2 [2, 2, 5, 19, 1208849]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1208849
  · decide

private theorem prime_487971329 : Nat.Prime 487971329 := by
  apply certify 29 487971329 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 167, 439]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_489725413 : Nat.Prime 489725413 := by
  apply certify 29 489725413 5 [2, 2, 3, 11, 521, 7121]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7121
  · decide

private theorem prime_627452897 : Nat.Prime 627452897 := by
  apply certify 30 627452897 3 [2, 2, 2, 2, 2, 7, 31, 90359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_90359
  · decide

private theorem prime_748839683 : Nat.Prime 748839683 := by
  apply certify 30 748839683 2 [2, 29, 59, 59, 3709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3709
  · decide

private theorem prime_800491271 : Nat.Prime 800491271 := by
  apply certify 30 800491271 26 [2, 5, 139, 575893]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_575893
  · decide

private theorem prime_803216959 : Nat.Prime 803216959 := by
  apply certify 30 803216959 3 [2, 3, 1907, 70199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_70199
  · decide

private theorem prime_829138903 : Nat.Prime 829138903 := by
  apply certify 30 829138903 3 [2, 3, 2297, 60161]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2297
    · exact prime_60161
  · decide

private theorem prime_918725243 : Nat.Prime 918725243 := by
  apply certify 30 918725243 2 [2, 459362621]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_459362621
  · decide

private theorem prime_935459557 : Nat.Prime 935459557 := by
  apply certify 30 935459557 5 [2, 2, 3, 6217, 12539]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6217
    · exact prime_12539
  · decide

private theorem prime_954333077 : Nat.Prime 954333077 := by
  apply certify 30 954333077 2 [2, 2, 238583269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_238583269
  · decide

private theorem prime_972274151 : Nat.Prime 972274151 := by
  apply certify 30 972274151 7 [2, 5, 5, 19445483]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_19445483
  · decide

private theorem prime_1505350963 : Nat.Prime 1505350963 := by
  apply certify 31 1505350963 2 [2, 3, 3, 19, 751, 5861]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5861
  · decide

private theorem prime_2749488097 : Nat.Prime 2749488097 := by
  apply certify 32 2749488097 5 [2, 2, 2, 2, 2, 3, 3767, 7603]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3767
    · exact prime_7603
  · decide

private theorem prime_3281195531 : Nat.Prime 3281195531 := by
  apply certify 32 3281195531 2 [2, 5, 328119553]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_328119553
  · decide

private theorem prime_4028699309 : Nat.Prime 4028699309 := by
  apply certify 32 4028699309 2 [2, 2, 5711, 176357]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5711
    · exact prime_176357
  · decide

private theorem prime_4644664757 : Nat.Prime 4644664757 := by
  apply certify 33 4644664757 2 [2, 2, 337, 3445597]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3445597
  · decide

private theorem prime_5435252777 : Nat.Prime 5435252777 := by
  apply certify 33 5435252777 3 [2, 2, 2, 71, 9569107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_9569107
  · decide

private theorem prime_5836941431 : Nat.Prime 5836941431 := by
  apply certify 33 5836941431 53 [2, 5, 3631, 160753]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3631
    · exact prime_160753
  · decide

private theorem prime_5876704957 : Nat.Prime 5876704957 := by
  apply certify 33 5876704957 13 [2, 2, 3, 489725413]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_489725413
  · decide

private theorem prime_6303164227 : Nat.Prime 6303164227 := by
  apply certify 33 6303164227 3 [2, 3, 67, 137, 193, 593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6364065397 : Nat.Prime 6364065397 := by
  apply certify 33 6364065397 2 [2, 2, 3, 13, 17, 647, 3709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3709
  · decide

private theorem prime_6456961393 : Nat.Prime 6456961393 := by
  apply certify 33 6456961393 17 [2, 2, 2, 2, 3, 7, 89, 263, 821]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6484562393 : Nat.Prime 6484562393 := by
  apply certify 33 6484562393 10 [2, 2, 2, 7, 7, 11, 31, 139, 349]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_6768980167 : Nat.Prime 6768980167 := by
  apply certify 33 6768980167 5 [2, 3, 13, 19, 613, 7451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7451
  · decide

private theorem prime_6876145357 : Nat.Prime 6876145357 := by
  apply certify 33 6876145357 2 [2, 2, 3, 73, 1721, 4561]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4561
  · decide

private theorem prime_7073207497 : Nat.Prime 7073207497 := by
  apply certify 33 7073207497 5 [2, 2, 2, 3, 3, 3, 41, 798691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_798691
  · decide

private theorem prime_7657110889 : Nat.Prime 7657110889 := by
  apply certify 33 7657110889 17 [2, 2, 2, 3, 7, 61, 107, 6983]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6983
  · decide

private theorem prime_10207677409 : Nat.Prime 10207677409 := by
  apply certify 34 10207677409 7 [2, 2, 2, 2, 2, 3, 2683, 39631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2683
    · exact prime_39631
  · decide

private theorem prime_11420110067 : Nat.Prime 11420110067 := by
  apply certify 34 11420110067 2 [2, 149, 487, 78691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_78691
  · decide

private theorem prime_12857037887 : Nat.Prime 12857037887 := by
  apply certify 34 12857037887 5 [2, 7, 11, 29, 757, 3803]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3803
  · decide

private theorem prime_21080510921 : Nat.Prime 21080510921 := by
  apply certify 35 21080510921 6 [2, 2, 2, 5, 7, 43, 1750873]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1750873
  · decide

private theorem prime_25990839863 : Nat.Prime 25990839863 := by
  apply certify 35 25990839863 5 [2, 13, 61, 401, 40867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_40867
  · decide

private theorem prime_26400206683 : Nat.Prime 26400206683 := by
  apply certify 35 26400206683 2 [2, 3, 3, 263, 373, 14951]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_14951
  · decide

private theorem prime_31767917609 : Nat.Prime 31767917609 := by
  apply certify 35 31767917609 3 [2, 2, 2, 7, 67, 1559, 5431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5431
  · decide

private theorem prime_32021422397 : Nat.Prime 32021422397 := by
  apply certify 35 32021422397 2 [2, 2, 5639, 1419641]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5639
    · exact prime_1419641
  · decide

private theorem prime_34816548677 : Nat.Prime 34816548677 := by
  apply certify 36 34816548677 2 [2, 2, 7, 13, 29, 1297, 2543]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2543
  · decide

private theorem prime_41532617501 : Nat.Prime 41532617501 := by
  apply certify 36 41532617501 10 [2, 2, 5, 5, 5, 5, 11, 373, 4049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4049
  · decide

private theorem prime_51832626749 : Nat.Prime 51832626749 := by
  apply certify 36 51832626749 2 [2, 2, 7, 17, 37, 673, 4373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4373
  · decide

private theorem prime_61473722047 : Nat.Prime 61473722047 := by
  apply certify 36 61473722047 5 [2, 3, 11, 74353, 12527]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_74353
    · exact prime_12527
  · decide

private theorem prime_64400347171 : Nat.Prime 64400347171 := by
  apply certify 36 64400347171 3 [2, 3, 3, 5, 53, 3191, 4231]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3191
    · exact prime_4231
  · decide

private theorem prime_67689801671 : Nat.Prime 67689801671 := by
  apply certify 36 67689801671 7 [2, 5, 6768980167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6768980167
  · decide

private theorem prime_69644723831 : Nat.Prime 69644723831 := by
  apply certify 37 69644723831 7 [2, 5, 11, 11, 67, 383, 2243]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2243
  · decide

private theorem prime_70684504991 : Nat.Prime 70684504991 := by
  apply certify 37 70684504991 11 [2, 5, 11, 103, 6238703]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6238703
  · decide

private theorem prime_73072984801 : Nat.Prime 73072984801 := by
  apply certify 37 73072984801 7 [2, 2, 2, 2, 2, 3, 5, 5, 1733, 17569]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_17569
  · decide

private theorem prime_101356457071 : Nat.Prime 101356457071 := by
  apply certify 37 101356457071 3 [2, 3, 5, 11, 11, 193, 199, 727]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_102280844041 : Nat.Prime 102280844041 := by
  apply certify 37 102280844041 7 [2, 2, 2, 3, 5, 43, 673, 29453]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_29453
  · decide

private theorem prime_113171319953 : Nat.Prime 113171319953 := by
  apply certify 37 113171319953 3 [2, 2, 2, 2, 7073207497]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7073207497
  · decide

private theorem prime_127486079323 : Nat.Prime 127486079323 := by
  apply certify 37 127486079323 2 [2, 3, 7, 23, 71, 109, 17053]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_17053
  · decide

private theorem prime_151950008767 : Nat.Prime 151950008767 := by
  apply certify 38 151950008767 3 [2, 3, 31, 587, 1391713]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1391713
  · decide

private theorem prime_251798011523 : Nat.Prime 251798011523 := by
  apply certify 38 251798011523 2 [2, 1117, 3719, 30307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3719
    · exact prime_30307
  · decide

private theorem prime_307801822007 : Nat.Prime 307801822007 := by
  apply certify 39 307801822007 5 [2, 7, 59, 9281, 40151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_9281
    · exact prime_40151
  · decide

private theorem prime_459751793309 : Nat.Prime 459751793309 := by
  apply certify 39 459751793309 2 [2, 2, 94949, 1210523]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_94949
    · exact prime_1210523
  · decide

private theorem prime_565476039929 : Nat.Prime 565476039929 := by
  apply certify 40 565476039929 3 [2, 2, 2, 70684504991]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_70684504991
  · decide

private theorem prime_686207012741 : Nat.Prime 686207012741 := by
  apply certify 40 686207012741 2 [2, 2, 5, 907, 37828391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_37828391
  · decide

private theorem prime_1121980286461 : Nat.Prime 1121980286461 := by
  apply certify 41 1121980286461 7 [2, 2, 3, 5, 11, 17, 467, 214129]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_214129
  · decide

private theorem prime_1160631558007 : Nat.Prime 1160631558007 := by
  apply certify 41 1160631558007 5 [2, 3, 19, 10247, 993557]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10247
    · exact prime_993557
  · decide

private theorem prime_1240801783981 : Nat.Prime 1240801783981 := by
  apply certify 41 1240801783981 14 [2, 2, 3, 5, 11, 463, 4060481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4060481
  · decide

private theorem prime_1454836177393 : Nat.Prime 1454836177393 := by
  apply certify 41 1454836177393 5 [2, 2, 2, 2, 3, 13, 73, 31937921]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_31937921
  · decide

private theorem prime_2002334567999 : Nat.Prime 2002334567999 := by
  apply certify 41 2002334567999 37 [2, 43, 18617, 1250629]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_18617
    · exact prime_1250629
  · decide

private theorem prime_2015932099393 : Nat.Prime 2015932099393 := by
  apply certify 41 2015932099393 5 [2, 2, 2, 2, 2, 2, 3, 3, 5659, 618463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5659
    · exact prime_618463
  · decide

private theorem prime_2106034866499 : Nat.Prime 2106034866499 := by
  apply certify 41 2106034866499 2 [2, 3, 19, 23, 803216959]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_803216959
  · decide

private theorem prime_3077776118243 : Nat.Prime 3077776118243 := by
  apply certify 42 3077776118243 2 [2, 7, 53, 1021, 4062631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4062631
  · decide

private theorem prime_3191842611007 : Nat.Prime 3191842611007 := by
  apply certify 42 3191842611007 3 [2, 3, 7, 109, 379, 613, 3001]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3001
  · decide

private theorem prime_4042944886423 : Nat.Prime 4042944886423 := by
  apply certify 42 4042944886423 3 [2, 3, 13, 51832626749]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_51832626749
  · decide

private theorem prime_5453582200097 : Nat.Prime 5453582200097 := by
  apply certify 43 5453582200097 3 [2, 2, 2, 2, 2, 29, 5876704957]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5876704957
  · decide

private theorem prime_5778206723297 : Nat.Prime 5778206723297 := by
  apply certify 43 5778206723297 3 [2, 2, 2, 2, 2, 7, 6173, 4178773]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6173
    · exact prime_4178773
  · decide

private theorem prime_6791807902771 : Nat.Prime 6791807902771 := by
  apply certify 43 6791807902771 3 [2, 3, 3, 5, 11, 19, 52201, 6917]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_52201
    · exact prime_6917
  · decide

private theorem prime_7655123166443 : Nat.Prime 7655123166443 := by
  apply certify 43 7655123166443 2 [2, 31, 5351, 23074141]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5351
    · exact prime_23074141
  · decide

private theorem prime_9350457934369 : Nat.Prime 9350457934369 := by
  apply certify 44 9350457934369 7 [2, 2, 2, 2, 2, 3, 124121, 784723]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_124121
    · exact prime_784723
  · decide

private theorem prime_10459339087787 : Nat.Prime 10459339087787 := by
  apply certify 44 10459339087787 2 [2, 17, 23, 43, 311049161]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_311049161
  · decide

private theorem prime_10983355406377 : Nat.Prime 10983355406377 := by
  apply certify 44 10983355406377 5 [2, 2, 2, 3, 107, 10181, 420097]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10181
    · exact prime_420097
  · decide

private theorem prime_11150193248429 : Nat.Prime 11150193248429 := by
  apply certify 44 11150193248429 2 [2, 2, 13, 2239, 95769001]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2239
    · exact prime_95769001
  · decide

private theorem prime_11762245262221 : Nat.Prime 11762245262221 := by
  apply certify 44 11762245262221 2 [2, 2, 3, 5, 83, 7151, 330289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7151
    · exact prime_330289
  · decide

private theorem prime_12932319136601 : Nat.Prime 12932319136601 := by
  apply certify 44 12932319136601 6 [2, 2, 2, 5, 5, 3001, 21546683]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3001
    · exact prime_21546683
  · decide

private theorem prime_13307862386803 : Nat.Prime 13307862386803 := by
  apply certify 44 13307862386803 2 [2, 3, 8741, 253744087]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_8741
    · exact prime_253744087
  · decide

private theorem prime_17839154045483 : Nat.Prime 17839154045483 := by
  apply certify 45 17839154045483 2 [2, 7, 11, 4999, 23172367]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4999
    · exact prime_23172367
  · decide

private theorem prime_22300386496859 : Nat.Prime 22300386496859 := by
  apply certify 45 22300386496859 2 [2, 11150193248429]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_11150193248429
  · decide

private theorem prime_32082622051217 : Nat.Prime 32082622051217 := by
  apply certify 45 32082622051217 5 [2, 2, 2, 2, 11, 45389, 4016119]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_45389
    · exact prime_4016119
  · decide

private theorem prime_37401831737477 : Nat.Prime 37401831737477 := by
  apply certify 46 37401831737477 2 [2, 2, 9350457934369]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_9350457934369
  · decide

private theorem prime_40750847416627 : Nat.Prime 40750847416627 := by
  apply certify 46 40750847416627 3 [2, 3, 6791807902771]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6791807902771
  · decide

private theorem prime_46026379818451 : Nat.Prime 46026379818451 := by
  apply certify 46 46026379818451 7 [2, 3, 3, 5, 5, 102280844041]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_102280844041
  · decide

private theorem prime_49406904917353 : Nat.Prime 49406904917353 := by
  apply certify 46 49406904917353 17 [2, 2, 2, 3, 3, 686207012741]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_686207012741
  · decide

private theorem prime_53318952195329 : Nat.Prime 53318952195329 := by
  apply certify 46 53318952195329 3 [2, 2, 2, 2, 2, 2, 2, 2, 609991, 341443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_609991
    · exact prime_341443
  · decide

private theorem prime_60055210957297 : Nat.Prime 60055210957297 := by
  apply certify 46 60055210957297 5 [2, 2, 2, 2, 3, 233, 839, 2503, 2557]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2503
    · exact prime_2557
  · decide

private theorem prime_71196761045491 : Nat.Prime 71196761045491 := by
  apply certify 47 71196761045491 44 [2, 3, 5, 22273, 106551671]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_22273
    · exact prime_106551671
  · decide

private theorem prime_77713811770501 : Nat.Prime 77713811770501 := by
  apply certify 47 77713811770501 6 [2, 2, 3, 3, 5, 5, 5, 19, 4871, 186601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4871
    · exact prime_186601
  · decide

private theorem prime_91033666861549 : Nat.Prime 91033666861549 := by
  apply certify 47 91033666861549 2 [2, 2, 3, 19, 43, 588911, 15767]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_588911
    · exact prime_15767
  · decide

private theorem prime_147887264282887 : Nat.Prime 147887264282887 := by
  apply certify 48 147887264282887 6 [2, 3, 3, 73, 661, 170268359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_170268359
  · decide

private theorem prime_223576902415057 : Nat.Prime 223576902415057 := by
  apply certify 48 223576902415057 5 [2, 2, 2, 2, 3, 59, 193, 9293, 44017]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_9293
    · exact prime_44017
  · decide

private theorem prime_244505084499763 : Nat.Prime 244505084499763 := by
  apply certify 48 244505084499763 2 [2, 3, 40750847416627]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_40750847416627
  · decide

private theorem prime_256376400862381 : Nat.Prime 256376400862381 := by
  apply certify 48 256376400862381 10 [2, 2, 3, 5, 1789, 3373, 708109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3373
    · exact prime_708109
  · decide

private theorem prime_315219204151543 : Nat.Prime 315219204151543 := by
  apply certify 49 315219204151543 5 [2, 3, 3, 3, 3, 3, 3, 82007, 2636357]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_82007
    · exact prime_2636357
  · decide

private theorem prime_319406063089481 : Nat.Prime 319406063089481 := by
  apply certify 49 319406063089481 15 [2, 2, 2, 5, 17, 61, 557, 2143, 6451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2143
    · exact prime_6451
  · decide

private theorem prime_501916711472849 : Nat.Prime 501916711472849 := by
  apply certify 49 501916711472849 3 [2, 2, 2, 2, 7, 83939, 53388761]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_83939
    · exact prime_53388761
  · decide

private theorem prime_565422908858153 : Nat.Prime 565422908858153 := by
  apply certify 50 565422908858153 3 [2, 2, 2, 15217, 4644664757]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_15217
    · exact prime_4644664757
  · decide

private theorem prime_685416913793621 : Nat.Prime 685416913793621 := by
  apply certify 50 685416913793621 2 [2, 2, 5, 17, 2015932099393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2015932099393
  · decide

private theorem prime_761841957534517 : Nat.Prime 761841957534517 := by
  apply certify 50 761841957534517 2 [2, 2, 3, 3, 17, 241, 3463, 1491571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3463
    · exact prime_1491571
  · decide

private theorem prime_775343651583313 : Nat.Prime 775343651583313 := by
  apply certify 50 775343651583313 10 [2, 2, 2, 2, 3, 3, 7, 17, 19, 37, 64361989]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_64361989
  · decide

private theorem prime_806046605865037 : Nat.Prime 806046605865037 := by
  apply certify 50 806046605865037 6 [2, 2, 3, 3, 19, 137, 1429, 1847, 3259]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3259
  · decide

private theorem prime_832236015832201 : Nat.Prime 832236015832201 := by
  apply certify 50 832236015832201 11 [2, 2, 2, 3, 3, 5, 5, 7, 23, 79, 109, 167, 1997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide

private theorem prime_1190310584999183 : Nat.Prime 1190310584999183 := by
  apply certify 51 1190310584999183 5 [2, 103, 5778206723297]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5778206723297
  · decide

private theorem prime_1476220438949803 : Nat.Prime 1476220438949803 := by
  apply certify 51 1476220438949803 5 [2, 3, 7, 13, 37, 73072984801]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_73072984801
  · decide

private theorem prime_1548817344827549 : Nat.Prime 1548817344827549 := by
  apply certify 51 1548817344827549 2 [2, 2, 71, 5453582200097]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5453582200097
  · decide

private theorem prime_1883160740000669 : Nat.Prime 1883160740000669 := by
  apply certify 51 1883160740000669 2 [2, 2, 80657, 5836941431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_80657
    · exact prime_5836941431
  · decide

private theorem prime_2045859538447271 : Nat.Prime 2045859538447271 := by
  apply certify 51 2045859538447271 14 [2, 5, 7, 13, 31, 97, 9967, 75013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_9967
    · exact prime_75013
  · decide

private theorem prime_2048493663378193 : Nat.Prime 2048493663378193 := by
  apply certify 51 2048493663378193 5 [2, 2, 2, 2, 3, 37, 101, 11420110067]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11420110067
  · decide

private theorem prime_2200484705609461 : Nat.Prime 2200484705609461 := by
  apply certify 51 2200484705609461 2 [2, 2, 3, 5, 97, 311, 32377, 37549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_32377
    · exact prime_37549
  · decide

private theorem prime_2374857392043769 : Nat.Prime 2374857392043769 := by
  apply certify 52 2374857392043769 7 [2, 2, 2, 3, 233, 443, 1747, 548749]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_548749
  · decide

private theorem prime_4263476433465811 : Nat.Prime 4263476433465811 := by
  apply certify 52 4263476433465811 3 [2, 3, 5, 11, 23, 131, 27611, 155299]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_27611
    · exact prime_155299
  · decide

private theorem prime_5151509795625311 : Nat.Prime 5151509795625311 := by
  apply certify 53 5151509795625311 19 [2, 5, 13, 13, 929, 3281195531]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3281195531
  · decide

private theorem prime_5517113666644289 : Nat.Prime 5517113666644289 := by
  apply certify 53 5517113666644289 3 [2, 2, 2, 2, 2, 2, 1031, 16369, 5108003]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_16369
    · exact prime_5108003
  · decide

private theorem prime_6735170045667317 : Nat.Prime 6735170045667317 := by
  apply certify 53 6735170045667317 3 [2, 2, 11, 17, 31, 103, 1193, 2363783]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2363783
  · decide

private theorem prime_7141863509995099 : Nat.Prime 7141863509995099 := by
  apply certify 53 7141863509995099 3 [2, 3, 1190310584999183]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1190310584999183
  · decide

private theorem prime_17021837024183323 : Nat.Prime 17021837024183323 := by
  apply certify 54 17021837024183323 3 [2, 3, 3, 3, 315219204151543]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_315219204151543
  · decide

private theorem prime_17905080295741237 : Nat.Prime 17905080295741237 := by
  apply certify 54 17905080295741237 2 [2, 2, 3, 13, 48828679, 2350589]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_48828679
    · exact prime_2350589
  · decide

private theorem prime_19277851502699359 : Nat.Prime 19277851502699359 := by
  apply certify 55 19277851502699359 3 [2, 3, 41, 2084749, 37589777]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2084749
    · exact prime_37589777
  · decide

private theorem prime_21144940245986981 : Nat.Prime 21144940245986981 := by
  apply certify 55 21144940245986981 2 [2, 2, 5, 15619, 67689801671]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_15619
    · exact prime_67689801671
  · decide

private theorem prime_22301176096629103 : Nat.Prime 22301176096629103 := by
  apply certify 55 22301176096629103 7 [2, 3, 17, 273131, 800491271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_273131
    · exact prime_800491271
  · decide

private theorem prime_23493316528818527 : Nat.Prime 23493316528818527 := by
  apply certify 55 23493316528818527 5 [2, 13, 41, 3463, 6364065397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3463
    · exact prime_6364065397
  · decide

private theorem prime_28301838716227133 : Nat.Prime 28301838716227133 := by
  apply certify 55 28301838716227133 3 [2, 2, 7, 23, 109, 431, 935459557]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_935459557
  · decide

private theorem prime_29425524092413049 : Nat.Prime 29425524092413049 := by
  apply certify 55 29425524092413049 3 [2, 2, 2, 235440703, 15622577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_235440703
    · exact prime_15622577
  · decide

private theorem prime_44833729649894561 : Nat.Prime 44833729649894561 := by
  apply certify 56 44833729649894561 3 [2, 2, 2, 2, 2, 5, 17, 883, 2579, 7238089]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2579
    · exact prime_7238089
  · decide

private theorem prime_52018907614950077 : Nat.Prime 52018907614950077 := by
  apply certify 56 52018907614950077 2 [2, 2, 23, 565422908858153]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_565422908858153
  · decide

private theorem prime_64279744106298619 : Nat.Prime 64279744106298619 := by
  apply certify 56 64279744106298619 2 [2, 3, 37, 401, 87853, 8219023]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_87853
    · exact prime_8219023
  · decide

private theorem prime_68087348096733293 : Nat.Prime 68087348096733293 := by
  apply certify 56 68087348096733293 2 [2, 2, 17021837024183323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_17021837024183323
  · decide

private theorem prime_77227558358953357 : Nat.Prime 77227558358953357 := by
  apply certify 57 77227558358953357 2 [2, 2, 3, 3, 17, 41, 3077776118243]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3077776118243
  · decide

private theorem prime_84118627776863261 : Nat.Prime 84118627776863261 := by
  apply certify 57 84118627776863261 3 [2, 2, 5, 7, 7, 59, 1454836177393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1454836177393
  · decide

private theorem prime_108391739749161853 : Nat.Prime 108391739749161853 := by
  apply certify 57 108391739749161853 2 [2, 2, 3, 151, 218233, 274105387]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_218233
    · exact prime_274105387
  · decide

private theorem prime_108523693199886529 : Nat.Prime 108523693199886529 := by
  apply certify 57 108523693199886529 13 [2, 2, 2, 2, 2, 2, 3, 487, 1160631558007]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1160631558007
  · decide

private theorem prime_130929954705710257 : Nat.Prime 130929954705710257 := by
  apply certify 57 130929954705710257 7 [2, 2, 2, 2, 3, 17, 349, 459751793309]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_459751793309
  · decide

private theorem prime_137059363338129241 : Nat.Prime 137059363338129241 := by
  apply certify 57 137059363338129241 17 [2, 2, 2, 3, 5, 167, 7717, 22937, 38639]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7717
    · exact prime_22937
    · exact prime_38639
  · decide

private theorem prime_176547637332617249 : Nat.Prime 176547637332617249 := by
  apply certify 58 176547637332617249 3 [2, 2, 2, 2, 2, 5517113666644289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5517113666644289
  · decide

private theorem prime_209267980660493353 : Nat.Prime 209267980660493353 := by
  apply certify 58 209267980660493353 5 [2, 2, 2, 3, 3, 13, 223576902415057]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_223576902415057
  · decide

private theorem prime_216952508495231027 : Nat.Prime 216952508495231027 := by
  apply certify 58 216952508495231027 2 [2, 7, 3833, 4042944886423]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3833
    · exact prime_4042944886423
  · decide

private theorem prime_274118358812721697 : Nat.Prime 274118358812721697 := by
  apply certify 58 274118358812721697 15 [2, 2, 2, 2, 2, 3, 3, 7, 13, 10459339087787]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10459339087787
  · decide

private theorem prime_434133652850874289 : Nat.Prime 434133652850874289 := by
  apply certify 59 434133652850874289 7 [2, 2, 2, 2, 3, 3, 13, 13, 17839154045483]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_17839154045483
  · decide

private theorem prime_442331804680078223 : Nat.Prime 442331804680078223 := by
  apply certify 59 442331804680078223 5 [2, 7, 13, 374797, 6484562393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_374797
    · exact prime_6484562393
  · decide

private theorem prime_1165676970897258587 : Nat.Prime 1165676970897258587 := by
  apply certify 61 1165676970897258587 2 [2, 13, 44833729649894561]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_44833729649894561
  · decide

private theorem prime_1319484256635353269 : Nat.Prime 1319484256635353269 := by
  apply certify 61 1319484256635353269 10 [2, 2, 3, 2389, 46026379818451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2389
    · exact prime_46026379818451
  · decide

private theorem prime_2793981776740160471 : Nat.Prime 2793981776740160471 := by
  apply certify 62 2793981776740160471 11 [2, 5, 37, 24533, 307801822007]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_24533
    · exact prime_307801822007
  · decide

private theorem prime_3347271753914079881 : Nat.Prime 3347271753914079881 := by
  apply certify 62 3347271753914079881 3 [2, 2, 2, 5, 7, 7, 7, 29, 9157, 918725243]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_9157
    · exact prime_918725243
  · decide

private theorem prime_3871317503668194799 : Nat.Prime 3871317503668194799 := by
  apply certify 62 3871317503668194799 3 [2, 3, 306367, 2106034866499]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_306367
    · exact prime_2106034866499
  · decide

private theorem prime_4036389376502708297 : Nat.Prime 4036389376502708297 := by
  apply certify 62 4036389376502708297 3 [2, 2, 2, 2903, 2696843, 64446653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2903
    · exact prime_2696843
    · exact prime_64446653
  · decide

private theorem prime_4804469226451190273 : Nat.Prime 4804469226451190273 := by
  apply certify 63 4804469226451190273 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 103, 225601, 23754631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_225601
    · exact prime_23754631
  · decide

private theorem prime_9927052707428230697 : Nat.Prime 9927052707428230697 := by
  apply certify 64 9927052707428230697 5 [2, 2, 2, 7, 7, 2153, 11762245262221]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2153
    · exact prime_11762245262221
  · decide

private theorem prime_12538862132449736249 : Nat.Prime 12538862132449736249 := by
  apply certify 64 12538862132449736249 3 [2, 2, 2, 11, 12973, 10983355406377]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_12973
    · exact prime_10983355406377
  · decide

private theorem prime_14308840247878599217 : Nat.Prime 14308840247878599217 := by
  apply certify 64 14308840247878599217 5 [2, 2, 2, 2, 3, 53, 79, 71196761045491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_71196761045491
  · decide

private theorem prime_15081264925285593757 : Nat.Prime 15081264925285593757 := by
  apply certify 64 15081264925285593757 2 [2, 2, 3, 59, 163, 1499, 4507, 19343173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4507
    · exact prime_19343173
  · decide

private theorem prime_15661343809894442633 : Nat.Prime 15661343809894442633 := by
  apply certify 64 15661343809894442633 3 [2, 2, 2, 7, 23, 89, 6481, 21080510921]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6481
    · exact prime_21080510921
  · decide

private theorem prime_18007859007926959399 : Nat.Prime 18007859007926959399 := by
  apply certify 64 18007859007926959399 3 [2, 3, 17, 176547637332617249]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_176547637332617249
  · decide

private theorem prime_34151725381213013983 : Nat.Prime 34151725381213013983 := by
  apply certify 65 34151725381213013983 3 [2, 3, 29, 29, 26879, 251798011523]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_26879
    · exact prime_251798011523
  · decide

private theorem prime_42024856907729486179 : Nat.Prime 42024856907729486179 := by
  apply certify 66 42024856907729486179 3 [2, 3, 3, 1061, 2200484705609461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2200484705609461
  · decide

private theorem prime_43478589629744417891 : Nat.Prime 43478589629744417891 := by
  apply certify 66 43478589629744417891 2 [2, 5, 7, 6823, 91033666861549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6823
    · exact prime_91033666861549
  · decide

private theorem prime_47295646851960363887 : Nat.Prime 47295646851960363887 := by
  apply certify 66 47295646851960363887 5 [2, 109, 216952508495231027]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_216952508495231027
  · decide

private theorem prime_56427550592677817939 : Nat.Prime 56427550592677817939 := by
  apply certify 66 56427550592677817939 2 [2, 7, 7, 11, 739, 2683, 26400206683]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2683
    · exact prime_26400206683
  · decide

private theorem prime_66554888504427983249 : Nat.Prime 66554888504427983249 := by
  apply certify 66 66554888504427983249 3 [2, 2, 2, 2, 137, 311, 1049, 2719, 34229009]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2719
    · exact prime_34229009
  · decide

private theorem prime_206685242544792159539 : Nat.Prime 206685242544792159539 := by
  apply certify 68 206685242544792159539 2 [2, 13, 29, 274118358812721697]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_274118358812721697
  · decide

private theorem prime_317951989225923744371 : Nat.Prime 317951989225923744371 := by
  apply certify 69 317951989225923744371 2 [2, 5, 7, 89, 6311, 633337, 12768517]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6311
    · exact prime_633337
    · exact prime_12768517
  · decide

private theorem prime_505709010096294213317 : Nat.Prime 505709010096294213317 := by
  apply certify 69 505709010096294213317 2 [2, 2, 61, 13639867, 151950008767]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_13639867
    · exact prime_151950008767
  · decide

private theorem prime_546167115640071539197 : Nat.Prime 546167115640071539197 := by
  apply certify 69 546167115640071539197 2 [2, 2, 3, 11, 919, 1427, 39251, 80382481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_39251
    · exact prime_80382481
  · decide

private theorem prime_549520184301910071247 : Nat.Prime 549520184301910071247 := by
  apply certify 69 549520184301910071247 3 [2, 3, 3, 3, 41, 43, 180259, 32021422397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_180259
    · exact prime_32021422397
  · decide

private theorem prime_921379003185596157353 : Nat.Prime 921379003185596157353 := by
  apply certify 70 921379003185596157353 3 [2, 2, 2, 5164591, 22300386496859]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5164591
    · exact prime_22300386496859
  · decide

private theorem prime_942113915056389009541 : Nat.Prime 942113915056389009541 := by
  apply certify 70 942113915056389009541 7 [2, 2, 3, 5, 38707, 9290863, 43662299]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_38707
    · exact prime_9290863
    · exact prime_43662299
  · decide

private theorem prime_1284552505801063372693 : Nat.Prime 1284552505801063372693 := by
  apply certify 71 1284552505801063372693 2 [2, 2, 3, 7, 13, 17, 61673, 1121980286461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_61673
    · exact prime_1121980286461
  · decide

private theorem prime_1640933833145219624383 : Nat.Prime 1640933833145219624383 := by
  apply certify 71 1640933833145219624383 5 [2, 3, 7, 797, 15031, 569447, 5727199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_15031
    · exact prime_569447
    · exact prime_5727199
  · decide

private theorem prime_1659160616076159133303 : Nat.Prime 1659160616076159133303 := by
  apply certify 71 1659160616076159133303 3 [2, 3, 3, 3, 47, 526859, 1240801783981]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_526859
    · exact prime_1240801783981
  · decide

private theorem prime_2370006680058209271017 : Nat.Prime 2370006680058209271017 := by
  apply certify 72 2370006680058209271017 3 [2, 2, 2, 7, 2423, 284131, 61473722047]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2423
    · exact prime_284131
    · exact prime_61473722047
  · decide

private theorem prime_2390620776684910978811 : Nat.Prime 2390620776684910978811 := by
  apply certify 72 2390620776684910978811 2 [2, 5, 7, 34151725381213013983]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_34151725381213013983
  · decide

private theorem prime_4077229888344562260671 : Nat.Prime 4077229888344562260671 := by
  apply certify 72 4077229888344562260671 17 [2, 5, 37, 131, 84118627776863261]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_84118627776863261
  · decide

private theorem prime_4742180254054871780153 : Nat.Prime 4742180254054871780153 := by
  apply certify 73 4742180254054871780153 3 [2, 2, 2, 7, 11, 13, 19, 109, 344863, 829138903]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_344863
    · exact prime_829138903
  · decide

private theorem prime_5085046833667092057221 : Nat.Prime 5085046833667092057221 := by
  apply certify 73 5085046833667092057221 2 [2, 2, 5, 7, 13, 2793981776740160471]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2793981776740160471
  · decide

private theorem prime_5808782661559138925239 : Nat.Prime 5808782661559138925239 := by
  apply certify 73 5808782661559138925239 6 [2, 3, 29, 431, 2438203, 31767917609]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2438203
    · exact prime_31767917609
  · decide

private theorem prime_6063549474374119453249 : Nat.Prime 6063549474374119453249 := by
  apply certify 73 6063549474374119453249 14 [2, 2, 2, 2, 2, 2, 3, 3, 43133, 1080613, 225852337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_43133
    · exact prime_1080613
    · exact prime_225852337
  · decide

private theorem prime_9013156948201759226761 : Nat.Prime 9013156948201759226761 := by
  apply certify 73 9013156948201759226761 7 [2, 2, 2, 3, 5, 36713, 2045859538447271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_36713
    · exact prime_2045859538447271
  · decide

private theorem prime_13867476271072475796473 : Nat.Prime 13867476271072475796473 := by
  apply certify 74 13867476271072475796473 3 [2, 2, 2, 7, 13, 13, 617, 2374857392043769]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2374857392043769
  · decide

private theorem prime_18078359818340669155837 : Nat.Prime 18078359818340669155837 := by
  apply certify 74 18078359818340669155837 5 [2, 2, 3, 11, 88427, 1548817344827549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_88427
    · exact prime_1548817344827549
  · decide

private theorem prime_21447635880342397199171 : Nat.Prime 21447635880342397199171 := by
  apply certify 75 21447635880342397199171 2 [2, 5, 16381, 130929954705710257]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_16381
    · exact prime_130929954705710257
  · decide

private theorem prime_26575400801610034464479 : Nat.Prime 26575400801610034464479 := by
  apply certify 75 26575400801610034464479 7 [2, 19, 2473, 7561, 37401831737477]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2473
    · exact prime_7561
    · exact prime_37401831737477
  · decide

private theorem prime_37044737533247764702273 : Nat.Prime 37044737533247764702273 := by
  apply certify 75 37044737533247764702273 5 [2, 2, 2, 2, 2, 2, 3, 11, 17, 31, 41, 61, 13307862386803]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_13307862386803
  · decide

private theorem prime_52012678896499652925943 : Nat.Prime 52012678896499652925943 := by
  apply certify 76 52012678896499652925943 3 [2, 3, 113, 4621, 8291, 2002334567999]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4621
    · exact prime_8291
    · exact prime_2002334567999
  · decide

private theorem prime_58449012987479180776049 : Nat.Prime 58449012987479180776049 := by
  apply certify 76 58449012987479180776049 3 [2, 2, 2, 2, 31, 5573, 21144940245986981]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5573
    · exact prime_21144940245986981
  · decide

private theorem prime_69128314239996942576851 : Nat.Prime 69128314239996942576851 := by
  apply certify 76 69128314239996942576851 2 [2, 5, 5, 556459, 24642997, 100822919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_556459
    · exact prime_24642997
    · exact prime_100822919
  · decide

private theorem prime_90615123286268759474321 : Nat.Prime 90615123286268759474321 := by
  apply certify 77 90615123286268759474321 3 [2, 2, 2, 2, 5, 47, 15319, 13901, 113171319953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_15319
    · exact prime_13901
    · exact prime_113171319953
  · decide

private theorem prime_146123005172952415377533 : Nat.Prime 146123005172952415377533 := by
  apply certify 77 146123005172952415377533 2 [2, 2, 7, 193, 1399, 4797563, 4028699309]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4797563
    · exact prime_4028699309
  · decide

private theorem prime_151085998596708513127037 : Nat.Prime 151085998596708513127037 := by
  apply certify 77 151085998596708513127037 2 [2, 2, 13, 101, 163, 3181, 6563, 13967, 605261]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3181
    · exact prime_6563
    · exact prime_13967
    · exact prime_605261
  · decide

private theorem prime_181417197071239379295863 : Nat.Prime 181417197071239379295863 := by
  apply certify 78 181417197071239379295863 5 [2, 6997, 262391, 49406904917353]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · exact prime_6997
    · exact prime_262391
    · exact prime_49406904917353
  · decide

private theorem prime_214900538282426057151661 : Nat.Prime 214900538282426057151661 := by
  apply certify 78 214900538282426057151661 10 [2, 2, 3, 5, 29, 101, 1259, 41362913, 23481727]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_41362913
    · exact prime_23481727
  · decide

private theorem prime_287103906497934086076473 : Nat.Prime 287103906497934086076473 := by
  apply certify 78 287103906497934086076473 3 [2, 2, 2, 11, 11, 11, 23, 47, 6456961393, 3862933]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6456961393
    · exact prime_3862933
  · decide

private theorem prime_416579142323387581112203 : Nat.Prime 416579142323387581112203 := by
  apply certify 79 416579142323387581112203 2 [2, 3, 17, 733, 1279, 167611, 25990839863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_167611
    · exact prime_25990839863
  · decide

private theorem prime_510662490829758710085619 : Nat.Prime 510662490829758710085619 := by
  apply certify 79 510662490829758710085619 2 [2, 3, 3, 37, 47, 305971, 53318952195329]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_305971
    · exact prime_53318952195329
  · decide

private theorem prime_543690739717612556845927 : Nat.Prime 543690739717612556845927 := by
  apply certify 79 543690739717612556845927 5 [2, 3, 90615123286268759474321]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_90615123286268759474321
  · decide

private theorem prime_666120870258934206249173 : Nat.Prime 666120870258934206249173 := by
  apply certify 80 666120870258934206249173 2 [2, 2, 13, 16814533, 761841957534517]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_16814533
    · exact prime_761841957534517
  · decide

private theorem prime_905083072992937112004569 : Nat.Prime 905083072992937112004569 := by
  apply certify 80 905083072992937112004569 3 [2, 2, 2, 5783, 251737, 77713811770501]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5783
    · exact prime_251737
    · exact prime_77713811770501
  · decide

private theorem prime_915588409353579727797949 : Nat.Prime 915588409353579727797949 := by
  apply certify 80 915588409353579727797949 10 [2, 2, 3, 7, 433, 784627, 32082622051217]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_784627
    · exact prime_32082622051217
  · decide

private theorem prime_969137762847003074790391 : Nat.Prime 969137762847003074790391 := by
  apply certify 80 969137762847003074790391 3 [2, 3, 5, 743, 43478589629744417891]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_43478589629744417891
  · decide

private theorem prime_1605422558951164081374991 : Nat.Prime 1605422558951164081374991 := by
  apply certify 81 1605422558951164081374991 3 [2, 3, 5, 109, 199, 9623, 256376400862381]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_9623
    · exact prime_256376400862381
  · decide

private theorem prime_1890485597218762965480041 : Nat.Prime 1890485597218762965480041 := by
  apply certify 81 1890485597218762965480041 3 [2, 2, 2, 5, 173, 352349, 775343651583313]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_352349
    · exact prime_775343651583313
  · decide

private theorem prime_2147510152712230420993799 : Nat.Prime 2147510152712230420993799 := by
  apply certify 81 2147510152712230420993799 7 [2, 181, 7309, 1435339, 565476039929]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_7309
    · exact prime_1435339
    · exact prime_565476039929
  · decide

private theorem prime_4542055159884103749452311 : Nat.Prime 4542055159884103749452311 := by
  apply certify 82 4542055159884103749452311 3 [2, 3, 3, 5, 3527, 14308840247878599217]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3527
    · exact prime_14308840247878599217
  · decide

private theorem prime_5436907397176125568459271 : Nat.Prime 5436907397176125568459271 := by
  apply certify 83 5436907397176125568459271 11 [2, 5, 543690739717612556845927]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_543690739717612556845927
  · decide

private theorem prime_6168356849673313254669733 : Nat.Prime 6168356849673313254669733 := by
  apply certify 83 6168356849673313254669733 5 [2, 2, 3, 11, 7937, 18433, 319406063089481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7937
    · exact prime_18433
    · exact prime_319406063089481
  · decide

private theorem prime_8697805477130632607697517 : Nat.Prime 8697805477130632607697517 := by
  apply certify 83 8697805477130632607697517 2 [2, 2, 3, 1319, 549520184301910071247]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_549520184301910071247
  · decide

private theorem prime_12028279285149708506419687 : Nat.Prime 12028279285149708506419687 := by
  apply certify 84 12028279285149708506419687 13 [2, 3, 881, 337853, 6735170045667317]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_337853
    · exact prime_6735170045667317
  · decide

private theorem prime_20881093213251588077861923 : Nat.Prime 20881093213251588077861923 := by
  apply certify 85 20881093213251588077861923 2 [2, 3, 3, 19, 3167149, 19277851502699359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3167149
    · exact prime_19277851502699359
  · decide

private theorem prime_36804143170667553593777437 : Nat.Prime 36804143170667553593777437 := by
  apply certify 85 36804143170667553593777437 5 [2, 2, 3, 11, 13, 21447635880342397199171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_21447635880342397199171
  · decide

private theorem prime_67090149099087788043949237 : Nat.Prime 67090149099087788043949237 := by
  apply certify 86 67090149099087788043949237 2 [2, 2, 3, 7, 337, 2370006680058209271017]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2370006680058209271017
  · decide

private theorem prime_86584967591351881952987509 : Nat.Prime 86584967591351881952987509 := by
  apply certify 87 86584967591351881952987509 2 [2, 2, 3, 47, 12281, 12857037887, 972274151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_12281
    · exact prime_12857037887
    · exact prime_972274151
  · decide

private theorem prime_86978054771306326076975171 : Nat.Prime 86978054771306326076975171 := by
  apply certify 87 86978054771306326076975171 2 [2, 5, 8697805477130632607697517]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_8697805477130632607697517
  · decide

private theorem prime_94490446719338138523727157 : Nat.Prime 94490446719338138523727157 := by
  apply certify 87 94490446719338138523727157 2 [2, 2, 11, 2147510152712230420993799]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2147510152712230420993799
  · decide

private theorem prime_185416106402357313366274397 : Nat.Prime 185416106402357313366274397 := by
  apply certify 88 185416106402357313366274397 2 [2, 2, 11369, 4077229888344562260671]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_11369
    · exact prime_4077229888344562260671
  · decide

private theorem prime_254647971355368903779344441 : Nat.Prime 254647971355368903779344441 := by
  apply certify 88 254647971355368903779344441 13 [2, 2, 2, 3, 5, 1279, 1659160616076159133303]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1659160616076159133303
  · decide

private theorem prime_369402264853985682012072343 : Nat.Prime 369402264853985682012072343 := by
  apply certify 89 369402264853985682012072343 3 [2, 3, 19, 79, 389, 431251, 244505084499763]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_431251
    · exact prime_244505084499763
  · decide

private theorem prime_408961495695090089218269359 : Nat.Prime 408961495695090089218269359 := by
  apply certify 89 408961495695090089218269359 7 [2, 17, 12028279285149708506419687]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_12028279285149708506419687
  · decide

private theorem prime_973900346954383075616880503 : Nat.Prime 973900346954383075616880503 := by
  apply certify 90 973900346954383075616880503 5 [2, 11, 293, 151085998596708513127037]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_151085998596708513127037
  · decide

private theorem prime_1060471761357975266650508747 : Nat.Prime 1060471761357975266650508747 := by
  apply certify 90 1060471761357975266650508747 5 [2, 7, 373, 52457, 3871317503668194799]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_52457
    · exact prime_3871317503668194799
  · decide

private theorem prime_3871019724218498522772760391 : Nat.Prime 3871019724218498522772760391 := by
  apply certify 92 3871019724218498522772760391 13 [2, 5, 17, 83, 2527981, 108523693199886529]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2527981
    · exact prime_108523693199886529
  · decide

private theorem prime_4107266985241948614276734123 : Nat.Prime 4107266985241948614276734123 := by
  apply certify 92 4107266985241948614276734123 2 [2, 2269, 905083072992937112004569]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · exact prime_2269
    · exact prime_905083072992937112004569
  · decide

private theorem prime_4549759721342645789324372959 : Nat.Prime 4549759721342645789324372959 := by
  apply certify 92 4549759721342645789324372959 3 [2, 3, 3, 7, 19, 59, 7555243, 4263476433465811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7555243
    · exact prime_4263476433465811
  · decide

private theorem prime_8748563248457413747295242883 : Nat.Prime 8748563248457413747295242883 := by
  apply certify 93 8748563248457413747295242883 2 [2, 2665727, 1640933833145219624383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · exact prime_2665727
    · exact prime_1640933833145219624383
  · decide

private theorem prime_14035522868613505818603736859 : Nat.Prime 14035522868613505818603736859 := by
  apply certify 94 14035522868613505818603736859 2 [2, 101, 383, 181417197071239379295863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_181417197071239379295863
  · decide

private theorem prime_15905088226589187393931179217 : Nat.Prime 15905088226589187393931179217 := by
  apply certify 94 15905088226589187393931179217 5 [2, 2, 2, 2, 3, 18400633, 18007859007926959399]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_18400633
    · exact prime_18007859007926959399
  · decide

private theorem prime_27501366000764348682526533167 : Nat.Prime 27501366000764348682526533167 := by
  apply certify 95 27501366000764348682526533167 5 [2, 3049, 4787, 942113915056389009541]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · exact prime_3049
    · exact prime_4787
    · exact prime_942113915056389009541
  · decide

private theorem prime_86611568749005082895392892329 : Nat.Prime 86611568749005082895392892329 := by
  apply certify 97 86611568749005082895392892329 51 [2, 2, 2, 3, 3, 24133, 26469437, 1883160740000669]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_24133
    · exact prime_26469437
    · exact prime_1883160740000669
  · decide

private theorem prime_93498685391998782869320027529 : Nat.Prime 93498685391998782869320027529 := by
  apply certify 97 93498685391998782869320027529 3 [2, 2, 2, 29, 35089, 220793, 52018907614950077]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_35089
    · exact prime_220793
    · exact prime_52018907614950077
  · decide

private theorem prime_273036439436001639370358976523 : Nat.Prime 273036439436001639370358976523 := by
  apply certify 98 273036439436001639370358976523 3 [2, 3, 3, 3, 3, 193, 8627, 176921, 1052663, 5435252777]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8627
    · exact prime_176921
    · exact prime_1052663
    · exact prime_5435252777
  · decide

private theorem prime_275915480013262395334499222761 : Nat.Prime 275915480013262395334499222761 := by
  apply certify 98 275915480013262395334499222761 29 [2, 2, 2, 3, 5, 321779, 3488209, 2048493663378193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_321779
    · exact prime_3488209
    · exact prime_2048493663378193
  · decide

private theorem prime_282850797428790902333293333987 : Nat.Prime 282850797428790902333293333987 := by
  apply certify 98 282850797428790902333293333987 2 [2, 3, 3, 3, 3, 7, 7, 11, 37, 2975279, 29425524092413049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2975279
    · exact prime_29425524092413049
  · decide

private theorem prime_365326967039935805421897297221 : Nat.Prime 365326967039935805421897297221 := by
  apply certify 99 365326967039935805421897297221 3 [2, 2, 5, 3928367, 31441909, 147887264282887]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3928367
    · exact prime_31441909
    · exact prime_147887264282887
  · decide

private theorem prime_381490077480694337392967594563 : Nat.Prime 381490077480694337392967594563 := by
  apply certify 99 381490077480694337392967594563 3 [2, 3, 2239, 5689, 36061, 1085779, 127486079323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2239
    · exact prime_5689
    · exact prime_36061
    · exact prime_1085779
    · exact prime_127486079323
  · decide

private theorem prime_472970405565656968926126901163 : Nat.Prime 472970405565656968926126901163 := by
  apply certify 99 472970405565656968926126901163 2 [2, 223, 1060471761357975266650508747]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1060471761357975266650508747
  · decide

private theorem prime_2009108328223069778059694405431 : Nat.Prime 2009108328223069778059694405431 := by
  apply certify 101 2009108328223069778059694405431 3 [2, 3, 3, 3, 5, 7, 7, 13, 13, 311, 617, 611729, 7655123166443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_611729
    · exact prime_7655123166443
  · decide

private theorem prime_2144420773938910966989722200957 : Nat.Prime 2144420773938910966989722200957 := by
  apply certify 101 2144420773938910966989722200957 2 [2, 2, 3, 3, 3, 13, 29, 22031, 2390620776684910978811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_22031
    · exact prime_2390620776684910978811
  · decide

private theorem prime_3326181595479724682011653966797 : Nat.Prime 3326181595479724682011653966797 := by
  apply certify 102 3326181595479724682011653966797 2 [2, 2, 43, 330857, 58449012987479180776049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_330857
    · exact prime_58449012987479180776049
  · decide

private theorem prime_3554305701855094212845312405291 : Nat.Prime 3554305701855094212845312405291 := by
  apply certify 102 3554305701855094212845312405291 6 [2, 5, 167, 173, 28337971, 434133652850874289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_28337971
    · exact prime_434133652850874289
  · decide

private theorem prime_3605696906916528241311545196311 : Nat.Prime 3605696906916528241311545196311 := by
  apply certify 102 3605696906916528241311545196311 11 [2, 5, 11, 19, 35911, 7321, 6876145357, 954333077]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_35911
    · exact prime_7321
    · exact prime_6876145357
    · exact prime_954333077
  · decide

private theorem prime_4029822149051963641243790036921 : Nat.Prime 4029822149051963641243790036921 := by
  apply certify 102 4029822149051963641243790036921 7 [2, 2, 2, 5, 19, 762001, 4713739, 1476220438949803]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_762001
    · exact prime_4713739
    · exact prime_1476220438949803
  · decide

private theorem prime_5762242349361188408956558053271 : Nat.Prime 5762242349361188408956558053271 := by
  apply certify 103 5762242349361188408956558053271 3 [2, 3, 5, 23, 67, 853, 146123005172952415377533]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_146123005172952415377533
  · decide

private theorem prime_7211393813833056482623090392623 : Nat.Prime 7211393813833056482623090392623 := by
  apply certify 103 7211393813833056482623090392623 5 [2, 3605696906916528241311545196311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_3605696906916528241311545196311
  · decide

private theorem prime_7937157866031736053431854283309 : Nat.Prime 7937157866031736053431854283309 := by
  apply certify 103 7937157866031736053431854283309 2 [2, 2, 8821, 46821119, 4804469226451190273]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_8821
    · exact prime_46821119
    · exact prime_4804469226451190273
  · decide

private theorem prime_8007493092998156533649971205131 : Nat.Prime 8007493092998156533649971205131 := by
  apply certify 103 8007493092998156533649971205131 3 [2, 3, 5, 11, 19, 23, 109, 447098881, 7587071, 150174767]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_447098881
    · exact prime_7587071
    · exact prime_150174767
  · decide

private theorem prime_12112490433755753966010756599681 : Nat.Prime 12112490433755753966010756599681 := by
  apply certify 104 12112490433755753966010756599681 3 [2, 2, 2, 2, 2, 2, 2, 5, 3721847, 5085046833667092057221]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3721847
    · exact prime_5085046833667092057221
  · decide

private theorem prime_13747248280100747490071244230071 : Nat.Prime 13747248280100747490071244230071 := by
  apply certify 104 13747248280100747490071244230071 7 [2, 3, 3, 3, 5, 7, 7, 13, 31, 151, 233, 4093, 17905080295741237]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4093
    · exact prime_17905080295741237
  · decide

private theorem prime_16446535860135727853939427687233 : Nat.Prime 16446535860135727853939427687233 := by
  apply certify 104 16446535860135727853939427687233 3 [2, 2, 2, 2, 2, 2, 17, 31, 151, 1699, 4297, 442331804680078223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4297
    · exact prime_442331804680078223
  · decide

private theorem prime_17230885411296622791618581593657 : Nat.Prime 17230885411296622791618581593657 := by
  apply certify 104 17230885411296622791618581593657 5 [2, 2, 2, 3, 239, 487, 6168356849673313254669733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6168356849673313254669733
  · decide

private theorem prime_30861453303984412083388757350001 : Nat.Prime 30861453303984412083388757350001 := by
  apply certify 105 30861453303984412083388757350001 3 [2, 2, 2, 2, 5, 5, 5, 5, 5, 7, 10639, 76463, 108391739749161853]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10639
    · exact prime_76463
    · exact prime_108391739749161853
  · decide

private theorem prime_33254763233920917284100076621963 : Nat.Prime 33254763233920917284100076621963 := by
  apply certify 105 33254763233920917284100076621963 7 [2, 3, 11, 11, 131, 223549, 120947473, 12932319136601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_223549
    · exact prime_120947473
    · exact prime_12932319136601
  · decide

private theorem prime_39384151018726232457976946519357 : Nat.Prime 39384151018726232457976946519357 := by
  apply certify 105 39384151018726232457976946519357 2 [2, 2, 7, 13, 113, 14386717, 66554888504427983249]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_14386717
    · exact prime_66554888504427983249
  · decide

private theorem prime_86574055170170131374372417342989 : Nat.Prime 86574055170170131374372417342989 := by
  apply certify 107 86574055170170131374372417342989 2 [2, 2, 59, 3511, 22651, 59729, 77227558358953357]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3511
    · exact prime_22651
    · exact prime_59729
    · exact prime_77227558358953357
  · decide

private theorem prime_113737782459363014811049996969313 : Nat.Prime 113737782459363014811049996969313 := by
  apply certify 107 113737782459363014811049996969313 3 [2, 2, 2, 2, 2, 3554305701855094212845312405291]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3554305701855094212845312405291
  · decide

private theorem prime_147756241030974519448450404225331 : Nat.Prime 147756241030974519448450404225331 := by
  apply certify 107 147756241030974519448450404225331 11 [2, 3, 5, 101, 263, 185416106402357313366274397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_185416106402357313366274397
  · decide

private theorem prime_187275874675619318938732849265573 : Nat.Prime 187275874675619318938732849265573 := by
  apply certify 108 187275874675619318938732849265573 2 [2, 2, 23, 23, 311, 521051, 546167115640071539197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_521051
    · exact prime_546167115640071539197
  · decide

private theorem prime_198762773828013012343233374635679 : Nat.Prime 198762773828013012343233374635679 := by
  apply certify 108 198762773828013012343233374635679 11 [2, 7, 13, 43, 113, 444443, 505709010096294213317]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_444443
    · exact prime_505709010096294213317
  · decide

private theorem prime_325244656917869941555713239262467 : Nat.Prime 325244656917869941555713239262467 := by
  apply certify 109 325244656917869941555713239262467 2 [2, 11, 31, 1291, 369402264853985682012072343]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_369402264853985682012072343
  · decide

private theorem prime_500458243434082313719975586930453 : Nat.Prime 500458243434082313719975586930453 := by
  apply certify 109 500458243434082313719975586930453 2 [2, 2, 11, 19, 127, 17159, 53325059, 5151509795625311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_17159
    · exact prime_53325059
    · exact prime_5151509795625311
  · decide

private theorem prime_544209284259644076528740535411191 : Nat.Prime 544209284259644076528740535411191 := by
  apply certify 109 544209284259644076528740535411191 7 [2, 5, 29, 53, 107, 137, 461, 1187, 3163, 3607, 87313, 4431103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3163
    · exact prime_3607
    · exact prime_87313
    · exact prime_4431103
  · decide

private theorem prime_547828351246684330296604435667057 : Nat.Prime 547828351246684330296604435667057 := by
  apply certify 109 547828351246684330296604435667057 3 [2, 2, 2, 2, 2593, 2784479, 4742180254054871780153]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2593
    · exact prime_2784479
    · exact prime_4742180254054871780153
  · decide

private theorem prime_1919377940030884204847501065661881 : Nat.Prime 1919377940030884204847501065661881 := by
  apply certify 111 1919377940030884204847501065661881 13 [2, 2, 2, 3, 3, 5, 11, 283, 709, 43049, 111799, 501916711472849]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_43049
    · exact prime_111799
    · exact prime_501916711472849
  · decide

private theorem prime_4291596451029320127671622792962021 : Nat.Prime 4291596451029320127671622792962021 := by
  apply certify 112 4291596451029320127671622792962021 3 [2, 2, 5, 138157, 69644723831, 22301176096629103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_138157
    · exact prime_69644723831
    · exact prime_22301176096629103
  · decide

private theorem prime_4332256612059885570377464117129271 : Nat.Prime 4332256612059885570377464117129271 := by
  apply certify 112 4332256612059885570377464117129271 13 [2, 5, 11, 39384151018726232457976946519357]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_39384151018726232457976946519357
  · decide

private theorem prime_4353674274077152612229924283289529 : Nat.Prime 4353674274077152612229924283289529 := by
  apply certify 112 4353674274077152612229924283289529 3 [2, 2, 2, 544209284259644076528740535411191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_544209284259644076528740535411191
  · decide

private theorem prime_5854403824521658948002838306724407 : Nat.Prime 5854403824521658948002838306724407 := by
  apply certify 113 5854403824521658948002838306724407 13 [2, 3, 3, 325244656917869941555713239262467]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_325244656917869941555713239262467
  · decide

private theorem prime_8728722839728148950438773516125911 : Nat.Prime 8728722839728148950438773516125911 := by
  apply certify 113 8728722839728148950438773516125911 3 [2, 3, 3, 3, 3, 5, 7, 7, 13, 301753, 4229129, 172755379, 76734761]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_301753
    · exact prime_4229129
    · exact prime_172755379
    · exact prime_76734761
  · decide

private theorem prime_8927471402267581046519279246883149 : Nat.Prime 8927471402267581046519279246883149 := by
  apply certify 113 8927471402267581046519279246883149 2 [2, 2, 11, 61, 3326181595479724682011653966797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3326181595479724682011653966797
  · decide

private theorem prime_10083008327856819387631233691795831 : Nat.Prime 10083008327856819387631233691795831 := by
  apply certify 113 10083008327856819387631233691795831 14 [2, 3, 3, 3, 5, 7, 7, 7, 13, 3779, 806046605865037, 2749488097]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3779
    · exact prime_806046605865037
    · exact prime_2749488097
  · decide

private theorem prime_10199354227028077380346554950231267 : Nat.Prime 10199354227028077380346554950231267 := by
  apply certify 113 10199354227028077380346554950231267 2 [2, 443, 2311, 857539, 5808782661559138925239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2311
    · exact prime_857539
    · exact prime_5808782661559138925239
  · decide

private theorem prime_13772274086473168298431754483634871 : Nat.Prime 13772274086473168298431754483634871 := by
  apply certify 114 13772274086473168298431754483634871 3 [2, 3, 3, 5, 7, 7, 13, 67, 181, 15012953, 1319484256635353269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_15012953
    · exact prime_1319484256635353269
  · decide

private theorem prime_16215836216592582430767706837474711 : Nat.Prime 16215836216592582430767706837474711 := by
  apply certify 114 16215836216592582430767706837474711 7 [2, 3, 3, 5, 7, 7, 13, 282850797428790902333293333987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_282850797428790902333293333987
  · decide

private theorem prime_18381129088793398520112615541394341 : Nat.Prime 18381129088793398520112615541394341 := by
  apply certify 114 18381129088793398520112615541394341 10 [2, 2, 3, 3, 5, 7, 37, 8191, 748839683, 64279744106298619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8191
    · exact prime_748839683
    · exact prime_64279744106298619
  · decide

private theorem prime_20445364055402018245798327186106813 : Nat.Prime 20445364055402018245798327186106813 := by
  apply certify 114 20445364055402018245798327186106813 2 [2, 2, 131909, 2143391, 18078359818340669155837]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_131909
    · exact prime_2143391
    · exact prime_18078359818340669155837
  · decide

private theorem prime_21955323806655105438230893170096283 : Nat.Prime 21955323806655105438230893170096283 := by
  apply certify 115 21955323806655105438230893170096283 2 [2, 3, 23, 1531, 3910261, 26575400801610034464479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3910261
    · exact prime_26575400801610034464479
  · decide

private theorem prime_26203804858363495458610250304681863 : Nat.Prime 26203804858363495458610250304681863 := by
  apply certify 115 26203804858363495458610250304681863 5 [2, 627452897, 20881093213251588077861923]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · exact prime_627452897
    · exact prime_20881093213251588077861923
  · decide

private theorem prime_35087510256400186760423083821255271 : Nat.Prime 35087510256400186760423083821255271 := by
  apply certify 115 35087510256400186760423083821255271 3 [2, 3, 3, 5, 7, 7, 11, 13, 31, 1327, 3701, 533177, 685416913793621]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3701
    · exact prime_533177
    · exact prime_685416913793621
  · decide

private theorem prime_44831878006266304975052964998925997 : Nat.Prime 44831878006266304975052964998925997 := by
  apply certify 116 44831878006266304975052964998925997 5 [2, 2, 3, 547, 7013, 973900346954383075616880503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7013
    · exact prime_973900346954383075616880503
  · decide

private theorem prime_47454703407480999373580521322664391 : Nat.Prime 47454703407480999373580521322664391 := by
  apply certify 116 47454703407480999373580521322664391 7 [2, 3, 3, 3, 5, 7, 7, 13, 275915480013262395334499222761]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_275915480013262395334499222761
  · decide

private theorem prime_58311009309129572974412083906341829 : Nat.Prime 58311009309129572974412083906341829 := by
  apply certify 116 58311009309129572974412083906341829 2 [2, 2, 3, 3, 19, 307, 8020273, 165449, 209267980660493353]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8020273
    · exact prime_165449
    · exact prime_209267980660493353
  · decide

private theorem prime_104219015849284726827537173362017997 : Nat.Prime 104219015849284726827537173362017997 := by
  apply certify 117 104219015849284726827537173362017997 2 [2, 2, 3, 23773, 365326967039935805421897297221]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_23773
    · exact prime_365326967039935805421897297221
  · decide

private theorem prime_264467893691826242165043803466216583 : Nat.Prime 264467893691826242165043803466216583 := by
  apply certify 118 264467893691826242165043803466216583 5 [2, 3, 13, 381937, 42951383, 206685242544792159539]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_381937
    · exact prime_42951383
    · exact prime_206685242544792159539
  · decide

private theorem prime_357348508889331927850934325314006597 : Nat.Prime 357348508889331927850934325314006597 := by
  apply certify 119 357348508889331927850934325314006597 2 [2, 2, 7, 3167, 4029822149051963641243790036921]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3167
    · exact prime_4029822149051963641243790036921
  · decide

private theorem prime_372349384454324132946490231144265471 : Nat.Prime 372349384454324132946490231144265471 := by
  apply certify 119 372349384454324132946490231144265471 14 [2, 5, 7, 71, 89, 107, 1447, 5436907397176125568459271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5436907397176125568459271
  · decide

private theorem prime_484169583995842297145571080671749877 : Nat.Prime 484169583995842297145571080671749877 := by
  apply certify 119 484169583995842297145571080671749877 5 [2, 2, 3, 3, 23, 131, 3847777, 17038037, 68087348096733293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3847777
    · exact prime_17038037
    · exact prime_68087348096733293
  · decide

private theorem prime_628859726935328109050301120389396503 : Nat.Prime 628859726935328109050301120389396503 := by
  apply certify 119 628859726935328109050301120389396503 5 [2, 3, 7, 11, 113, 127481, 94490446719338138523727157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_127481
    · exact prime_94490446719338138523727157
  · decide

private theorem prime_822271938739546700183958415878813991 : Nat.Prime 822271938739546700183958415878813991 := by
  apply certify 120 822271938739546700183958415878813991 6 [2, 3, 3, 5, 7, 7, 7, 13, 857, 2467, 969137762847003074790391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2467
    · exact prime_969137762847003074790391
  · decide

private theorem prime_930368264126254414145567555155537519 : Nat.Prime 930368264126254414145567555155537519 := by
  apply certify 120 930368264126254414145567555155537519 11 [2, 3, 3, 3, 3, 3229, 4349, 408961495695090089218269359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3229
    · exact prime_4349
    · exact prime_408961495695090089218269359
  · decide

private theorem prime_1084292228487290335469049292826584231 : Nat.Prime 1084292228487290335469049292826584231 := by
  apply certify 120 1084292228487290335469049292826584231 3 [2, 3, 3, 5, 7, 7, 13, 83, 1489, 2712067, 56427550592677817939]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2712067
    · exact prime_56427550592677817939
  · decide

private theorem prime_1803307711880248444243253403807942851 : Nat.Prime 1803307711880248444243253403807942851 := by
  apply certify 121 1803307711880248444243253403807942851 2 [2, 5, 5, 17, 41, 43, 263, 5281, 30613433, 28301838716227133]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5281
    · exact prime_30613433
    · exact prime_28301838716227133
  · decide

private theorem prime_1881314193410889760603378648056060961 : Nat.Prime 1881314193410889760603378648056060961 := by
  apply certify 121 1881314193410889760603378648056060961 11 [2, 2, 2, 2, 2, 3, 5, 127, 30861453303984412083388757350001]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_30861453303984412083388757350001
  · decide

private theorem prime_1982383802524246872917802446073744391 : Nat.Prime 1982383802524246872917802446073744391 := by
  apply certify 121 1982383802524246872917802446073744391 3 [2, 3, 3, 3, 5, 7, 7, 13, 71, 97, 271, 5297939, 1165676970897258587]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5297939
    · exact prime_1165676970897258587
  · decide

private theorem prime_2137759652189319884466006213078967457 : Nat.Prime 2137759652189319884466006213078967457 := by
  apply certify 121 2137759652189319884466006213078967457 3 [2, 2, 2, 2, 2, 23, 707177, 4107266985241948614276734123]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_707177
    · exact prime_4107266985241948614276734123
  · decide

private theorem prime_2296301243823111928973786562593218357 : Nat.Prime 2296301243823111928973786562593218357 := by
  apply certify 121 2296301243823111928973786562593218357 14 [2, 2, 3, 3, 7, 7, 7, 11, 18464573, 915588409353579727797949]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_18464573
    · exact prime_915588409353579727797949
  · decide

private theorem prime_3392209902444201046628282933554385353 : Nat.Prime 3392209902444201046628282933554385353 := by
  apply certify 122 3392209902444201046628282933554385353 5 [2, 2, 2, 3, 11, 11, 12007, 21419, 4542055159884103749452311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_12007
    · exact prime_21419
    · exact prime_4542055159884103749452311
  · decide

private theorem prime_5099075432617627450632314139286501049 : Nat.Prime 5099075432617627450632314139286501049 := by
  apply certify 122 5099075432617627450632314139286501049 3 [2, 2, 2, 31, 449, 11959, 91115509, 42024856907729486179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11959
    · exact prime_91115509
    · exact prime_42024856907729486179
  · decide

private theorem prime_12508670483900032237335978016653981271 : Nat.Prime 12508670483900032237335978016653981271 := by
  apply certify 124 12508670483900032237335978016653981271 3 [2, 3, 3, 3, 5, 7, 7, 13, 103, 62137, 753499, 15081264925285593757]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_62137
    · exact prime_753499
    · exact prime_15081264925285593757
  · decide

private theorem prime_22142001920111445864349236867352957163 : Nat.Prime 22142001920111445864349236867352957163 := by
  apply certify 125 22142001920111445864349236867352957163 2 [2, 7, 67, 1305137, 1304249, 13867476271072475796473]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1305137
    · exact prime_1304249
    · exact prime_13867476271072475796473
  · decide

private theorem prime_26050311395535123596075891544355050533 : Nat.Prime 26050311395535123596075891544355050533 := by
  apply certify 125 26050311395535123596075891544355050533 3 [2, 2, 7, 930368264126254414145567555155537519]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_930368264126254414145567555155537519
  · decide

private theorem prime_30050978780313775579696948050063462631 : Nat.Prime 30050978780313775579696948050063462631 := by
  apply certify 125 30050978780313775579696948050063462631 6 [2, 3, 3, 5, 7, 7, 13, 59, 41341589, 214900538282426057151661]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_41341589
    · exact prime_214900538282426057151661
  · decide

private theorem prime_37338383184296177332610663622611333671 : Nat.Prime 37338383184296177332610663622611333671 := by
  apply certify 125 37338383184296177332610663622611333671 3 [2, 3, 3, 5, 7, 7, 13, 13, 13, 13, 19, 890111, 2454337, 7141863509995099]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_890111
    · exact prime_2454337
    · exact prime_7141863509995099
  · decide

private theorem prime_58566184904342801322109181041143767819 : Nat.Prime 58566184904342801322109181041143767819 := by
  apply certify 126 58566184904342801322109181041143767819 2 [2, 29, 43, 6066317, 3871019724218498522772760391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6066317
    · exact prime_3871019724218498522772760391
  · decide

private theorem prime_203623454691766024570137690201461470397 : Nat.Prime 203623454691766024570137690201461470397 := by
  apply certify 128 203623454691766024570137690201461470397 2 [2, 2, 47, 17477, 52859, 130079, 9013156948201759226761]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_17477
    · exact prime_52859
    · exact prime_130079
    · exact prime_9013156948201759226761
  · decide

private theorem prime_253225538062624700349146784344403949813 : Nat.Prime 253225538062624700349146784344403949813 := by
  apply certify 128 253225538062624700349146784344403949813 2 [2, 2, 3, 7, 34816548677, 86584967591351881952987509]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_34816548677
    · exact prime_86584967591351881952987509
  · decide

private theorem prime_328014913368004042403186143882733934631 : Nat.Prime 328014913368004042403186143882733934631 := by
  apply certify 128 328014913368004042403186143882733934631 3 [2, 3, 3, 5, 7, 7, 13, 12097, 472970405565656968926126901163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_12097
    · exact prime_472970405565656968926126901163
  · decide

private theorem prime_421430625983834170266732773199815112403 : Nat.Prime 421430625983834170266732773199815112403 := by
  apply certify 129 421430625983834170266732773199815112403 2 [2, 3, 23, 661, 17275147, 21328763, 12538862132449736249]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_17275147
    · exact prime_21328763
    · exact prime_12538862132449736249
  · decide

private theorem prime_1048080817931868439951947209203713078143 : Nat.Prime 1048080817931868439951947209203713078143 := by
  apply certify 130 1048080817931868439951947209203713078143 5 [2, 883, 3169, 187275874675619318938732849265573]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3169
    · exact prime_187275874675619318938732849265573
  · decide

private theorem prime_1073584025936975425055278374061343164421 : Nat.Prime 1073584025936975425055278374061343164421 := by
  apply certify 130 1073584025936975425055278374061343164421 2 [2, 2, 5, 19, 277, 10199354227028077380346554950231267]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10199354227028077380346554950231267
  · decide

private theorem prime_1231745889759835548484239095048252768687 : Nat.Prime 1231745889759835548484239095048252768687 := by
  apply certify 130 1231745889759835548484239095048252768687 5 [2, 7, 13, 229, 1283, 2633, 8748563248457413747295242883]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2633
    · exact prime_8748563248457413747295242883
  · decide

private theorem prime_1767217339287753325440697485527185874507 : Nat.Prime 1767217339287753325440697485527185874507 := by
  apply certify 131 1767217339287753325440697485527185874507 2 [2, 31, 6547, 4353674274077152612229924283289529]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6547
    · exact prime_4353674274077152612229924283289529
  · decide

private theorem prime_2026956600001341632630585259567339723271 : Nat.Prime 2026956600001341632630585259567339723271 := by
  apply certify 131 2026956600001341632630585259567339723271 12 [2, 3, 3, 5, 7, 7, 11, 13, 181, 641, 30067333, 921379003185596157353]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_30067333
    · exact prime_921379003185596157353
  · decide

private theorem prime_3901622664759812666920644972424913598013 : Nat.Prime 3901622664759812666920644972424913598013 := by
  apply certify 132 3901622664759812666920644972424913598013 5 [2, 2, 3, 3, 3, 43, 137, 26177, 649087, 15362623, 23493316528818527]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_26177
    · exact prime_649087
    · exact prime_15362623
    · exact prime_23493316528818527
  · decide

private theorem prime_8362681173996788685778507291892634635789 : Nat.Prime 8362681173996788685778507291892634635789 := by
  apply certify 133 8362681173996788685778507291892634635789 2 [2, 2, 7657110889, 273036439436001639370358976523]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_7657110889
    · exact prime_273036439436001639370358976523
  · decide

private theorem prime_12773687057997281101014275747321181582479 : Nat.Prime 12773687057997281101014275747321181582479 := by
  apply certify 134 12773687057997281101014275747321181582479 17 [2, 370662527, 17230885411296622791618581593657]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · exact prime_370662527
    · exact prime_17230885411296622791618581593657
  · decide

private theorem prime_26063802200546051144977624345787068210817 : Nat.Prime 26063802200546051144977624345787068210817 := by
  apply certify 135 26063802200546051144977624345787068210817 3 [2, 2, 2, 2, 2, 2, 2, 203623454691766024570137690201461470397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_203623454691766024570137690201461470397
  · decide

private theorem prime_38496076441999116869091919973365805963671 : Nat.Prime 38496076441999116869091919973365805963671 := by
  apply certify 135 38496076441999116869091919973365805963671 17 [2, 3, 3, 5, 7, 7, 13, 47, 200363, 11759591, 6063549474374119453249]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_200363
    · exact prime_11759591
    · exact prime_6063549474374119453249
  · decide

private theorem prime_44989060867312937611134501651688672203991 : Nat.Prime 44989060867312937611134501651688672203991 := by
  apply certify 136 44989060867312937611134501651688672203991 12 [2, 3, 3, 5, 7, 7, 13, 37, 41532617501, 510662490829758710085619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_41532617501
    · exact prime_510662490829758710085619
  · decide

private theorem prime_76014942313447088432944298901411691404151 : Nat.Prime 76014942313447088432944298901411691404151 := by
  apply certify 136 76014942313447088432944298901411691404151 11 [2, 3, 3, 5, 5, 7, 7, 13, 84407, 7541731, 416579142323387581112203]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_84407
    · exact prime_7541731
    · exact prime_416579142323387581112203
  · decide

private theorem prime_109505570645571493355638394154257002770943 : Nat.Prime 109505570645571493355638394154257002770943 := by
  apply certify 137 109505570645571493355638394154257002770943 5 [2, 3, 17, 1073584025936975425055278374061343164421]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1073584025936975425055278374061343164421
  · decide

private theorem prime_137192524835774535076675004305902784707047 : Nat.Prime 137192524835774535076675004305902784707047 := by
  apply certify 137 137192524835774535076675004305902784707047 5 [2, 139, 1381, 357348508889331927850934325314006597]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_357348508889331927850934325314006597
  · decide

private theorem prime_907289296042993504805800285151332101788791 : Nat.Prime 907289296042993504805800285151332101788791 := by
  apply certify 140 907289296042993504805800285151332101788791 3 [2, 3, 3, 5, 7, 7, 13, 13, 281, 4332256612059885570377464117129271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4332256612059885570377464117129271
  · decide

private theorem prime_919556558477933517469622919799336355616151 : Nat.Prime 919556558477933517469622919799336355616151 := by
  apply certify 140 919556558477933517469622919799336355616151 3 [2, 3, 3, 5, 5, 7, 7, 13, 337, 2503, 103333, 36804143170667553593777437]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2503
    · exact prime_103333
    · exact prime_36804143170667553593777437
  · decide

private theorem prime_1166955268701326124989398937657910409712791 : Nat.Prime 1166955268701326124989398937657910409712791 := by
  apply certify 140 1166955268701326124989398937657910409712791 11 [2, 3, 3, 3, 5, 7, 7, 13, 239, 70841, 94613, 270451, 15661343809894442633]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_70841
    · exact prime_94613
    · exact prime_270451
    · exact prime_15661343809894442633
  · decide

private theorem prime_1359387118476363134662130984928684280328071 : Nat.Prime 1359387118476363134662130984928684280328071 := by
  apply certify 140 1359387118476363134662130984928684280328071 14 [2, 3, 3, 5, 7, 7, 13, 89, 1201, 5189, 173671, 1796009, 137059363338129241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5189
    · exact prime_173671
    · exact prime_1796009
    · exact prime_137059363338129241
  · decide

private theorem prime_1703159832776550647417749568046763425183031 : Nat.Prime 1703159832776550647417749568046763425183031 := by
  apply certify 141 1703159832776550647417749568046763425183031 6 [2, 3, 3, 5, 7, 7, 13, 41, 26347253, 27501366000764348682526533167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_26347253
    · exact prime_27501366000764348682526533167
  · decide

private theorem prime_2000465373457608251341967096825347835804597 : Nat.Prime 2000465373457608251341967096825347835804597 := by
  apply certify 141 2000465373457608251341967096825347835804597 5 [2, 2, 17, 113, 1309811, 198762773828013012343233374635679]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1309811
    · exact prime_198762773828013012343233374635679
  · decide

private theorem prime_2170443129645843672548201734556634057706637 : Nat.Prime 2170443129645843672548201734556634057706637 := by
  apply certify 141 2170443129645843672548201734556634057706637 2 [2, 2, 5206447, 104219015849284726827537173362017997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5206447
    · exact prime_104219015849284726827537173362017997
  · decide

private theorem prime_3330190406030740368777772252361516925723979 : Nat.Prime 3330190406030740368777772252361516925723979 := by
  apply certify 142 3330190406030740368777772252361516925723979 2 [2, 3, 3, 3, 3, 3, 3, 3, 13, 58566184904342801322109181041143767819]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_58566184904342801322109181041143767819
  · decide

private theorem prime_4161618247709687995138311328962501527197591 : Nat.Prime 4161618247709687995138311328962501527197591 := by
  apply certify 142 4161618247709687995138311328962501527197591 6 [2, 3, 3, 5, 7, 7, 7, 13, 59, 10687, 16446535860135727853939427687233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_10687
    · exact prime_16446535860135727853939427687233
  · decide

private theorem prime_9457227291415113575523544799355491713041679 : Nat.Prime 9457227291415113575523544799355491713041679 := by
  apply certify 143 9457227291415113575523544799355491713041679 6 [2, 3, 874063, 1803307711880248444243253403807942851]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_874063
    · exact prime_1803307711880248444243253403807942851
  · decide

private theorem prime_17916733204766187017824792354751808768624761 : Nat.Prime 17916733204766187017824792354751808768624761 := by
  apply certify 144 17916733204766187017824792354751808768624761 3 [2, 2, 2, 5, 137, 1637, 249421, 8007493092998156533649971205131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_249421
    · exact prime_8007493092998156533649971205131
  · decide

private theorem prime_19288502240857235392261632542882843806240471 : Nat.Prime 19288502240857235392261632542882843806240471 := by
  apply certify 144 19288502240857235392261632542882843806240471 7 [2, 3, 3, 3, 5, 7, 7, 13, 5077, 66533, 100237, 820597, 4036389376502708297]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5077
    · exact prime_66533
    · exact prime_100237
    · exact prime_820597
    · exact prime_4036389376502708297
  · decide

private theorem prime_22374588232893000485382238319643027885247831 : Nat.Prime 22374588232893000485382238319643027885247831 := by
  apply certify 145 22374588232893000485382238319643027885247831 14 [2, 3, 3, 5, 7, 7, 11, 13, 19, 233, 241, 33254763233920917284100076621963]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_33254763233920917284100076621963
  · decide

private theorem prime_23933317443127689206568215888438298780588391 : Nat.Prime 23933317443127689206568215888438298780588391 := by
  apply certify 145 23933317443127689206568215888438298780588391 6 [2, 3, 3, 5, 7, 7, 13, 23, 97, 181, 11057, 93498685391998782869320027529]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11057
    · exact prime_93498685391998782869320027529
  · decide

private theorem prime_37977566113756765112375756329437430553065111 : Nat.Prime 37977566113756765112375756329437430553065111 := by
  apply certify 145 37977566113756765112375756329437430553065111 6 [2, 3, 3, 5, 7, 7, 13, 4253, 13001, 13417, 12917, 69128314239996942576851]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4253
    · exact prime_13001
    · exact prime_13417
    · exact prime_12917
    · exact prime_69128314239996942576851
  · decide

private theorem prime_58767384250267396086792879275963791716064711 : Nat.Prime 58767384250267396086792879275963791716064711 := by
  apply certify 146 58767384250267396086792879275963791716064711 3 [2, 3, 3, 3, 5, 7, 7, 13, 79, 197, 21955323806655105438230893170096283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_21955323806655105438230893170096283
  · decide

private theorem prime_59353099436873758889093775417852090960013111 : Nat.Prime 59353099436873758889093775417852090960013111 := by
  apply certify 146 59353099436873758889093775417852090960013111 11 [2, 3, 3, 3, 5, 7, 7, 13, 241, 158617, 5623207, 1605422558951164081374991]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_158617
    · exact prime_5623207
    · exact prime_1605422558951164081374991
  · decide

private theorem prime_321755598094943236542218288089006749387104071 : Nat.Prime 321755598094943236542218288089006749387104071 := by
  apply certify 148 321755598094943236542218288089006749387104071 6 [2, 3, 3, 3, 5, 7, 7, 13, 449, 641, 4729, 15803, 86978054771306326076975171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4729
    · exact prime_15803
    · exact prime_86978054771306326076975171
  · decide

private theorem prime_392141200129338521464685033922875429127732523 : Nat.Prime 392141200129338521464685033922875429127732523 := by
  apply certify 149 392141200129338521464685033922875429127732523 3 [2, 3, 3191842611007, 64400347171, 317951989225923744371]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3191842611007
    · exact prime_64400347171
    · exact prime_317951989225923744371
  · decide

private theorem prime_422731265919225309181261739305059100517453671 : Nat.Prime 422731265919225309181261739305059100517453671 := by
  apply certify 149 422731265919225309181261739305059100517453671 3 [2, 3, 3, 3, 3, 3, 5, 7, 7, 11, 11, 13, 13, 541, 20177, 15905088226589187393931179217]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_20177
    · exact prime_15905088226589187393931179217
  · decide

private theorem prime_477032787621561728391911237195833386693105293 : Nat.Prime 477032787621561728391911237195833386693105293 := by
  apply certify 149 477032787621561728391911237195833386693105293 2 [2, 2, 2273, 15467, 3392209902444201046628282933554385353]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2273
    · exact prime_15467
    · exact prime_3392209902444201046628282933554385353
  · decide

private theorem prime_954829150251201866893871767376134363741739911 : Nat.Prime 954829150251201866893871767376134363741739911 := by
  apply certify 150 954829150251201866893871767376134363741739911 6 [2, 3, 3, 3, 5, 7, 7, 13, 948287, 5854403824521658948002838306724407]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_948287
    · exact prime_5854403824521658948002838306724407
  · decide

private theorem prime_1262475198301727302292532814327822171438210951 : Nat.Prime 1262475198301727302292532814327822171438210951 := by
  apply certify 150 1262475198301727302292532814327822171438210951 3 [2, 3, 3, 5, 5, 7, 7, 13, 13, 23, 83639, 264385631, 666120870258934206249173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_83639
    · exact prime_264385631
    · exact prime_666120870258934206249173
  · decide

private theorem prime_2022940021738163234196878450090337554763376951 : Nat.Prime 2022940021738163234196878450090337554763376951 := by
  apply certify 151 2022940021738163234196878450090337554763376951 22 [2, 3, 3, 5, 5, 7, 7, 13, 151, 263, 1471, 4787, 19645831, 1284552505801063372693]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4787
    · exact prime_19645831
    · exact prime_1284552505801063372693
  · decide

private theorem prime_2204251486478429578770429090292570562588036311 : Nat.Prime 2204251486478429578770429090292570562588036311 := by
  apply certify 151 2204251486478429578770429090292570562588036311 6 [2, 3, 3, 3, 5, 7, 7, 13, 241, 2647, 289637, 36691, 1890485597218762965480041]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2647
    · exact prime_289637
    · exact prime_36691
    · exact prime_1890485597218762965480041
  · decide

private theorem prime_2416225048359540781552604014024901329225747831 : Nat.Prime 2416225048359540781552604014024901329225747831 := by
  apply certify 151 2416225048359540781552604014024901329225747831 7 [2, 3, 3, 5, 7, 7, 13, 1657, 3161209, 89000257, 60055210957297, 1505350963]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3161209
    · exact prime_89000257
    · exact prime_60055210957297
    · exact prime_1505350963
  · decide

private theorem prime_2982118537692130354826128041879311073917294071 : Nat.Prime 2982118537692130354826128041879311073917294071 := by
  apply certify 152 2982118537692130354826128041879311073917294071 15 [2, 3, 3, 5, 7, 7, 13, 12120599, 4291596451029320127671622792962021]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_12120599
    · exact prime_4291596451029320127671622792962021
  · decide

private theorem prime_3629888722838835154551930677355662021462852771 : Nat.Prime 3629888722838835154551930677355662021462852771 := by
  apply certify 152 3629888722838835154551930677355662021462852771 6 [2, 5, 7, 29, 29, 2477, 45439, 547828351246684330296604435667057]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2477
    · exact prime_45439
    · exact prime_547828351246684330296604435667057
  · decide

private theorem prime_7469841148321067689235516564026553852462773811 : Nat.Prime 7469841148321067689235516564026553852462773811 := by
  apply certify 153 7469841148321067689235516564026553852462773811 2 [2, 5, 325298833, 2296301243823111928973786562593218357]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_325298833
    · exact prime_2296301243823111928973786562593218357
  · decide

private theorem prime_15199021364016732441790175996893283993827422151 : Nat.Prime 15199021364016732441790175996893283993827422151 := by
  apply certify 154 15199021364016732441790175996893283993827422151 7 [2, 3, 3, 3, 5, 5, 7, 7, 7, 13, 6781, 372349384454324132946490231144265471]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_6781
    · exact prime_372349384454324132946490231144265471
  · decide

private theorem prime_19000844929599395780464185140724331057381385857 : Nat.Prime 19000844929599395780464185140724331057381385857 := by
  apply certify 154 19000844929599395780464185140724331057381385857 5 [2, 2, 2, 2, 2, 2, 2, 3, 29, 263, 751, 1931, 23021, 3736219, 52012678896499652925943]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_23021
    · exact prime_3736219
    · exact prime_52012678896499652925943
  · decide

private theorem prime_25578563961945352444713429577548085930943355031 : Nat.Prime 25578563961945352444713429577548085930943355031 := by
  apply certify 155 25578563961945352444713429577548085930943355031 6 [2, 3, 3, 3, 3, 5, 7, 7, 11, 13, 173, 26050311395535123596075891544355050533]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_26050311395535123596075891544355050533
  · decide

private theorem prime_34450647843450264103732058896658151445870159351 : Nat.Prime 34450647843450264103732058896658151445870159351 := by
  apply certify 155 34450647843450264103732058896658151445870159351 3 [2, 3, 3, 5, 5, 7, 7, 11, 13, 17, 4349687, 147756241030974519448450404225331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4349687
    · exact prime_147756241030974519448450404225331
  · decide

private theorem prime_46992401596985499248807031331275803766454460551 : Nat.Prime 46992401596985499248807031331275803766454460551 := by
  apply certify 156 46992401596985499248807031331275803766454460551 3 [2, 3, 3, 5, 5, 7, 7, 13, 389, 421430625983834170266732773199815112403]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_421430625983834170266732773199815112403
  · decide

private theorem prime_117096954709374078145573071275340177137377795831 : Nat.Prime 117096954709374078145573071275340177137377795831 := by
  apply certify 157 117096954709374078145573071275340177137377795831 3 [2, 3, 3, 3, 5, 7, 7, 13, 23, 61, 227, 2137759652189319884466006213078967457]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2137759652189319884466006213078967457
  · decide

private theorem prime_118495838895061459719611173829425281600148315351 : Nat.Prime 118495838895061459719611173829425281600148315351 := by
  apply certify 157 118495838895061459719611173829425281600148315351 17 [2, 3, 3, 3, 3, 5, 5, 7, 7, 13, 1024523, 44831878006266304975052964998925997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1024523
    · exact prime_44831878006266304975052964998925997
  · decide

private theorem prime_131837041667322887995653731874134633346021405991 : Nat.Prime 131837041667322887995653731874134633346021405991 := by
  apply certify 157 131837041667322887995653731874134633346021405991 3 [2, 3, 3, 3, 5, 7, 7, 7, 13, 109505570645571493355638394154257002770943]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_109505570645571493355638394154257002770943
  · decide

private theorem prime_171187188408769383534388937742323772099744043351 : Nat.Prime 171187188408769383534388937742323772099744043351 := by
  apply certify 157 171187188408769383534388937742323772099744043351 12 [2, 3, 3, 5, 5, 7, 7, 7, 13, 4172789, 20445364055402018245798327186106813]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4172789
    · exact prime_20445364055402018245798327186106813
  · decide

private theorem prime_190919815977742345342029683227885765351755716071 : Nat.Prime 190919815977742345342029683227885765351755716071 := by
  apply certify 158 190919815977742345342029683227885765351755716071 3 [2, 3, 3, 5, 7, 7, 13, 3330190406030740368777772252361516925723979]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3330190406030740368777772252361516925723979
  · decide

private theorem prime_204491554778976718207833152702004847832267615911 : Nat.Prime 204491554778976718207833152702004847832267615911 := by
  apply certify 158 204491554778976718207833152702004847832267615911 6 [2, 3, 3, 5, 7, 7, 11, 13, 19, 3347, 5099075432617627450632314139286501049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3347
    · exact prime_5099075432617627450632314139286501049
  · decide

private theorem prime_266899696367691382633578594055986297835276874233 : Nat.Prime 266899696367691382633578594055986297835276874233 := by
  apply certify 158 266899696367691382633578594055986297835276874233 5 [2, 2, 2, 3, 181, 3547, 9024779, 1919377940030884204847501065661881]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3547
    · exact prime_9024779
    · exact prime_1919377940030884204847501065661881
  · decide

private theorem prime_341677947196156472121846810964533555086571203191 : Nat.Prime 341677947196156472121846810964533555086571203191 := by
  apply certify 158 341677947196156472121846810964533555086571203191 7 [2, 3, 3, 3, 5, 7, 7, 13, 2113, 209659, 14020297, 32219827, 9927052707428230697]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2113
    · exact prime_209659
    · exact prime_14020297
    · exact prime_32219827
    · exact prime_9927052707428230697
  · decide

private theorem prime_350091187824879784541496403508541604008014780551 : Nat.Prime 350091187824879784541496403508541604008014780551 := by
  apply certify 158 350091187824879784541496403508541604008014780551 3 [2, 3, 3, 3, 3, 5, 5, 7, 7, 13, 17, 293, 4728013, 5762242349361188408956558053271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4728013
    · exact prime_5762242349361188408956558053271
  · decide

private theorem prime_516697212439117848884498643693974195601317720071 : Nat.Prime 516697212439117848884498643693974195601317720071 := by
  apply certify 159 516697212439117848884498643693974195601317720071 6 [2, 3, 3, 3, 3, 3, 5, 7, 7, 13, 271, 1231745889759835548484239095048252768687]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1231745889759835548484239095048252768687
  · decide

private theorem prime_866406845776204864212128339229948783415014827911 : Nat.Prime 866406845776204864212128339229948783415014827911 := by
  apply certify 160 866406845776204864212128339229948783415014827911 3 [2, 3, 3, 5, 7, 7, 13, 62873, 9173, 26203804858363495458610250304681863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_62873
    · exact prime_9173
    · exact prime_26203804858363495458610250304681863
  · decide

private theorem prime_1720300197904870215741524604914957871400163190151 : Nat.Prime 1720300197904870215741524604914957871400163190151 := by
  apply certify 161 1720300197904870215741524604914957871400163190151 6 [2, 3, 3, 3, 5, 5, 7, 7, 13, 2000465373457608251341967096825347835804597]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2000465373457608251341967096825347835804597
  · decide

private theorem prime_1979739849527181992913627233058728632265152501831 : Nat.Prime 1979739849527181992913627233058728632265152501831 := by
  apply certify 161 1979739849527181992913627233058728632265152501831 11 [2, 3, 3, 3, 3, 5, 7, 7, 13, 19, 19, 509, 2339, 8927471402267581046519279246883149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2339
    · exact prime_8927471402267581046519279246883149
  · decide

private theorem prime_2660980251964222290553192926040273157960531258311 : Nat.Prime 2660980251964222290553192926040273157960531258311 := by
  apply certify 161 2660980251964222290553192926040273157960531258311 6 [2, 3, 3, 5, 7, 7, 13, 283, 39161, 345769, 12112490433755753966010756599681]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_39161
    · exact prime_345769
    · exact prime_12112490433755753966010756599681
  · decide

private theorem prime_2926474418431088192761313521601017751516749481671 : Nat.Prime 2926474418431088192761313521601017751516749481671 := by
  apply certify 162 2926474418431088192761313521601017751516749481671 11 [2, 3, 3, 3, 3, 5, 7, 7, 13, 1367, 8290561, 500458243434082313719975586930453]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8290561
    · exact prime_500458243434082313719975586930453
  · decide

private theorem prime_5456500181804238008580501616719800664585448914631 : Nat.Prime 5456500181804238008580501616719800664585448914631 := by
  apply certify 162 5456500181804238008580501616719800664585448914631 3 [2, 3, 3, 5, 7, 7, 7, 13, 13, 19, 59, 11467, 213281, 381490077480694337392967594563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11467
    · exact prime_213281
    · exact prime_381490077480694337392967594563
  · decide

private theorem prime_14352782451665676893768381122291666342697801867431 : Nat.Prime 14352782451665676893768381122291666342697801867431 := by
  apply certify 164 14352782451665676893768381122291666342697801867431 6 [2, 3, 3, 5, 7, 7, 11, 13, 23, 406327, 456349, 18587533, 287103906497934086076473]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_406327
    · exact prime_456349
    · exact prime_18587533
    · exact prime_287103906497934086076473
  · decide

private theorem prime_15057950326820252291655059149260452313173440440631 : Nat.Prime 15057950326820252291655059149260452313173440440631 := by
  apply certify 164 15057950326820252291655059149260452313173440440631 7 [2, 3, 3, 5, 7, 7, 13, 101, 1423, 3299, 6395867, 86611568749005082895392892329]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3299
    · exact prime_6395867
    · exact prime_86611568749005082895392892329
  · decide

private theorem prime_15771902409934021724378660793311941231735327883191 : Nat.Prime 15771902409934021724378660793311941231735327883191 := by
  apply certify 164 15771902409934021724378660793311941231735327883191 3 [2, 3, 3, 5, 7, 7, 7, 7, 13, 1439, 3901622664759812666920644972424913598013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3901622664759812666920644972424913598013
  · decide

private theorem prime_16045635659413298712784264029557858099196848523031 : Nat.Prime 16045635659413298712784264029557858099196848523031 := by
  apply certify 164 16045635659413298712784264029557858099196848523031 3 [2, 3, 3, 3, 5, 7, 7, 13, 67, 1321, 8929, 25946861, 4549759721342645789324372959]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8929
    · exact prime_25946861
    · exact prime_4549759721342645789324372959
  · decide

private theorem prime_115507119304604116676497342435938593171198837792551 : Nat.Prime 115507119304604116676497342435938593171198837792551 := by
  apply certify 167 115507119304604116676497342435938593171198837792551 3 [2, 3, 3, 5, 5, 7, 7, 13, 2099, 725891, 264467893691826242165043803466216583]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2099
    · exact prime_725891
    · exact prime_264467893691826242165043803466216583
  · decide

private theorem prime_223921513174750154510607872042331790382284615769911 : Nat.Prime 223921513174750154510607872042331790382284615769911 := by
  apply certify 168 223921513174750154510607872042331790382284615769911 6 [2, 3, 3, 5, 7, 7, 7, 13, 59, 9457227291415113575523544799355491713041679]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_9457227291415113575523544799355491713041679
  · decide

private theorem prime_257476713059231031199506917252768430019621802752951 : Nat.Prime 257476713059231031199506917252768430019621802752951 := by
  apply certify 168 257476713059231031199506917252768430019621802752951 11 [2, 3, 3, 5, 5, 7, 7, 13, 2221, 37951651, 16556503, 192285791, 3347271753914079881]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2221
    · exact prime_37951651
    · exact prime_16556503
    · exact prime_192285791
    · exact prime_3347271753914079881
  · decide

private theorem prime_684978022306429828147195850494772335186408241464951 : Nat.Prime 684978022306429828147195850494772335186408241464951 := by
  apply certify 169 684978022306429828147195850494772335186408241464951 14 [2, 3, 3, 3, 3, 3, 5, 5, 7, 7, 7, 13, 43, 61, 89, 7793, 230221, 814889, 37044737533247764702273]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7793
    · exact prime_230221
    · exact prime_814889
    · exact prime_37044737533247764702273
  · decide

private theorem prime_882895238708560293165025319629289404386495751593271 : Nat.Prime 882895238708560293165025319629289404386495751593271 := by
  apply certify 170 882895238708560293165025319629289404386495751593271 3 [2, 3, 3, 5, 7, 7, 13, 60816263, 253225538062624700349146784344403949813]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_60816263
    · exact prime_253225538062624700349146784344403949813
  · decide

private theorem prime_959041896389889729421867922071471357965179686785031 : Nat.Prime 959041896389889729421867922071471357965179686785031 := by
  apply certify 170 959041896389889729421867922071471357965179686785031 15 [2, 3, 3, 5, 7, 7, 13, 13, 37, 1259, 105411661, 18671, 14035522868613505818603736859]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_105411661
    · exact prime_18671
    · exact prime_14035522868613505818603736859
  · decide

private theorem prime_1202940412315598880479753165788910384135024499735511 : Nat.Prime 1202940412315598880479753165788910384135024499735511 := by
  apply certify 170 1202940412315598880479753165788910384135024499735511 6 [2, 3, 3, 5, 7, 7, 13, 11873321, 1767217339287753325440697485527185874507]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11873321
    · exact prime_1767217339287753325440697485527185874507
  · decide

private theorem prime_1266593858049526197947894580443543004962529911721751 : Nat.Prime 1266593858049526197947894580443543004962529911721751 := by
  apply certify 170 1266593858049526197947894580443543004962529911721751 7 [2, 3, 3, 3, 5, 5, 5, 7, 7, 13, 71, 349, 17359, 10207677409, 67090149099087788043949237]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_17359
    · exact prime_10207677409
    · exact prime_67090149099087788043949237
  · decide

private theorem prime_3267955319441800080282035202353177698559024553545431 : Nat.Prime 3267955319441800080282035202353177698559024553545431 := by
  apply certify 172 3267955319441800080282035202353177698559024553545431 3 [2, 3, 3, 3, 5, 7, 7, 13, 19000844929599395780464185140724331057381385857]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_19000844929599395780464185140724331057381385857
  · decide

private theorem prime_4830661204531429020254339438493956393180936980090471 : Nat.Prime 4830661204531429020254339438493956393180936980090471 := by
  apply certify 172 4830661204531429020254339438493956393180936980090471 3 [2, 3, 3, 3, 5, 7, 7, 13, 13, 79, 2141, 12773687057997281101014275747321181582479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2141
    · exact prime_12773687057997281101014275747321181582479
  · decide

private theorem prime_10860356353649303477536505443201424271059970774044551 : Nat.Prime 10860356353649303477536505443201424271059970774044551 := by
  apply certify 173 10860356353649303477536505443201424271059970774044551 3 [2, 3, 3, 5, 5, 7, 7, 13, 17, 73, 29129, 1048080817931868439951947209203713078143]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_29129
    · exact prime_1048080817931868439951947209203713078143
  · decide

private theorem prime_15351454932095284155709853666473575229727626144684471 : Nat.Prime 15351454932095284155709853666473575229727626144684471 := by
  apply certify 174 15351454932095284155709853666473575229727626144684471 6 [2, 3, 3, 5, 7, 7, 13, 29, 53, 3709, 5399, 100493, 86574055170170131374372417342989]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3709
    · exact prime_5399
    · exact prime_100493
    · exact prime_86574055170170131374372417342989
  · decide

private theorem prime_34540889909216641101438546561516092738663162503432471 : Nat.Prime 34540889909216641101438546561516092738663162503432471 := by
  apply certify 175 34540889909216641101438546561516092738663162503432471 12 [2, 3, 3, 3, 5, 7, 7, 13, 421, 477032787621561728391911237195833386693105293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_477032787621561728391911237195833386693105293
  · decide

private theorem prime_38498781288864827590935504360568019182736089631864551 : Nat.Prime 38498781288864827590935504360568019182736089631864551 := by
  apply certify 175 38498781288864827590935504360568019182736089631864551 3 [2, 3, 3, 5, 5, 7, 7, 13, 37, 3629888722838835154551930677355662021462852771]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3629888722838835154551930677355662021462852771
  · decide

private theorem prime_39954731395293193396234797067719388080022498756326871 : Nat.Prime 39954731395293193396234797067719388080022498756326871 := by
  apply certify 175 39954731395293193396234797067719388080022498756326871 3 [2, 3, 3, 5, 7, 7, 11, 13, 467, 16223, 8362681173996788685778507291892634635789]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_16223
    · exact prime_8362681173996788685778507291892634635789
  · decide

private theorem prime_66387736625084428367239370513639817983139750070221271 : Nat.Prime 66387736625084428367239370513639817983139750070221271 := by
  apply certify 176 66387736625084428367239370513639817983139750070221271 3 [2, 3, 3, 5, 7, 7, 13, 2953, 392141200129338521464685033922875429127732523]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2953
    · exact prime_392141200129338521464685033922875429127732523
  · decide

private theorem prime_350887643012268135207207970852559974733389613687277751 : Nat.Prime 350887643012268135207207970852559974733389613687277751 := by
  apply certify 178 350887643012268135207207970852559974733389613687277751 7 [2, 3, 3, 5, 5, 5, 7, 7, 13, 47, 73, 149, 487971329, 3853937, 254647971355368903779344441]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_487971329
    · exact prime_3853937
    · exact prime_254647971355368903779344441
  · decide

private theorem prime_469092879531411456114209756426203412136048449929484071 : Nat.Prime 469092879531411456114209756426203412136048449929484071 := by
  apply certify 179 469092879531411456114209756426203412136048449929484071 6 [2, 3, 3, 3, 5, 7, 7, 13, 59, 131, 443, 701, 2347, 484169583995842297145571080671749877]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2347
    · exact prime_484169583995842297145571080671749877
  · decide

private theorem prime_495123177617406192337900438089258752510170471725378631 : Nat.Prime 495123177617406192337900438089258752510170471725378631 := by
  apply certify 179 495123177617406192337900438089258752510170471725378631 3 [2, 3, 3, 3, 5, 7, 7, 13, 131, 281, 41569147, 1881314193410889760603378648056060961]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_41569147
    · exact prime_1881314193410889760603378648056060961
  · decide

private theorem prime_833214867198453285686225322310093791990501286156323991 : Nat.Prime 833214867198453285686225322310093791990501286156323991 := by
  apply certify 180 833214867198453285686225322310093791990501286156323991 3 [2, 3, 3, 5, 7, 7, 13, 13, 797, 53819, 26063802200546051144977624345787068210817]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_53819
    · exact prime_26063802200546051144977624345787068210817
  · decide

private theorem prime_988166283192912310747962731553496663344243466732736791 : Nat.Prime 988166283192912310747962731553496663344243466732736791 := by
  apply certify 180 988166283192912310747962731553496663344243466732736791 3 [2, 3, 3, 3, 5, 7, 7, 13, 3527, 32561, 6303164227, 7937157866031736053431854283309]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3527
    · exact prime_32561
    · exact prime_6303164227
    · exact prime_7937157866031736053431854283309
  · decide

private theorem prime_1579799468299647484391464415267104564082277444514700071 : Nat.Prime 1579799468299647484391464415267104564082277444514700071 := by
  apply certify 181 1579799468299647484391464415267104564082277444514700071 3 [2, 3, 3, 5, 7, 7, 7, 13, 17, 31, 7469841148321067689235516564026553852462773811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7469841148321067689235516564026553852462773811
  · decide

private theorem prime_1739538164208129727967496741910062474109957253635126711 : Nat.Prime 1739538164208129727967496741910062474109957253635126711 := by
  apply certify 181 1739538164208129727967496741910062474109957253635126711 7 [2, 3, 3, 5, 7, 7, 13, 1669, 30881, 936161, 628859726935328109050301120389396503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_30881
    · exact prime_936161
    · exact prime_628859726935328109050301120389396503
  · decide

private theorem prime_1874407859011912334389547553156111975255300506391556711 : Nat.Prime 1874407859011912334389547553156111975255300506391556711 := by
  apply certify 181 1874407859011912334389547553156111975255300506391556711 3 [2, 3, 3, 5, 7, 7, 7, 13, 15823, 2369291, 101356457071, 25989881, 47295646851960363887]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_15823
    · exact prime_2369291
    · exact prime_101356457071
    · exact prime_25989881
    · exact prime_47295646851960363887
  · decide

private theorem prime_3195853844953592499384180270361349325698588661648425191 : Nat.Prime 3195853844953592499384180270361349325698588661648425191 := by
  apply certify 182 3195853844953592499384180270361349325698588661648425191 6 [2, 3, 3, 3, 5, 7, 7, 13, 8561213, 2170443129645843672548201734556634057706637]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8561213
    · exact prime_2170443129645843672548201734556634057706637
  · decide

private theorem prime_7916499414830399975497029366952659509796475553960058151 : Nat.Prime 7916499414830399975497029366952659509796475553960058151 := by
  apply certify 183 7916499414830399975497029366952659509796475553960058151 11 [2, 3, 3, 3, 3, 5, 5, 7, 7, 13, 383614981, 70329643, 113737782459363014811049996969313]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_383614981
    · exact prime_70329643
    · exact prime_113737782459363014811049996969313
  · decide

private theorem prime_8814519876527834202334578060095412467800513597235041351 : Nat.Prime 8814519876527834202334578060095412467800513597235041351 := by
  apply certify 183 8814519876527834202334578060095412467800513597235041351 6 [2, 3, 3, 3, 5, 5, 7, 7, 13, 572093, 17916733204766187017824792354751808768624761]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_572093
    · exact prime_17916733204766187017824792354751808768624761
  · decide

private theorem prime_10497540068691625001476025919485479769361040349621176951 : Nat.Prime 10497540068691625001476025919485479769361040349621176951 := by
  apply certify 183 10497540068691625001476025919485479769361040349621176951 6 [2, 3, 3, 5, 5, 7, 7, 13, 163, 1483, 2693, 152791, 171697, 2144420773938910966989722200957]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2693
    · exact prime_152791
    · exact prime_171697
    · exact prime_2144420773938910966989722200957
  · decide

private theorem prime_27387933697924955091549704651888733113008203849070963111 : Nat.Prime 27387933697924955091549704651888733113008203849070963111 := by
  apply certify 185 27387933697924955091549704651888733113008203849070963111 14 [2, 3, 3, 3, 5, 7, 7, 13, 347, 8220139, 3037213, 18381129088793398520112615541394341]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_8220139
    · exact prime_3037213
    · exact prime_18381129088793398520112615541394341
  · decide

private theorem prime_30648623264297773173665270776851077993157535669155113671 : Nat.Prime 30648623264297773173665270776851077993157535669155113671 := by
  apply certify 185 30648623264297773173665270776851077993157535669155113671 11 [2, 3, 3, 5, 7, 7, 13, 2003, 266899696367691382633578594055986297835276874233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2003
    · exact prime_266899696367691382633578594055986297835276874233
  · decide

private theorem prime_33117157159350235851351095462093137867952889701182251031 : Nat.Prime 33117157159350235851351095462093137867952889701182251031 := by
  apply certify 185 33117157159350235851351095462093137867952889701182251031 14 [2, 3, 3, 3, 5, 7, 7, 13, 211, 11969, 3443441, 22142001920111445864349236867352957163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11969
    · exact prime_3443441
    · exact prime_22142001920111445864349236867352957163
  · decide

private theorem prime_33602204665103412513555675447831305003994736731265876951 : Nat.Prime 33602204665103412513555675447831305003994736731265876951 := by
  apply certify 185 33602204665103412513555675447831305003994736731265876951 19 [2, 3, 3, 5, 5, 7, 7, 7, 13, 17, 79, 97, 937, 137192524835774535076675004305902784707047]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_137192524835774535076675004305902784707047
  · decide

private theorem prime_36919127643157223537290286393475088344793713842160781591 : Nat.Prime 36919127643157223537290286393475088344793713842160781591 := by
  apply certify 185 36919127643157223537290286393475088344793713842160781591 3 [2, 3, 3, 3, 5, 7, 7, 13, 47, 761, 832236015832201, 7211393813833056482623090392623]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_832236015832201
    · exact prime_7211393813833056482623090392623
  · decide

private theorem prime_49540277382967811814982994655795452110530135905167522471 : Nat.Prime 49540277382967811814982994655795452110530135905167522471 := by
  apply certify 186 49540277382967811814982994655795452110530135905167522471 23 [2, 3, 3, 3, 3, 3, 3, 5, 7, 7, 11, 13, 23, 23, 593, 53019773, 58311009309129572974412083906341829]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_53019773
    · exact prime_58311009309129572974412083906341829
  · decide

theorem term_2009108328223069778059694405431 : 2009108328223069778059694405431 ∈ OMA.S_oeis_a302987.S :=
  membership 101 2009108328223069778059694405431 prime_2009108328223069778059694405431 (by decide) (by decide)

theorem term_13747248280100747490071244230071 : 13747248280100747490071244230071 ∈ OMA.S_oeis_a302987.S :=
  membership 104 13747248280100747490071244230071 prime_13747248280100747490071244230071 (by decide) (by decide)

theorem term_8728722839728148950438773516125911 : 8728722839728148950438773516125911 ∈ OMA.S_oeis_a302987.S :=
  membership 113 8728722839728148950438773516125911 prime_8728722839728148950438773516125911 (by decide) (by decide)

theorem term_10083008327856819387631233691795831 : 10083008327856819387631233691795831 ∈ OMA.S_oeis_a302987.S :=
  membership 113 10083008327856819387631233691795831 prime_10083008327856819387631233691795831 (by decide) (by decide)

theorem term_13772274086473168298431754483634871 : 13772274086473168298431754483634871 ∈ OMA.S_oeis_a302987.S :=
  membership 114 13772274086473168298431754483634871 prime_13772274086473168298431754483634871 (by decide) (by decide)

theorem term_16215836216592582430767706837474711 : 16215836216592582430767706837474711 ∈ OMA.S_oeis_a302987.S :=
  membership 114 16215836216592582430767706837474711 prime_16215836216592582430767706837474711 (by decide) (by decide)

theorem term_35087510256400186760423083821255271 : 35087510256400186760423083821255271 ∈ OMA.S_oeis_a302987.S :=
  membership 115 35087510256400186760423083821255271 prime_35087510256400186760423083821255271 (by decide) (by decide)

theorem term_47454703407480999373580521322664391 : 47454703407480999373580521322664391 ∈ OMA.S_oeis_a302987.S :=
  membership 116 47454703407480999373580521322664391 prime_47454703407480999373580521322664391 (by decide) (by decide)

theorem term_822271938739546700183958415878813991 : 822271938739546700183958415878813991 ∈ OMA.S_oeis_a302987.S :=
  membership 120 822271938739546700183958415878813991 prime_822271938739546700183958415878813991 (by decide) (by decide)

theorem term_1084292228487290335469049292826584231 : 1084292228487290335469049292826584231 ∈ OMA.S_oeis_a302987.S :=
  membership 120 1084292228487290335469049292826584231 prime_1084292228487290335469049292826584231 (by decide) (by decide)

theorem term_1982383802524246872917802446073744391 : 1982383802524246872917802446073744391 ∈ OMA.S_oeis_a302987.S :=
  membership 121 1982383802524246872917802446073744391 prime_1982383802524246872917802446073744391 (by decide) (by decide)

theorem term_12508670483900032237335978016653981271 : 12508670483900032237335978016653981271 ∈ OMA.S_oeis_a302987.S :=
  membership 124 12508670483900032237335978016653981271 prime_12508670483900032237335978016653981271 (by decide) (by decide)

theorem term_30050978780313775579696948050063462631 : 30050978780313775579696948050063462631 ∈ OMA.S_oeis_a302987.S :=
  membership 125 30050978780313775579696948050063462631 prime_30050978780313775579696948050063462631 (by decide) (by decide)

theorem term_37338383184296177332610663622611333671 : 37338383184296177332610663622611333671 ∈ OMA.S_oeis_a302987.S :=
  membership 125 37338383184296177332610663622611333671 prime_37338383184296177332610663622611333671 (by decide) (by decide)

theorem term_328014913368004042403186143882733934631 : 328014913368004042403186143882733934631 ∈ OMA.S_oeis_a302987.S :=
  membership 128 328014913368004042403186143882733934631 prime_328014913368004042403186143882733934631 (by decide) (by decide)

theorem term_2026956600001341632630585259567339723271 : 2026956600001341632630585259567339723271 ∈ OMA.S_oeis_a302987.S :=
  membership 131 2026956600001341632630585259567339723271 prime_2026956600001341632630585259567339723271 (by decide) (by decide)

theorem term_38496076441999116869091919973365805963671 : 38496076441999116869091919973365805963671 ∈ OMA.S_oeis_a302987.S :=
  membership 135 38496076441999116869091919973365805963671 prime_38496076441999116869091919973365805963671 (by decide) (by decide)

theorem term_44989060867312937611134501651688672203991 : 44989060867312937611134501651688672203991 ∈ OMA.S_oeis_a302987.S :=
  membership 136 44989060867312937611134501651688672203991 prime_44989060867312937611134501651688672203991 (by decide) (by decide)

theorem term_76014942313447088432944298901411691404151 : 76014942313447088432944298901411691404151 ∈ OMA.S_oeis_a302987.S :=
  membership 136 76014942313447088432944298901411691404151 prime_76014942313447088432944298901411691404151 (by decide) (by decide)

theorem term_907289296042993504805800285151332101788791 : 907289296042993504805800285151332101788791 ∈ OMA.S_oeis_a302987.S :=
  membership 140 907289296042993504805800285151332101788791 prime_907289296042993504805800285151332101788791 (by decide) (by decide)

theorem term_919556558477933517469622919799336355616151 : 919556558477933517469622919799336355616151 ∈ OMA.S_oeis_a302987.S :=
  membership 140 919556558477933517469622919799336355616151 prime_919556558477933517469622919799336355616151 (by decide) (by decide)

theorem term_1166955268701326124989398937657910409712791 : 1166955268701326124989398937657910409712791 ∈ OMA.S_oeis_a302987.S :=
  membership 140 1166955268701326124989398937657910409712791 prime_1166955268701326124989398937657910409712791 (by decide) (by decide)

theorem term_1359387118476363134662130984928684280328071 : 1359387118476363134662130984928684280328071 ∈ OMA.S_oeis_a302987.S :=
  membership 140 1359387118476363134662130984928684280328071 prime_1359387118476363134662130984928684280328071 (by decide) (by decide)

theorem term_1703159832776550647417749568046763425183031 : 1703159832776550647417749568046763425183031 ∈ OMA.S_oeis_a302987.S :=
  membership 141 1703159832776550647417749568046763425183031 prime_1703159832776550647417749568046763425183031 (by decide) (by decide)

theorem term_4161618247709687995138311328962501527197591 : 4161618247709687995138311328962501527197591 ∈ OMA.S_oeis_a302987.S :=
  membership 142 4161618247709687995138311328962501527197591 prime_4161618247709687995138311328962501527197591 (by decide) (by decide)

theorem term_19288502240857235392261632542882843806240471 : 19288502240857235392261632542882843806240471 ∈ OMA.S_oeis_a302987.S :=
  membership 144 19288502240857235392261632542882843806240471 prime_19288502240857235392261632542882843806240471 (by decide) (by decide)

theorem term_22374588232893000485382238319643027885247831 : 22374588232893000485382238319643027885247831 ∈ OMA.S_oeis_a302987.S :=
  membership 145 22374588232893000485382238319643027885247831 prime_22374588232893000485382238319643027885247831 (by decide) (by decide)

theorem term_23933317443127689206568215888438298780588391 : 23933317443127689206568215888438298780588391 ∈ OMA.S_oeis_a302987.S :=
  membership 145 23933317443127689206568215888438298780588391 prime_23933317443127689206568215888438298780588391 (by decide) (by decide)

theorem term_37977566113756765112375756329437430553065111 : 37977566113756765112375756329437430553065111 ∈ OMA.S_oeis_a302987.S :=
  membership 145 37977566113756765112375756329437430553065111 prime_37977566113756765112375756329437430553065111 (by decide) (by decide)

theorem term_58767384250267396086792879275963791716064711 : 58767384250267396086792879275963791716064711 ∈ OMA.S_oeis_a302987.S :=
  membership 146 58767384250267396086792879275963791716064711 prime_58767384250267396086792879275963791716064711 (by decide) (by decide)

theorem term_59353099436873758889093775417852090960013111 : 59353099436873758889093775417852090960013111 ∈ OMA.S_oeis_a302987.S :=
  membership 146 59353099436873758889093775417852090960013111 prime_59353099436873758889093775417852090960013111 (by decide) (by decide)

theorem term_321755598094943236542218288089006749387104071 : 321755598094943236542218288089006749387104071 ∈ OMA.S_oeis_a302987.S :=
  membership 148 321755598094943236542218288089006749387104071 prime_321755598094943236542218288089006749387104071 (by decide) (by decide)

theorem term_422731265919225309181261739305059100517453671 : 422731265919225309181261739305059100517453671 ∈ OMA.S_oeis_a302987.S :=
  membership 149 422731265919225309181261739305059100517453671 prime_422731265919225309181261739305059100517453671 (by decide) (by decide)

theorem term_954829150251201866893871767376134363741739911 : 954829150251201866893871767376134363741739911 ∈ OMA.S_oeis_a302987.S :=
  membership 150 954829150251201866893871767376134363741739911 prime_954829150251201866893871767376134363741739911 (by decide) (by decide)

theorem term_1262475198301727302292532814327822171438210951 : 1262475198301727302292532814327822171438210951 ∈ OMA.S_oeis_a302987.S :=
  membership 150 1262475198301727302292532814327822171438210951 prime_1262475198301727302292532814327822171438210951 (by decide) (by decide)

theorem term_2022940021738163234196878450090337554763376951 : 2022940021738163234196878450090337554763376951 ∈ OMA.S_oeis_a302987.S :=
  membership 151 2022940021738163234196878450090337554763376951 prime_2022940021738163234196878450090337554763376951 (by decide) (by decide)

theorem term_2204251486478429578770429090292570562588036311 : 2204251486478429578770429090292570562588036311 ∈ OMA.S_oeis_a302987.S :=
  membership 151 2204251486478429578770429090292570562588036311 prime_2204251486478429578770429090292570562588036311 (by decide) (by decide)

theorem term_2416225048359540781552604014024901329225747831 : 2416225048359540781552604014024901329225747831 ∈ OMA.S_oeis_a302987.S :=
  membership 151 2416225048359540781552604014024901329225747831 prime_2416225048359540781552604014024901329225747831 (by decide) (by decide)

theorem term_2982118537692130354826128041879311073917294071 : 2982118537692130354826128041879311073917294071 ∈ OMA.S_oeis_a302987.S :=
  membership 152 2982118537692130354826128041879311073917294071 prime_2982118537692130354826128041879311073917294071 (by decide) (by decide)

theorem term_15199021364016732441790175996893283993827422151 : 15199021364016732441790175996893283993827422151 ∈ OMA.S_oeis_a302987.S :=
  membership 154 15199021364016732441790175996893283993827422151 prime_15199021364016732441790175996893283993827422151 (by decide) (by decide)

theorem term_25578563961945352444713429577548085930943355031 : 25578563961945352444713429577548085930943355031 ∈ OMA.S_oeis_a302987.S :=
  membership 155 25578563961945352444713429577548085930943355031 prime_25578563961945352444713429577548085930943355031 (by decide) (by decide)

theorem term_34450647843450264103732058896658151445870159351 : 34450647843450264103732058896658151445870159351 ∈ OMA.S_oeis_a302987.S :=
  membership 155 34450647843450264103732058896658151445870159351 prime_34450647843450264103732058896658151445870159351 (by decide) (by decide)

theorem term_46992401596985499248807031331275803766454460551 : 46992401596985499248807031331275803766454460551 ∈ OMA.S_oeis_a302987.S :=
  membership 156 46992401596985499248807031331275803766454460551 prime_46992401596985499248807031331275803766454460551 (by decide) (by decide)

theorem term_117096954709374078145573071275340177137377795831 : 117096954709374078145573071275340177137377795831 ∈ OMA.S_oeis_a302987.S :=
  membership 157 117096954709374078145573071275340177137377795831 prime_117096954709374078145573071275340177137377795831 (by decide) (by decide)

theorem term_118495838895061459719611173829425281600148315351 : 118495838895061459719611173829425281600148315351 ∈ OMA.S_oeis_a302987.S :=
  membership 157 118495838895061459719611173829425281600148315351 prime_118495838895061459719611173829425281600148315351 (by decide) (by decide)

theorem term_131837041667322887995653731874134633346021405991 : 131837041667322887995653731874134633346021405991 ∈ OMA.S_oeis_a302987.S :=
  membership 157 131837041667322887995653731874134633346021405991 prime_131837041667322887995653731874134633346021405991 (by decide) (by decide)

theorem term_171187188408769383534388937742323772099744043351 : 171187188408769383534388937742323772099744043351 ∈ OMA.S_oeis_a302987.S :=
  membership 157 171187188408769383534388937742323772099744043351 prime_171187188408769383534388937742323772099744043351 (by decide) (by decide)

theorem term_190919815977742345342029683227885765351755716071 : 190919815977742345342029683227885765351755716071 ∈ OMA.S_oeis_a302987.S :=
  membership 158 190919815977742345342029683227885765351755716071 prime_190919815977742345342029683227885765351755716071 (by decide) (by decide)

theorem term_204491554778976718207833152702004847832267615911 : 204491554778976718207833152702004847832267615911 ∈ OMA.S_oeis_a302987.S :=
  membership 158 204491554778976718207833152702004847832267615911 prime_204491554778976718207833152702004847832267615911 (by decide) (by decide)

theorem term_341677947196156472121846810964533555086571203191 : 341677947196156472121846810964533555086571203191 ∈ OMA.S_oeis_a302987.S :=
  membership 158 341677947196156472121846810964533555086571203191 prime_341677947196156472121846810964533555086571203191 (by decide) (by decide)

theorem term_350091187824879784541496403508541604008014780551 : 350091187824879784541496403508541604008014780551 ∈ OMA.S_oeis_a302987.S :=
  membership 158 350091187824879784541496403508541604008014780551 prime_350091187824879784541496403508541604008014780551 (by decide) (by decide)

theorem term_516697212439117848884498643693974195601317720071 : 516697212439117848884498643693974195601317720071 ∈ OMA.S_oeis_a302987.S :=
  membership 159 516697212439117848884498643693974195601317720071 prime_516697212439117848884498643693974195601317720071 (by decide) (by decide)

theorem term_866406845776204864212128339229948783415014827911 : 866406845776204864212128339229948783415014827911 ∈ OMA.S_oeis_a302987.S :=
  membership 160 866406845776204864212128339229948783415014827911 prime_866406845776204864212128339229948783415014827911 (by decide) (by decide)

theorem term_1720300197904870215741524604914957871400163190151 : 1720300197904870215741524604914957871400163190151 ∈ OMA.S_oeis_a302987.S :=
  membership 161 1720300197904870215741524604914957871400163190151 prime_1720300197904870215741524604914957871400163190151 (by decide) (by decide)

theorem term_1979739849527181992913627233058728632265152501831 : 1979739849527181992913627233058728632265152501831 ∈ OMA.S_oeis_a302987.S :=
  membership 161 1979739849527181992913627233058728632265152501831 prime_1979739849527181992913627233058728632265152501831 (by decide) (by decide)

theorem term_2660980251964222290553192926040273157960531258311 : 2660980251964222290553192926040273157960531258311 ∈ OMA.S_oeis_a302987.S :=
  membership 161 2660980251964222290553192926040273157960531258311 prime_2660980251964222290553192926040273157960531258311 (by decide) (by decide)

theorem term_2926474418431088192761313521601017751516749481671 : 2926474418431088192761313521601017751516749481671 ∈ OMA.S_oeis_a302987.S :=
  membership 162 2926474418431088192761313521601017751516749481671 prime_2926474418431088192761313521601017751516749481671 (by decide) (by decide)

theorem term_5456500181804238008580501616719800664585448914631 : 5456500181804238008580501616719800664585448914631 ∈ OMA.S_oeis_a302987.S :=
  membership 162 5456500181804238008580501616719800664585448914631 prime_5456500181804238008580501616719800664585448914631 (by decide) (by decide)

theorem term_14352782451665676893768381122291666342697801867431 : 14352782451665676893768381122291666342697801867431 ∈ OMA.S_oeis_a302987.S :=
  membership 164 14352782451665676893768381122291666342697801867431 prime_14352782451665676893768381122291666342697801867431 (by decide) (by decide)

theorem term_15057950326820252291655059149260452313173440440631 : 15057950326820252291655059149260452313173440440631 ∈ OMA.S_oeis_a302987.S :=
  membership 164 15057950326820252291655059149260452313173440440631 prime_15057950326820252291655059149260452313173440440631 (by decide) (by decide)

theorem term_15771902409934021724378660793311941231735327883191 : 15771902409934021724378660793311941231735327883191 ∈ OMA.S_oeis_a302987.S :=
  membership 164 15771902409934021724378660793311941231735327883191 prime_15771902409934021724378660793311941231735327883191 (by decide) (by decide)

theorem term_16045635659413298712784264029557858099196848523031 : 16045635659413298712784264029557858099196848523031 ∈ OMA.S_oeis_a302987.S :=
  membership 164 16045635659413298712784264029557858099196848523031 prime_16045635659413298712784264029557858099196848523031 (by decide) (by decide)

theorem term_115507119304604116676497342435938593171198837792551 : 115507119304604116676497342435938593171198837792551 ∈ OMA.S_oeis_a302987.S :=
  membership 167 115507119304604116676497342435938593171198837792551 prime_115507119304604116676497342435938593171198837792551 (by decide) (by decide)

theorem term_223921513174750154510607872042331790382284615769911 : 223921513174750154510607872042331790382284615769911 ∈ OMA.S_oeis_a302987.S :=
  membership 168 223921513174750154510607872042331790382284615769911 prime_223921513174750154510607872042331790382284615769911 (by decide) (by decide)

theorem term_257476713059231031199506917252768430019621802752951 : 257476713059231031199506917252768430019621802752951 ∈ OMA.S_oeis_a302987.S :=
  membership 168 257476713059231031199506917252768430019621802752951 prime_257476713059231031199506917252768430019621802752951 (by decide) (by decide)

theorem term_684978022306429828147195850494772335186408241464951 : 684978022306429828147195850494772335186408241464951 ∈ OMA.S_oeis_a302987.S :=
  membership 169 684978022306429828147195850494772335186408241464951 prime_684978022306429828147195850494772335186408241464951 (by decide) (by decide)

theorem term_882895238708560293165025319629289404386495751593271 : 882895238708560293165025319629289404386495751593271 ∈ OMA.S_oeis_a302987.S :=
  membership 170 882895238708560293165025319629289404386495751593271 prime_882895238708560293165025319629289404386495751593271 (by decide) (by decide)

theorem term_959041896389889729421867922071471357965179686785031 : 959041896389889729421867922071471357965179686785031 ∈ OMA.S_oeis_a302987.S :=
  membership 170 959041896389889729421867922071471357965179686785031 prime_959041896389889729421867922071471357965179686785031 (by decide) (by decide)

theorem term_1202940412315598880479753165788910384135024499735511 : 1202940412315598880479753165788910384135024499735511 ∈ OMA.S_oeis_a302987.S :=
  membership 170 1202940412315598880479753165788910384135024499735511 prime_1202940412315598880479753165788910384135024499735511 (by decide) (by decide)

theorem term_1266593858049526197947894580443543004962529911721751 : 1266593858049526197947894580443543004962529911721751 ∈ OMA.S_oeis_a302987.S :=
  membership 170 1266593858049526197947894580443543004962529911721751 prime_1266593858049526197947894580443543004962529911721751 (by decide) (by decide)

theorem term_3267955319441800080282035202353177698559024553545431 : 3267955319441800080282035202353177698559024553545431 ∈ OMA.S_oeis_a302987.S :=
  membership 172 3267955319441800080282035202353177698559024553545431 prime_3267955319441800080282035202353177698559024553545431 (by decide) (by decide)

theorem term_4830661204531429020254339438493956393180936980090471 : 4830661204531429020254339438493956393180936980090471 ∈ OMA.S_oeis_a302987.S :=
  membership 172 4830661204531429020254339438493956393180936980090471 prime_4830661204531429020254339438493956393180936980090471 (by decide) (by decide)

theorem term_10860356353649303477536505443201424271059970774044551 : 10860356353649303477536505443201424271059970774044551 ∈ OMA.S_oeis_a302987.S :=
  membership 173 10860356353649303477536505443201424271059970774044551 prime_10860356353649303477536505443201424271059970774044551 (by decide) (by decide)

theorem term_15351454932095284155709853666473575229727626144684471 : 15351454932095284155709853666473575229727626144684471 ∈ OMA.S_oeis_a302987.S :=
  membership 174 15351454932095284155709853666473575229727626144684471 prime_15351454932095284155709853666473575229727626144684471 (by decide) (by decide)

theorem term_34540889909216641101438546561516092738663162503432471 : 34540889909216641101438546561516092738663162503432471 ∈ OMA.S_oeis_a302987.S :=
  membership 175 34540889909216641101438546561516092738663162503432471 prime_34540889909216641101438546561516092738663162503432471 (by decide) (by decide)

theorem term_38498781288864827590935504360568019182736089631864551 : 38498781288864827590935504360568019182736089631864551 ∈ OMA.S_oeis_a302987.S :=
  membership 175 38498781288864827590935504360568019182736089631864551 prime_38498781288864827590935504360568019182736089631864551 (by decide) (by decide)

theorem term_39954731395293193396234797067719388080022498756326871 : 39954731395293193396234797067719388080022498756326871 ∈ OMA.S_oeis_a302987.S :=
  membership 175 39954731395293193396234797067719388080022498756326871 prime_39954731395293193396234797067719388080022498756326871 (by decide) (by decide)

theorem term_66387736625084428367239370513639817983139750070221271 : 66387736625084428367239370513639817983139750070221271 ∈ OMA.S_oeis_a302987.S :=
  membership 176 66387736625084428367239370513639817983139750070221271 prime_66387736625084428367239370513639817983139750070221271 (by decide) (by decide)

theorem term_350887643012268135207207970852559974733389613687277751 : 350887643012268135207207970852559974733389613687277751 ∈ OMA.S_oeis_a302987.S :=
  membership 178 350887643012268135207207970852559974733389613687277751 prime_350887643012268135207207970852559974733389613687277751 (by decide) (by decide)

theorem term_469092879531411456114209756426203412136048449929484071 : 469092879531411456114209756426203412136048449929484071 ∈ OMA.S_oeis_a302987.S :=
  membership 179 469092879531411456114209756426203412136048449929484071 prime_469092879531411456114209756426203412136048449929484071 (by decide) (by decide)

theorem term_495123177617406192337900438089258752510170471725378631 : 495123177617406192337900438089258752510170471725378631 ∈ OMA.S_oeis_a302987.S :=
  membership 179 495123177617406192337900438089258752510170471725378631 prime_495123177617406192337900438089258752510170471725378631 (by decide) (by decide)

theorem term_833214867198453285686225322310093791990501286156323991 : 833214867198453285686225322310093791990501286156323991 ∈ OMA.S_oeis_a302987.S :=
  membership 180 833214867198453285686225322310093791990501286156323991 prime_833214867198453285686225322310093791990501286156323991 (by decide) (by decide)

theorem term_988166283192912310747962731553496663344243466732736791 : 988166283192912310747962731553496663344243466732736791 ∈ OMA.S_oeis_a302987.S :=
  membership 180 988166283192912310747962731553496663344243466732736791 prime_988166283192912310747962731553496663344243466732736791 (by decide) (by decide)

theorem term_1579799468299647484391464415267104564082277444514700071 : 1579799468299647484391464415267104564082277444514700071 ∈ OMA.S_oeis_a302987.S :=
  membership 181 1579799468299647484391464415267104564082277444514700071 prime_1579799468299647484391464415267104564082277444514700071 (by decide) (by decide)

theorem term_1739538164208129727967496741910062474109957253635126711 : 1739538164208129727967496741910062474109957253635126711 ∈ OMA.S_oeis_a302987.S :=
  membership 181 1739538164208129727967496741910062474109957253635126711 prime_1739538164208129727967496741910062474109957253635126711 (by decide) (by decide)

theorem term_1874407859011912334389547553156111975255300506391556711 : 1874407859011912334389547553156111975255300506391556711 ∈ OMA.S_oeis_a302987.S :=
  membership 181 1874407859011912334389547553156111975255300506391556711 prime_1874407859011912334389547553156111975255300506391556711 (by decide) (by decide)

theorem term_3195853844953592499384180270361349325698588661648425191 : 3195853844953592499384180270361349325698588661648425191 ∈ OMA.S_oeis_a302987.S :=
  membership 182 3195853844953592499384180270361349325698588661648425191 prime_3195853844953592499384180270361349325698588661648425191 (by decide) (by decide)

theorem term_7916499414830399975497029366952659509796475553960058151 : 7916499414830399975497029366952659509796475553960058151 ∈ OMA.S_oeis_a302987.S :=
  membership 183 7916499414830399975497029366952659509796475553960058151 prime_7916499414830399975497029366952659509796475553960058151 (by decide) (by decide)

theorem term_8814519876527834202334578060095412467800513597235041351 : 8814519876527834202334578060095412467800513597235041351 ∈ OMA.S_oeis_a302987.S :=
  membership 183 8814519876527834202334578060095412467800513597235041351 prime_8814519876527834202334578060095412467800513597235041351 (by decide) (by decide)

theorem term_10497540068691625001476025919485479769361040349621176951 : 10497540068691625001476025919485479769361040349621176951 ∈ OMA.S_oeis_a302987.S :=
  membership 183 10497540068691625001476025919485479769361040349621176951 prime_10497540068691625001476025919485479769361040349621176951 (by decide) (by decide)

theorem term_27387933697924955091549704651888733113008203849070963111 : 27387933697924955091549704651888733113008203849070963111 ∈ OMA.S_oeis_a302987.S :=
  membership 185 27387933697924955091549704651888733113008203849070963111 prime_27387933697924955091549704651888733113008203849070963111 (by decide) (by decide)

theorem term_30648623264297773173665270776851077993157535669155113671 : 30648623264297773173665270776851077993157535669155113671 ∈ OMA.S_oeis_a302987.S :=
  membership 185 30648623264297773173665270776851077993157535669155113671 prime_30648623264297773173665270776851077993157535669155113671 (by decide) (by decide)

theorem term_33117157159350235851351095462093137867952889701182251031 : 33117157159350235851351095462093137867952889701182251031 ∈ OMA.S_oeis_a302987.S :=
  membership 185 33117157159350235851351095462093137867952889701182251031 prime_33117157159350235851351095462093137867952889701182251031 (by decide) (by decide)

theorem term_33602204665103412513555675447831305003994736731265876951 : 33602204665103412513555675447831305003994736731265876951 ∈ OMA.S_oeis_a302987.S :=
  membership 185 33602204665103412513555675447831305003994736731265876951 prime_33602204665103412513555675447831305003994736731265876951 (by decide) (by decide)

theorem term_36919127643157223537290286393475088344793713842160781591 : 36919127643157223537290286393475088344793713842160781591 ∈ OMA.S_oeis_a302987.S :=
  membership 185 36919127643157223537290286393475088344793713842160781591 prime_36919127643157223537290286393475088344793713842160781591 (by decide) (by decide)

theorem term_49540277382967811814982994655795452110530135905167522471 : 49540277382967811814982994655795452110530135905167522471 ∈ OMA.S_oeis_a302987.S :=
  membership 186 49540277382967811814982994655795452110530135905167522471 prime_49540277382967811814982994655795452110530135905167522471 (by decide) (by decide)

end OrdowskiPrimes.Verified
#print axioms OrdowskiPrimes.Verified.term_49540277382967811814982994655795452110530135905167522471
