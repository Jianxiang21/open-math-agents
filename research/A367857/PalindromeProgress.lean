import OMAReductions.R_oeis_a367857_R1
import Mathlib

/-! Consecutive palindromic powers of b+1 in base b.
The symmetric-digit uniqueness lemma is due to @Ltislander (reduction R1).
The observations at the two ends of the binomial row in desk note #645557
also motivate using the same argument on arbitrary palindromic digits. -/
namespace PalindromicPowers
open OMA.R_oeis_a367857_R1

def digits (b n : ℕ) := Nat.digits b ((b+1)^n)
def step (L : List ℕ) := (L++[0]).zipWith (·+·) (0::L)

private lemma step_length (L : List ℕ) : (step L).length = L.length+1 := by
  simp [step]

private lemma step_pal {L : List ℕ} (pal : L.Palindrome) : (step L).Palindrome := by
  apply List.Palindrome.of_reverse_eq
  unfold step
  rw [List.reverse_zipWith (by simp)]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    pal.reverse_eq,List.singleton_append]
  exact List.zipWith_comm_of_comm Nat.add_comm

private lemma step_value (L : List ℕ) (b : ℕ) : Nat.ofDigits b (step L) = Nat.ofDigits b L*(b+1) := by
  unfold step
  rw [← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simp),
    Nat.ofDigits_append_zero,Nat.ofDigits_cons]
  ring

private lemma begins {b : ℕ} (hb : 1 < b) (n : ℕ) :
    ∃ S : List ℕ, digits b n = 1::S := by
  have res : (b+1)^n ≡ 1 [MOD b] := by
    have h : b+1 ≡ 1 [MOD b] := by simp [Nat.ModEq]
    simpa using h.pow n
  have rem : (b+1)^n % b=1 := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hb] using res
  exact ⟨_,(Nat.digits_eq_cons_digits_div hb (by positivity : (b+1)^n≠0)).trans (by rw [rem])⟩

/-- A palindromic input in a base ≥3 gains precisely one digit when multiplied
by b+1. The low digit 1 is also the leading digit. -/
theorem next_length {b n : ℕ} (hb : 3 ≤ b) (pal : (digits b n).Palindrome) :
    (digits b (n+1)).length=(digits b n).length+1 := by
  obtain ⟨S,head⟩ := begins (by omega : 1 < b) n
  have last : digits b n = S.reverse++[1] := by
    calc
      _ = (digits b n).reverse := pal.reverse_eq.symm
      _ = _ := by rw [head]; simp
  have small : ∀ t ∈ S.reverse, t < b := by
    intro t ht
    apply Nat.digits_lt_base (by omega : 1 < b) (m := (b+1)^n)
    change t ∈ digits b n
    rw [last]
    exact List.mem_append_left _ ht
  have v : (b+1)^n = Nat.ofDigits b S.reverse + b^S.length := by
    calc
      _ = Nat.ofDigits b (digits b n) := (Nat.ofDigits_digits ..).symm
      _ = _ := by rw [last,Nat.ofDigits_append,Nat.ofDigits_singleton]; simp
  have smallv := Nat.ofDigits_lt_base_pow_length (by omega : 1 < b) small
  rw [List.length_reverse] at smallv
  have lower : b^(S.length+1) ≤ (b+1)^(n+1) := by
    rw [pow_succ,pow_succ,v]
    nlinarith only [Nat.zero_le (Nat.ofDigits b S.reverse),Nat.zero_le (Nat.ofDigits b S.reverse*b),Nat.zero_le (b^S.length)]
  have upper : (b+1)^(n+1) < b^(S.length+2) := by
    have coef : 2*(b+1) ≤ b*b := (show 2*(b+1) ≤ 3*b by omega).trans (Nat.mul_le_mul_right b hb)
    have a := Nat.mul_lt_mul_of_pos_right (show Nat.ofDigits b S.reverse+b^S.length < 2*b^S.length by omega) (show 0<b+1 by omega)
    have c := Nat.mul_le_mul_left (b^S.length) coef
    rw [pow_succ,v]
    calc
      _ < _ := a
      _ ≤ b^(S.length+2) := by rw [pow_add,pow_two]; nlinarith only [c]
  have lo := (Nat.lt_digits_length_iff (by omega : 1 < b) _).2 lower
  have hi := (Nat.digits_length_le_iff (by omega : 1 < b) _).2 upper
  change _ < (digits b (n+1)).length at lo
  change (digits b (n+1)).length ≤ _ at hi
  rw [head,List.length_cons]
  omega

/-- A transition between two consecutive palindromic powers is carry-free. -/
theorem transition {b n : ℕ} (hb : 3 ≤ b) (p : (digits b n).Palindrome)
    (q : (digits b (n+1)).Palindrome) : step (digits b n)=digits b (n+1) :=
  palindrome_unique (by omega : 1 < b) (step_pal p) q
    ((step_length _).trans (next_length hb p).symm) (fun _ hx => Nat.digits_lt_base (by omega) hx)
    (by rw [step_value]; simp [digits,Nat.ofDigits_digits,pow_succ])

private lemma zip_coeff (U V : List ℕ) (same : U.length=V.length) (i : ℕ) :
    (U.zipWith (·+·) V).getD i 0=U.getD i 0+V.getD i 0 := by
  by_cases h : i<U.length
  · have hv : i<V.length := same ▸ h
    have hz : i<(U.zipWith (·+·) V).length := by simp [same,hv]
    rw [List.getD_eq_getElem _ _ hz,List.getD_eq_getElem _ _ h,List.getD_eq_getElem _ _ hv,List.getElem_zipWith]
  · have hu : U.length ≤ i := by omega
    have hv : V.length ≤ i := same ▸ hu
    have hz : (U.zipWith (·+·) V).length ≤ i := by simp [same,hv]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none hu,List.getElem?_eq_none hv,
      List.getElem?_eq_none hz,Option.getD_none,Nat.zero_add]

private lemma pad_coeff (U : List ℕ) (i : ℕ) : (U++[0]).getD i 0=U.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append]
  split_ifs with h
  · rfl
  · rw [List.getElem?_eq_none (by omega : U.length ≤ i)]
    cases i-U.length <;> simp

private lemma Pascal (U : List ℕ) (i : ℕ) :
    (step U).getD (i+1) 0 = U.getD (i+1) 0+U.getD i 0 := by
  rw [step,zip_coeff _ _ (by simp),pad_coeff,List.getD_cons_succ]

private lemma first (b n : ℕ) (hb : 3 ≤ b) : (digits b n).getD 0 0 = 1 := by
  obtain ⟨S,eq⟩ := begins (by omega : 1 < b) n
  simp [eq]

/-- After r consecutive carry-free steps, every binomial coefficient of row
r is bounded by the digit at the corresponding position. -/
theorem run_coefficients {b n r : ℕ} (hb : 3 ≤ b) (run : ∀ j ≤ r, (digits b (n+j)).Palindrome) :
    ∀ i : ℕ, r.choose i ≤ (digits b (n+r)).getD i 0 := by
  induction r with
  | zero =>
    intro i
    cases i with
    | zero => exact (first b n hb).ge
    | succ i => simp
  | succ r ih =>
    have prev := ih (fun j hj => run _ (by omega))
    have advance := transition (n := n+r) hb (run r (by omega)) (run (r+1) (by omega))
    intro i
    cases i with
    | zero => simpa only [Nat.choose_zero_right] using (first b (n+(r+1)) hb).ge
    | succ i =>
      change (r+1).choose (i+1) ≤ (digits b (n+r+1)).getD (i+1) 0
      rw [← advance,Pascal,Nat.choose_succ_succ]
      exact (Nat.add_le_add (prev i) (prev (i+1))).trans_eq (Nat.add_comm ..)

/-- A run of r+1 consecutive palindromes occurs in a fixed base b≥3 exactly
when the initial r+1 powers are all palindromes. The sharp threshold is
the middle entry of Pascal's r-th row. -/
theorem run_criterion (b r : ℕ) (hb : 3 ≤ b) :
    (∃ n : ℕ, ∀ j ≤ r, (digits b (n+j)).Palindrome) ↔ r.choose (r/2)<b := by
  constructor
  · rintro ⟨n,run⟩
    have bound := run_coefficients hb run (r/2)
    let A := digits b (n+r)
    have little : A.getD (r/2) 0 < b := by
      by_cases h : r/2<A.length
      · rw [List.getD_eq_getElem _ _ h]
        exact Nat.digits_lt_base (by omega) (List.getElem_mem (l := A) _)
      · simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : A.length ≤ r/2),Option.getD_none]
        omega
    exact bound.trans_lt little
  · intro small
    refine ⟨0,?_⟩
    intro j hj
    have m := (Nat.choose_le_choose (j/2) hj).trans (Nat.choose_le_middle _ r)
    simpa only [Nat.zero_add,digits,row_repr j b (by omega) (m.trans_lt small)] using row_pal j

end PalindromicPowers

#print axioms PalindromicPowers.run_criterion

/-! Leading-digit intervals for a palindrome are determined by its trailing
digits. Equal trailing blocks force separated mantissas to be incompatible. -/
namespace PalindromicPowers
open Finset

theorem trailing_window {b x k : ℕ} (hb : 1 < b) (pal : (Nat.digits b x).Palindrome) :
    let L := Nat.digits b x
    let A := Nat.ofDigits b (L.take k).reverse
    let e := L.length-k
    A*b^e ≤ x ∧ x < (A+1)*b^e := by
  intro L A e
  let rest := (L.drop k).reverse
  have seq : L = rest ++ (L.take k).reverse := by
    have h := congrArg List.reverse (List.take_append_drop k L)
    change L = _
    have pr : L.reverse=L := pal.reverse_eq
    simpa only [pr,List.reverse_append,rest] using h.symm
  have sz : rest.length=e := by simp [rest,e]
  have v : x=Nat.ofDigits b rest+b^e*A := by
    calc
      _ = Nat.ofDigits b L := (Nat.ofDigits_digits ..).symm
      _ = _ := by conv_lhs => rw [seq,Nat.ofDigits_append,sz]
  have small : Nat.ofDigits b rest < b^e := by
    rw [← sz]
    apply Nat.ofDigits_lt_base_pow_length hb
    intro a ha
    exact Nat.digits_lt_base hb (List.mem_of_mem_drop (List.mem_reverse.mp ha))
  rw [v]
  constructor <;> nlinarith only [small,Nat.zero_le (Nat.ofDigits b rest)]

theorem common_window {b x y k : ℕ} (hb : 1 < b) (px : (Nat.digits b x).Palindrome)
    (py : (Nat.digits b y).Palindrome) (lx : k ≤ (Nat.digits b x).length)
    (ly : k ≤ (Nat.digits b y).length) (modEq : x ≡ y [MOD b^k]) :
    ∃ A e f : ℕ, A*b^e ≤ x ∧ x < (A+1)*b^e ∧
      A*b^f ≤ y ∧ y < (A+1)*b^f ∧ A=Nat.ofDigits b ((Nat.digits b x).take k).reverse := by
  have low : (Nat.digits b x).take k = (Nat.digits b y).take k := by
    apply Nat.ofDigits_inj_of_len_eq hb (by simp [List.length_take,min_eq_left lx,min_eq_left ly])
      (fun a ha => Nat.digits_lt_base hb (List.mem_of_mem_take ha))
      (fun a ha => Nat.digits_lt_base hb (List.mem_of_mem_take ha))
    rw [← Nat.self_mod_pow_eq_ofDigits_take _ _ hb,← Nat.self_mod_pow_eq_ofDigits_take _ _ hb]
    exact modEq
  obtain ⟨a,b'⟩ := trailing_window (k := k) hb px
  obtain ⟨c,d⟩ := trailing_window (k := k) hb py
  rw [← low] at c d
  exact ⟨_,_,_,a,b',c,d,rfl⟩

/-- Every k-digit leading block begins at or above b^(k-1). -/
theorem leading_block {b x k : ℕ} (hb : 1 < b) (hk : 0 < k) (p : (Nat.digits b x).Palindrome)
    (len : k ≤ (Nat.digits b x).length) : b^(k-1) ≤ Nat.ofDigits b ((Nat.digits b x).take k).reverse := by
  let L := (Nat.digits b x).length
  let A := Nat.ofDigits b ((Nat.digits b x).take k).reverse
  have lo : b^(L-1) ≤ x := (Nat.lt_digits_length_iff hb x).mp (by change L-1<L; change k≤L at len; omega)
  have hi := (trailing_window (k := k) hb p).2
  change x < (A+1)*b^(L-k) at hi
  change b^(k-1) ≤ A
  by_contra! low
  change k ≤ L at len
  have bound := Nat.mul_le_mul_right (b^(L-k)) (show A+1 ≤ b^(k-1) by omega)
  rw [← pow_add,show k-1+(L-k)=L-1 by omega] at bound
  omega

/-- A multiplier that fixes the low block while moving the leading block
entirely between two possible positions cannot take one palindrome to another. -/
theorem incompatible_multiplier {b x c k j : ℕ} (hb : 1 < b) (hk : 0 < k)
    (cx : c*x ≡ x [MOD b^k]) (lx : k ≤ (Nat.digits b x).length)
    (ly : k ≤ (Nat.digits b (c*x)).length) (mid : b^j ≤ c) (mid' : c ≤ b^(j+1))
    (left : (b^(k-1)+1)*b^j ≤ b^(k-1)*c)
    (right : (b^(k-1)+1)*c ≤ b^(k-1)*b^(j+1))
    (px : (Nat.digits b x).Palindrome) : ¬ (Nat.digits b (c*x)).Palindrome := by
  intro py
  obtain ⟨A,e,f,al,au,bl,bu,eq⟩ := common_window hb px py lx ly cx.symm
  have aa : b^(k-1) ≤ A := eq ▸ leading_block hb hk px lx
  obtain ⟨u,ua⟩ := Nat.exists_eq_add_of_le aa
  have ll : (A+1)*b^j ≤ A*c := by rw [ua]; nlinarith only [left,Nat.mul_le_mul_left u mid]
  have rr : (A+1)*c ≤ A*b^(j+1) := by rw [ua]; nlinarith only [right,Nat.mul_le_mul_left u mid']
  by_cases h : f ≤ e+j
  · have upper := Nat.mul_le_mul_left (A+1) (Nat.pow_le_pow_right (by omega : 0<b) h)
    rw [pow_add] at upper
    nlinarith only [upper,bu,Nat.mul_le_mul_right (b^e) ll,Nat.mul_le_mul_left c al]
  · have lower := Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by omega : 0<b) (by omega : e+(j+1)≤f))
    rw [pow_add] at lower
    have cp : 0<c := (pow_pos (by omega : 0<b) j).trans_le mid
    nlinarith only [lower,bl,Nat.mul_le_mul_right (b^e) rr,Nat.mul_lt_mul_of_pos_left au cp]

/-- Multiplication by 81 never preserves a positive binary palindrome. -/
theorem eighty_one (x : ℕ) (xp : 0<x) (px : (Nat.digits 2 x).Palindrome) :
    ¬ (Nat.digits 2 (81*x)).Palindrome := by
  by_cases h : 4 ≤ x
  · apply incompatible_multiplier (k := 3) (j := 6) (by decide) (by decide) _ _ _ (by decide) (by decide) (by decide) (by decide) px
    · simpa using (show 81 ≡ 1 [MOD 2^3] by decide).mul_right x
    · exact (Nat.lt_digits_length_iff (k := 2) (by decide) x).mpr h
    · exact (Nat.lt_digits_length_iff (k := 2) (by decide) (81*x)).mpr (by omega)
  · interval_cases x <;> decide +revert

theorem binary_gap_four (n : ℕ) (p : (Nat.digits 2 (3^n)).Palindrome) :
    ¬ (Nat.digits 2 (3^(n+4))).Palindrome := by
  have h := eighty_one (3^n) (by positivity) p
  simpa only [pow_add,show 3^4=81 by decide,Nat.mul_comm (3^n) 81] using h

end PalindromicPowers

#print axioms PalindromicPowers.binary_gap_four

/-! Irrational rotations supply a fixed arithmetic progression of pairwise
separated leading-digit intervals for arbitrarily many exponents. -/
namespace PalindromicPowers

private lemma irrational_logs {b : ℕ} (hb : 1 < b) :
    Irrational (Real.log ((b:ℝ)+1)/Real.log (b:ℝ)) := by
  have bp : 0 < Real.log (b:ℝ) := Real.log_pos (by exact_mod_cast hb)
  have ap : 0 < Real.log ((b:ℝ)+1) := Real.log_pos (by exact_mod_cast (show 1 < b+1 by omega))
  rintro ⟨r,eq⟩
  have rr : 0 < (r:ℝ) := eq ▸ div_pos ap bp
  have rn : 0 < r.num := Rat.num_pos.mpr (by exact_mod_cast rr)
  have rd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have castnum : (r.num.natAbs:ℝ)=(r.num:ℝ) := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg rn.le]
  rw [Rat.cast_def] at eq
  have mul := (div_eq_div_iff rd.ne' bp.ne').mp eq
  have logs : Real.log (((b:ℝ)+1)^r.den)=Real.log ((b:ℝ)^r.num.natAbs) := by
    rw [Real.log_pow,Real.log_pow,castnum]; linarith
  have poweq := Real.log_injOn_pos (show 0 < ((b:ℝ)+1)^r.den by positivity)
    (show 0 < (b:ℝ)^r.num.natAbs by positivity) logs
  have e : (b+1)^r.den=b^r.num.natAbs := by exact_mod_cast poweq
  have pos : 0 < r.num.natAbs := Int.natAbs_pos.mpr rn.ne'
  have dv : b ∣ (b+1)^r.den := e ▸ dvd_pow_self b pos.ne'
  have mod1 : b+1 ≡ 1 [MOD b] := by simp [Nat.ModEq]
  have mod2 : (b+1)^r.den ≡ 1 [MOD b] := by simpa using mod1.pow r.den
  have one := Nat.modEq_zero_iff_dvd.mp (mod2.symm.trans dv.modEq_zero_nat)
  exact hb.not_ge (Nat.le_of_dvd (by decide) one)

/-- For any period q of the low digits there is a positive multiple h of q
such that the first R nonzero multiples of h have log-mantissas separated
from every integer multiple of log b. -/
theorem separated_step {b q R : ℕ} (hb : 1 < b) (qp : 0 < q) (rp : 0 < R) :
    ∃ h : ℕ, 0<h ∧ q ∣ h ∧ ∀ j : ℕ, 0<j → j≤R → ∀ a : ℤ,
      Real.log (b:ℝ)/(4*R) ≤ |(j:ℝ)*h*Real.log ((b:ℝ)+1)-(a:ℝ)*Real.log (b:ℝ)| := by
  let B := Real.log (b:ℝ)
  let A := Real.log ((b:ℝ)+1)
  have bp : 0<B := Real.log_pos (by exact_mod_cast hb)
  have rr : 0 < (R:ℝ) := by exact_mod_cast rp
  have rone : 1 ≤ (R:ℝ) := by exact_mod_cast rp
  have ir : Irrational ((q:ℝ)*A/B) := by
    rw [mul_div_assoc]; exact (irrational_logs hb).natCast_mul qp.ne'
  let low := B/(4*R)
  let high := B/(2*R)
  have lp : 0 < low := by dsimp [low]; positivity
  have hi : low<high := by dsimp [low,high]; apply div_lt_div_of_pos_left bp <;> linarith
  obtain ⟨s,hs,slo,shi⟩ := (dense_addSubgroupClosure_pair_iff.mpr ir).exists_between hi
  obtain ⟨u,v,sum⟩ := AddSubgroup.mem_closure_pair.mp hs
  simp only [zsmul_eq_mul] at sum
  have hp : high*(R:ℝ)=B/2 := by dsimp [high]; field_simp
  have fac (j : ℕ) (jp : 0<j) (jr : j≤R) (a : ℤ) :
      low ≤ |(j:ℝ)*(u:ℝ)*((q:ℝ)*A)-(a:ℝ)*B| := by
    have j1 : 1≤(j:ℝ) := by exact_mod_cast jp
    have jR : (j:ℝ)≤R := by exact_mod_cast jr
    have sgood : low ≤ (j:ℝ)*s := by nlinarith only [slo,lp,mul_le_mul_of_nonneg_right j1 (lp.trans slo).le]
    have upper : (j:ℝ)*s ≤ B/2 := by
      calc
        _ ≤ (R:ℝ)*high := mul_le_mul jR shi.le (lp.trans slo).le rr.le
        _ = _ := by linarith only [hp]
    let t : ℤ := a+j*v
    have recov : (j:ℝ)*(u:ℝ)*((q:ℝ)*A)-(a:ℝ)*B=(j:ℝ)*s-(t:ℝ)*B := by
      dsimp [t]; push_cast; rw [← sum]; ring
    rw [recov]
    by_cases neg : t ≤ 0
    · have tB := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg : (t:ℝ)≤0) bp.le
      exact (by linarith : low ≤ (j:ℝ)*s-(t:ℝ)*B).trans (le_abs_self _)
    · have tB := mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1≤t by omega) : (1:ℝ)≤t) bp.le
      exact (by linarith : low ≤ -((j:ℝ)*s-(t:ℝ)*B)).trans (neg_le_abs _)
  have un : u ≠ 0 := by
    intro uz
    have h := fac 1 (by decide) rp 0
    simp [uz] at h
    linarith
  refine ⟨u.natAbs*q,Nat.mul_pos (Int.natAbs_pos.mpr un) qp,dvd_mul_left ..,?_⟩
  intro j jp jr a
  change low ≤ |(j:ℝ)*(u.natAbs*q:ℕ)*A-(a:ℝ)*B|
  push_cast
  by_cases zero : 0 ≤ u
  · have ce : (u.natAbs:ℝ)=(u:ℝ) := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg zero]
    rw [ce]
    convert fac j jp jr a using 2
    ring
  · have ce : (u.natAbs:ℝ)=-(u:ℝ) := by
      have ei : (u.natAbs:ℤ) = -u := by rw [Int.natCast_natAbs,abs_of_neg (by omega)]
      rw [← Int.cast_natCast,ei,Int.cast_neg]
    rw [ce]
    have h := fac j jp jr (-a)
    push_cast at h
    rw [← abs_neg]
    convert h using 2
    ring

end PalindromicPowers

#print axioms PalindromicPowers.separated_step

/-! Palindromic powers of b+1 have uniform density zero in each fixed
base. The elementary proof uses disjoint translates, driven by an
irrational rotation of the leading digits synchronized with the low digits. -/
namespace PalindromicPowers
open Finset

private lemma log_window_pair {b n g k : ℕ} (hb : 1 < b) (hk : 0 < k)
    (px : (digits b n).Palindrome) (py : (digits b (n+g)).Palindrome)
    (lx : k ≤ (digits b n).length) (ly : k ≤ (digits b (n+g)).length)
    (modEq : (b+1)^n ≡ (b+1)^(n+g) [MOD b^k]) :
    ∃ z : ℤ, |(g:ℝ)*Real.log ((b:ℝ)+1)-(z:ℝ)*Real.log (b:ℝ)| < 1/((b:ℝ)^(k-1)) := by
  obtain ⟨A,e,f,xl,xu,yl,yu,ea⟩ := common_window hb px py lx ly modEq
  have lower : b^(k-1) ≤ A := ea ▸ leading_block hb hk px lx
  have bn : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have ar : 0 < (A:ℝ) := by exact_mod_cast (pow_pos (by omega : 0<b) (k-1)).trans_le lower
  have endpoint (t u : ℕ) (lo : A*b^u ≤ (b+1)^t) (hi : (b+1)^t < (A+1)*b^u) :
      Real.log (A:ℝ)+(u:ℝ)*Real.log (b:ℝ) ≤ (t:ℝ)*Real.log ((b:ℝ)+1) ∧
      (t:ℝ)*Real.log ((b:ℝ)+1) < Real.log ((A:ℝ)+1)+(u:ℝ)*Real.log (b:ℝ) := by
    have l := Real.log_le_log (mul_pos ar (pow_pos bn u))
      (by exact_mod_cast lo : (A:ℝ)*(b:ℝ)^u ≤ ((b:ℝ)+1)^t)
    have h := Real.log_lt_log (by positivity : 0 < ((b:ℝ)+1)^t)
      (by exact_mod_cast hi : ((b:ℝ)+1)^t < ((A:ℝ)+1)*(b:ℝ)^u)
    simp only [Real.log_mul ar.ne' (pow_pos bn u).ne',Real.log_mul (by positivity : (A:ℝ)+1≠0) (pow_pos bn u).ne',
      Real.log_pow] at l h
    exact ⟨l,h⟩
  obtain ⟨l,h⟩ := endpoint n e xl xu
  obtain ⟨l',h'⟩ := endpoint (n+g) f yl yu
  push_cast at l' h'
  have logw := Real.log_le_sub_one_of_pos (by positivity : 0 < ((A:ℝ)+1)/A)
  rw [Real.log_div (by positivity) ar.ne',show ((A:ℝ)+1)/A-1=1/A by field_simp; ring] at logw
  have inv : 1/(A:ℝ) ≤ 1/(b:ℝ)^(k-1) :=
    one_div_le_one_div_of_le (pow_pos bn _) (by exact_mod_cast lower)
  refine ⟨(f:ℤ)-e,?_⟩
  push_cast
  rw [abs_lt]
  constructor <;> linarith

/-- Every base admits arbitrarily long strings of shifts such that at most
one shift can have a palindromic power, uniformly over all large starts. -/
theorem separated_progressions (b R : ℕ) (hb : 1 < b) (rp : 0 < R) :
    ∃ h K : ℕ, 0<h ∧ ∀ n ≥ K, ∀ j : ℕ, 0<j → j≤R →
      (digits b n).Palindrome → ¬ (digits b (n+j*h)).Palindrome := by
  have bp : 0 < Real.log (b:ℝ) := Real.log_pos (by exact_mod_cast hb)
  have rr : 0 < (R:ℝ) := by exact_mod_cast rp
  obtain ⟨s,hs⟩ := exists_nat_gt ((4*(R:ℝ))/Real.log (b:ℝ))
  let k := s+1
  let q := (b^k).totient
  have qp : 0<q := Nat.totient_pos.mpr (pow_pos (by omega : 0<b) k)
  obtain ⟨h,hp,hq,sep⟩ := separated_step hb qp rp
  refine ⟨h,k,hp,?_⟩
  intro n hn j jp jr px py
  have length (t : ℕ) (ht : k≤t) : k ≤ (digits b t).length := by
    have grow := (Nat.pow_le_pow_right (by omega : 0<b) ht).trans (Nat.pow_le_pow_left (by omega : b≤b+1) t)
    exact ((Nat.lt_digits_length_iff hb _).mpr grow).le
  have euler : (b+1)^q ≡ 1 [MOD b^k] := Nat.ModEq.pow_totient ((by simp : Nat.Coprime (b+1) b).pow_right k)
  obtain ⟨w,hw⟩ := hq
  have eq : (b+1)^(n+j*h) ≡ (b+1)^n [MOD b^k] := by
    rw [pow_add (b+1) n (j*h),show j*h=q*(j*w) by rw [hw]; ring,pow_mul (b+1) q (j*w)]
    simpa using (euler.pow (j*w)).mul_left ((b+1)^n)
  obtain ⟨z,close⟩ := log_window_pair hb (by dsimp [k]; omega) px py (length _ hn) (length _ (by omega)) eq.symm
  have far := sep j jp jr z
  push_cast at close
  have powlo : (s:ℝ) ≤ (b:ℝ)^s := by exact_mod_cast s.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb s)
  have bound := (div_lt_iff₀ bp).mp (hs.trans_le powlo)
  have width : 1/(b:ℝ)^s ≤ Real.log (b:ℝ)/(4*R) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  change _ < 1/(b:ℝ)^s at close
  exact (close.trans_le width).not_ge (by simpa [mul_assoc] using far)


/-- Uniform zero density. For every R the number of palindromic powers in
any interval of length L is at most (L+C)/R, with C independent of the
start and length of the interval. -/
theorem uniform_sparse (b R : ℕ) (hb : 1 < b) (rp : 0 < R) :
    ∃ C : ℕ, ∀ a L : ℕ, R*((Ico a (a+L)).filter (fun n => (digits b n).Palindrome)).card ≤ L+C := by
  obtain ⟨h,K,hp,sep⟩ := separated_progressions b R hb rp
  refine ⟨R*h+R*K,?_⟩
  intro a L
  let S := (Ico a (a+L)).filter (fun n => (digits b n).Palindrome)
  let T := S.filter (K ≤ ·)
  let J := T ×ˢ range R
  let f := fun v : ℕ × ℕ => v.1+v.2*h
  have info {n : ℕ} (hn : n ∈ T) : a≤n ∧ n<a+L ∧ K≤n ∧ (digits b n).Palindrome := by
    obtain ⟨ns,kn⟩ := mem_filter.mp hn
    obtain ⟨ii,pal⟩ := mem_filter.mp ns
    obtain ⟨l,u⟩ := mem_Ico.mp ii
    exact ⟨l,u,kn,pal⟩
  have maps : Set.MapsTo f (↑J : Set (ℕ × ℕ)) (↑(Ico a (a+L+R*h)) : Set ℕ) := by
    rintro ⟨n,i⟩ hv
    obtain ⟨nt,ir⟩ := mem_product.mp hv
    have ⟨lo,hi,_,_⟩ := info nt
    have ih := Nat.mul_le_mul_right h (mem_range.mp ir).le
    change i*h ≤ R*h at ih
    exact mem_Ico.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩
  have clashing {n m i j : ℕ} (nt : n ∈ T) (mt : m ∈ T) (ij : i<j)
      (jr : j<R) (eq : n+i*h=m+j*h) : False := by
    obtain ⟨t,hj⟩ := Nat.exists_eq_add_of_le ij.le
    have step : n=m+t*h := by rw [hj,Nat.add_mul] at eq; omega
    exact sep m (info mt).2.2.1 t (by omega) (by omega) (info mt).2.2.2 (step ▸ (info nt).2.2.2)
  have inj : Set.InjOn f (↑J : Set (ℕ × ℕ)) := by
    rintro ⟨n,i⟩ hn ⟨m,j⟩ hm eq
    obtain ⟨nt,ir⟩ := mem_product.mp hn
    obtain ⟨mt,jr⟩ := mem_product.mp hm
    change n+i*h=m+j*h at eq
    rcases lt_trichotomy i j with less | same | more
    · exact (clashing nt mt less (mem_range.mp jr) eq).elim
    · subst j; exact Prod.ext (by omega) rfl
    · exact (clashing mt nt more (mem_range.mp ir) eq.symm).elim
  have upper := card_le_card_of_injOn f maps inj
  change (T ×ˢ range R).card ≤ (Ico a (a+L+R*h)).card at upper
  rw [card_product,card_range,Nat.card_Ico] at upper
  have early : (S.filter (fun n => ¬ K ≤ n)).card ≤ K := by
    have sub : S.filter (fun n => ¬ K ≤ n) ⊆ range K :=
      fun _ hn => mem_range.mpr (by have := (mem_filter.mp hn).2; omega)
    simpa using card_le_card sub
  have parts := card_filter_add_card_filter_not (s := S) (fun n => K≤n)
  change T.card+_ = S.card at parts
  change R*S.card ≤ _
  nlinarith only [upper,show a+L+R*h-a=L+R*h by omega,Nat.mul_le_mul_left R early,
    congrArg (fun t => R*t) parts]

end PalindromicPowers

#print axioms PalindromicPowers.uniform_sparse

/-! Uniform zero density for bounded values of OEIS A367857. -/
namespace PalindromicPowers
open Finset OMA.R_oeis_a367857_R1
open OMA.S_oeis_a367857 (a)

theorem least_base_spec (n : ℕ) : 2 ≤ a n ∧ (digits (a n) n).Palindrome := by
  let S := {b : ℕ | 2 ≤ b ∧ (digits b n).reverse=digits b n}
  have ne : S.Nonempty := by
    refine ⟨n.choose (n/2)+2,by omega,?_⟩
    rw [digits,row_repr n _ (by omega) (by omega)]
    exact (row_pal n).reverse_eq
  have mem := Nat.sInf_mem ne
  exact ⟨mem.1,List.Palindrome.of_reverse_eq mem.2⟩

/-- For every fixed threshold B, the proportion of exponents with least
palindromic base at most B tends to zero uniformly over all intervals. -/
theorem min_base_uniform (B R : ℕ) (rp : 0<R) : ∃ C : ℕ, ∀ t L : ℕ,
    R*((Ico t (t+L)).filter (fun n => a n ≤ B)).card ≤ L+C := by
  classical
  induction B generalizing R with
  | zero =>
    refine ⟨0,fun t L => ?_⟩
    have e : (Ico t (t+L)).filter (fun n => a n ≤ 0) = ∅ := by
      apply filter_false_of_mem
      intro n _
      have := (least_base_spec n).1
      omega
    rw [e]
    simp
  | succ B ih =>
    by_cases hb : 1<B+1
    · obtain ⟨C,hC⟩ := ih (2*R) (by omega)
      obtain ⟨D,hD⟩ := uniform_sparse (B+1) (2*R) hb (by omega)
      refine ⟨C+D,?_⟩
      intro t L
      let I := Ico t (t+L)
      let S := I.filter (fun n => a n ≤ B+1)
      let U := I.filter (fun n => a n ≤ B)
      let V := I.filter (fun n => (digits (B+1) n).Palindrome)
      have sub : S ⊆ U ∪ V := by
        intro n hn
        obtain ⟨hi,small⟩ := mem_filter.mp hn
        by_cases h : a n ≤ B
        · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
        · have eq : a n = B+1 := by omega
          exact mem_union_right _ (mem_filter.mpr ⟨hi,eq ▸ (least_base_spec n).2⟩)
      have cnt := (card_le_card sub).trans (card_union_le _ _)
      have hU : 2*R*U.card ≤ L+C := hC t L
      have hV : 2*R*V.card ≤ L+D := hD t L
      change R*S.card ≤ L+(C+D)
      nlinarith only [hU,hV,Nat.mul_le_mul_left R cnt,Nat.zero_le C,Nat.zero_le D]
    · refine ⟨0,fun t L => ?_⟩
      have e : (Ico t (t+L)).filter (fun n => a n ≤ B+1) = ∅ := by
        apply filter_false_of_mem
        intro n _
        have := (least_base_spec n).1
        omega
      simp [e]

/-- The four initial binary palindromes attain the largest possible run. -/
theorem binary_run_criterion (r : ℕ) :
    (∃ n : ℕ, ∀ j ≤ r, (digits 2 (n+j)).Palindrome) ↔ r≤3 := by
  constructor
  · rintro ⟨n,h⟩
    by_contra! big
    exact binary_gap_four n (by simpa [digits] using h 0 (by omega))
      (by simpa [digits] using h 4 (by omega))
  · intro small
    refine ⟨0,?_⟩
    intro j hj
    have : j≤3 := hj.trans small
    interval_cases j <;> decide

end PalindromicPowers

#print axioms PalindromicPowers.min_base_uniform
#print axioms PalindromicPowers.binary_run_criterion
