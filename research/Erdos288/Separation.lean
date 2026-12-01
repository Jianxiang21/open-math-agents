import BoundsCertified
import SmoothWitness
import Length8
import Dyadic

namespace HarmonicIntervals
open Finset Erdos288.NL5

theorem upper_prime_bound {a b c d n q y : ℕ} (sol : separated a b c d n)
    (hb : b ≤ 3*(d-c+1)) (hy : y∈Icc c d) (pr : q.Prime) (div : q ∣ y) :
    q ≤ 3*(d-c+1) := by
  by_contra! large
  have ha := sol.1
  have ab := sol.2.1
  have cd := sol.2.2.2.1
  have no (x : ℕ) (hx : x∈Icc a b) (qd : q∣x) : False := by
    have h := mem_Icc.mp hx
    have := Nat.le_of_dvd (by omega : 0<x) qd
    omega
  obtain ⟨x,hx,qd,_⟩ := matching sol pr hy div
    (fun z hz qz => uniq_of_short hz hy (by omega) qz div)
    (fun x hx _ _ qd _ => (no x hx qd).elim)
  exact no x hx qd

private theorem no_known_separated_short {a u c v : ℕ} (sep : a+u≤c) (short : u≤v)
    (listed : known a u c v) : False := by
  simp [known] at listed
  rcases listed with h | h | h | h | h | h | h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;> omega

/-- In every solution with two disjoint, increasing positive intervals,
the earlier interval is strictly longer than the later interval. -/
theorem earlier_strictly_longer {a b c d n : ℕ} (sol : separated a b c d n) : d-c < b-a := by
  by_contra! short
  have lo := sol.1
  have ab := sol.2.1
  have bc := sol.2.2.1
  have cd := sol.2.2.2.1
  have hit := sol.2.2.2.2
  let L := d-c+1
  have L31 : L≤31 := short_length_31 sol short
  have sq : (L-1)^2 ≤ c := (short_structure sol short).2.1
  by_cases long : 9≤L
  · have small := short_start_1550 sol short long
    obtain ⟨y,q,hlo,hhi,gt,qp,div⟩ := rough_witness long L31 sq small
    have hmem : y∈Icc c d := mem_Icc.mpr ⟨hlo,by dsimp [L] at hhi; omega⟩
    exact (not_lt_of_ge (upper_prime_bound sol (Erdos288.short_lower_len_third _ _ _ _ _ sol short)
      hmem qp div)) gt
  · let u := b-a+1
    have u1 : 0<u := by dsimp [u]; omega
    have v1 : 0<L := by dsimp [L]; omega
    have earlier : a+u-1=b := by dsimp [u]; omega
    have later : c+L-1=d := by dsimp [L]; omega
    have eq : window a u + window c L = n := by rw [window_Icc u1,window_Icc v1,earlier,later]; exact hit
    have np : 0<n := by
      have vpos := window_pos (by omega : 0<c) v1
      have upos := window_pos lo u1
      have : (0:ℚ)<n := eq ▸ add_pos upos vpos
      exact_mod_cast this
    have uv : u≤L := by dsimp [u,L]; omega
    have known := classify_length_8 lo (by omega) u1 v1 np (by omega) (by omega) eq
    exact no_known_separated_short (by omega) uv known

end HarmonicIntervals
#print axioms HarmonicIntervals.earlier_strictly_longer
