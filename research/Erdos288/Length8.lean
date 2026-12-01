import LengthSearch

namespace HarmonicIntervals

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_1 : checkStart 8 1 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_2 : checkStart 8 2 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_3 : checkStart 8 3 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_4 : checkStart 8 4 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_5 : checkStart 8 5 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_6 : checkStart 8 6 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_7 : checkStart 8 7 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_8 : checkStart 8 8 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_9 : checkStart 8 9 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_10 : checkStart 8 10 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_11 : checkStart 8 11 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_12 : checkStart 8 12 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_13 : checkStart 8 13 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_14 : checkStart 8 14 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_15 : checkStart 8 15 = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem start_16 : checkStart 8 16 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem classify_length_8 {a u c v n : ℕ} (ha : 0<a) (ac : a≤c)
    (hu : 0<u) (hv : 0<v) (hn : 0<n) (uL : u≤8) (vL : v≤8)
    (hit : window a u + window c v = n) : known a u c v := by
  have ⟨bound,_⟩ := bounded_start_total ha ac hu hv hn uL vL hit
  apply checkStart_sound ha ac hu hv hn uL vL hit
  interval_cases a <;> first
    | exact start_1
    | exact start_2
    | exact start_3
    | exact start_4
    | exact start_5
    | exact start_6
    | exact start_7
    | exact start_8
    | exact start_9
    | exact start_10
    | exact start_11
    | exact start_12
    | exact start_13
    | exact start_14
    | exact start_15
    | exact start_16

end HarmonicIntervals
#print axioms HarmonicIntervals.classify_length_8
