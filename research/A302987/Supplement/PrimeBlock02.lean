import PrimeBlock01

namespace OrdowskiPrimes.Supplement
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_6271 : Nat.Prime 6271 := by
  apply certify 13 6271 11 [2, 3, 5, 11, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_19
  · decide

theorem prime_6287 : Nat.Prime 6287 := by
  apply certify 13 6287 7 [2, 7, 449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_449
  · decide

theorem prime_6299 : Nat.Prime 6299 := by
  apply certify 13 6299 2 [2, 47, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_67
  · decide

theorem prime_6301 : Nat.Prime 6301 := by
  apply certify 13 6301 10 [2, 2, 3, 3, 5, 5, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
  · decide

theorem prime_6323 : Nat.Prime 6323 := by
  apply certify 13 6323 2 [2, 29, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_109
  · decide

theorem prime_6329 : Nat.Prime 6329 := by
  apply certify 13 6329 3 [2, 2, 2, 7, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_113
  · decide

theorem prime_6337 : Nat.Prime 6337 := by
  apply certify 13 6337 10 [2, 2, 2, 2, 2, 2, 3, 3, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
  · decide

theorem prime_6343 : Nat.Prime 6343 := by
  apply certify 13 6343 3 [2, 3, 7, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_151
  · decide

theorem prime_6361 : Nat.Prime 6361 := by
  apply certify 13 6361 19 [2, 2, 2, 3, 5, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_53
  · decide

theorem prime_6367 : Nat.Prime 6367 := by
  apply certify 13 6367 3 [2, 3, 1061]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1061
  · decide

theorem prime_6373 : Nat.Prime 6373 := by
  apply certify 13 6373 2 [2, 2, 3, 3, 3, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_59
  · decide

theorem prime_6379 : Nat.Prime 6379 := by
  apply certify 13 6379 2 [2, 3, 1063]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1063
  · decide

theorem prime_6389 : Nat.Prime 6389 := by
  apply certify 13 6389 2 [2, 2, 1597]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1597
  · decide

theorem prime_6397 : Nat.Prime 6397 := by
  apply certify 13 6397 2 [2, 2, 3, 13, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_41
  · decide

theorem prime_6449 : Nat.Prime 6449 := by
  apply certify 13 6449 3 [2, 2, 2, 2, 13, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_31
  · decide

theorem prime_6481 : Nat.Prime 6481 := by
  apply certify 13 6481 7 [2, 2, 2, 2, 3, 3, 3, 3, 5]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
  · decide

theorem prime_6491 : Nat.Prime 6491 := by
  apply certify 13 6491 2 [2, 5, 11, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_59
  · decide

theorem prime_6521 : Nat.Prime 6521 := by
  apply certify 13 6521 6 [2, 2, 2, 5, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_163
  · decide

theorem prime_6529 : Nat.Prime 6529 := by
  apply certify 13 6529 7 [2, 2, 2, 2, 2, 2, 2, 3, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
  · decide

theorem prime_6551 : Nat.Prime 6551 := by
  apply certify 13 6551 17 [2, 5, 5, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_131
  · decide

theorem prime_6553 : Nat.Prime 6553 := by
  apply certify 13 6553 10 [2, 2, 2, 3, 3, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
  · decide

theorem prime_6563 : Nat.Prime 6563 := by
  apply certify 13 6563 5 [2, 17, 193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_193
  · decide

theorem prime_6569 : Nat.Prime 6569 := by
  apply certify 13 6569 3 [2, 2, 2, 821]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_821
  · decide

theorem prime_6577 : Nat.Prime 6577 := by
  apply certify 13 6577 5 [2, 2, 2, 2, 3, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_137
  · decide

theorem prime_6581 : Nat.Prime 6581 := by
  apply certify 13 6581 14 [2, 2, 5, 7, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_47
  · decide

theorem prime_6599 : Nat.Prime 6599 := by
  apply certify 13 6599 13 [2, 3299]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_3299
  · decide

theorem prime_6653 : Nat.Prime 6653 := by
  apply certify 13 6653 2 [2, 2, 1663]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1663
  · decide

theorem prime_6673 : Nat.Prime 6673 := by
  apply certify 13 6673 5 [2, 2, 2, 2, 3, 139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_139
  · decide

theorem prime_6679 : Nat.Prime 6679 := by
  apply certify 13 6679 7 [2, 3, 3, 7, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_53
  · decide

theorem prime_6689 : Nat.Prime 6689 := by
  apply certify 13 6689 3 [2, 2, 2, 2, 2, 11, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_19
  · decide

theorem prime_6691 : Nat.Prime 6691 := by
  apply certify 13 6691 2 [2, 3, 5, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_223
  · decide

theorem prime_6701 : Nat.Prime 6701 := by
  apply certify 13 6701 2 [2, 2, 5, 5, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_67
  · decide

theorem prime_6703 : Nat.Prime 6703 := by
  apply certify 13 6703 5 [2, 3, 1117]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1117
  · decide

theorem prime_6709 : Nat.Prime 6709 := by
  apply certify 13 6709 2 [2, 2, 3, 13, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_43
  · decide

theorem prime_6733 : Nat.Prime 6733 := by
  apply certify 13 6733 2 [2, 2, 3, 3, 11, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_17
  · decide

theorem prime_6737 : Nat.Prime 6737 := by
  apply certify 13 6737 3 [2, 2, 2, 2, 421]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_421
  · decide

theorem prime_6763 : Nat.Prime 6763 := by
  apply certify 13 6763 2 [2, 3, 7, 7, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_23
  · decide

theorem prime_6793 : Nat.Prime 6793 := by
  apply certify 13 6793 10 [2, 2, 2, 3, 283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_283
  · decide

theorem prime_6823 : Nat.Prime 6823 := by
  apply certify 13 6823 3 [2, 3, 3, 379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_379
  · decide

theorem prime_6827 : Nat.Prime 6827 := by
  apply certify 13 6827 2 [2, 3413]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_3413
  · decide

theorem prime_6829 : Nat.Prime 6829 := by
  apply certify 13 6829 2 [2, 2, 3, 569]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_569
  · decide

theorem prime_6841 : Nat.Prime 6841 := by
  apply certify 13 6841 22 [2, 2, 2, 3, 3, 5, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_19
  · decide

theorem prime_6857 : Nat.Prime 6857 := by
  apply certify 13 6857 3 [2, 2, 2, 857]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_857
  · decide

theorem prime_6871 : Nat.Prime 6871 := by
  apply certify 13 6871 3 [2, 3, 5, 229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_229
  · decide

theorem prime_6899 : Nat.Prime 6899 := by
  apply certify 13 6899 2 [2, 3449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_3449
  · decide

theorem prime_6907 : Nat.Prime 6907 := by
  apply certify 13 6907 2 [2, 3, 1151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1151
  · decide

theorem prime_6911 : Nat.Prime 6911 := by
  apply certify 13 6911 7 [2, 5, 691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_691
  · decide

theorem prime_6949 : Nat.Prime 6949 := by
  apply certify 13 6949 2 [2, 2, 3, 3, 193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_193
  · decide

theorem prime_6961 : Nat.Prime 6961 := by
  apply certify 13 6961 13 [2, 2, 2, 2, 3, 5, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29
  · decide

theorem prime_6967 : Nat.Prime 6967 := by
  apply certify 13 6967 5 [2, 3, 3, 3, 3, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_43
  · decide

theorem prime_6971 : Nat.Prime 6971 := by
  apply certify 13 6971 2 [2, 5, 17, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_41
  · decide

theorem prime_6977 : Nat.Prime 6977 := by
  apply certify 13 6977 3 [2, 2, 2, 2, 2, 2, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_109
  · decide

theorem prime_6983 : Nat.Prime 6983 := by
  apply certify 13 6983 5 [2, 3491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_3491
  · decide

theorem prime_6997 : Nat.Prime 6997 := by
  apply certify 13 6997 5 [2, 2, 3, 11, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_53
  · decide

theorem prime_7019 : Nat.Prime 7019 := by
  apply certify 13 7019 2 [2, 11, 11, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_11
    · exact prime_29
  · decide

theorem prime_7027 : Nat.Prime 7027 := by
  apply certify 13 7027 2 [2, 3, 1171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1171
  · decide

theorem prime_7103 : Nat.Prime 7103 := by
  apply certify 13 7103 5 [2, 53, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_53
    · exact prime_67
  · decide

theorem prime_7109 : Nat.Prime 7109 := by
  apply certify 13 7109 2 [2, 2, 1777]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1777
  · decide

theorem prime_7121 : Nat.Prime 7121 := by
  apply certify 13 7121 3 [2, 2, 2, 2, 5, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_89
  · decide

theorem prime_7129 : Nat.Prime 7129 := by
  apply certify 13 7129 7 [2, 2, 2, 3, 3, 3, 3, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
  · decide

theorem prime_7159 : Nat.Prime 7159 := by
  apply certify 13 7159 3 [2, 3, 1193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1193
  · decide

theorem prime_7207 : Nat.Prime 7207 := by
  apply certify 13 7207 3 [2, 3, 1201]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1201
  · decide

theorem prime_7211 : Nat.Prime 7211 := by
  apply certify 13 7211 2 [2, 5, 7, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_103
  · decide

theorem prime_7229 : Nat.Prime 7229 := by
  apply certify 13 7229 2 [2, 2, 13, 139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_139
  · decide

theorem prime_7283 : Nat.Prime 7283 := by
  apply certify 13 7283 2 [2, 11, 331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_331
  · decide

theorem prime_7307 : Nat.Prime 7307 := by
  apply certify 13 7307 2 [2, 13, 281]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_281
  · decide

theorem prime_7331 : Nat.Prime 7331 := by
  apply certify 13 7331 2 [2, 5, 733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_733
  · decide

theorem prime_7333 : Nat.Prime 7333 := by
  apply certify 13 7333 6 [2, 2, 3, 13, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_47
  · decide

theorem prime_7349 : Nat.Prime 7349 := by
  apply certify 13 7349 2 [2, 2, 11, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_167
  · decide

theorem prime_7393 : Nat.Prime 7393 := by
  apply certify 13 7393 5 [2, 2, 2, 2, 2, 3, 7, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
  · decide

theorem prime_7417 : Nat.Prime 7417 := by
  apply certify 13 7417 5 [2, 2, 2, 3, 3, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_103
  · decide

theorem prime_7459 : Nat.Prime 7459 := by
  apply certify 13 7459 2 [2, 3, 11, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_113
  · decide

theorem prime_7481 : Nat.Prime 7481 := by
  apply certify 13 7481 6 [2, 2, 2, 5, 11, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_17
  · decide

theorem prime_7487 : Nat.Prime 7487 := by
  apply certify 13 7487 5 [2, 19, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_197
  · decide

theorem prime_7499 : Nat.Prime 7499 := by
  apply certify 13 7499 2 [2, 23, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_163
  · decide

theorem prime_7507 : Nat.Prime 7507 := by
  apply certify 13 7507 2 [2, 3, 3, 3, 139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_139
  · decide

theorem prime_7523 : Nat.Prime 7523 := by
  apply certify 13 7523 2 [2, 3761]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_3761
  · decide

theorem prime_7541 : Nat.Prime 7541 := by
  apply certify 13 7541 2 [2, 2, 5, 13, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_29
  · decide

theorem prime_7559 : Nat.Prime 7559 := by
  apply certify 13 7559 13 [2, 3779]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_3779
  · decide

theorem prime_7561 : Nat.Prime 7561 := by
  apply certify 13 7561 13 [2, 2, 2, 3, 3, 3, 5, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
  · decide

theorem prime_7573 : Nat.Prime 7573 := by
  apply certify 13 7573 2 [2, 2, 3, 631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_631
  · decide

theorem prime_7577 : Nat.Prime 7577 := by
  apply certify 13 7577 3 [2, 2, 2, 947]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_947
  · decide

theorem prime_7583 : Nat.Prime 7583 := by
  apply certify 13 7583 5 [2, 17, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_223
  · decide

theorem prime_7589 : Nat.Prime 7589 := by
  apply certify 13 7589 2 [2, 2, 7, 271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_271
  · decide

theorem prime_7603 : Nat.Prime 7603 := by
  apply certify 13 7603 2 [2, 3, 7, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_181
  · decide

theorem prime_7639 : Nat.Prime 7639 := by
  apply certify 13 7639 7 [2, 3, 19, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_67
  · decide

theorem prime_7649 : Nat.Prime 7649 := by
  apply certify 13 7649 3 [2, 2, 2, 2, 2, 239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_239
  · decide

theorem prime_7669 : Nat.Prime 7669 := by
  apply certify 13 7669 2 [2, 2, 3, 3, 3, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_71
  · decide

theorem prime_7673 : Nat.Prime 7673 := by
  apply certify 13 7673 3 [2, 2, 2, 7, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_137
  · decide

theorem prime_7681 : Nat.Prime 7681 := by
  apply certify 13 7681 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
  · decide

theorem prime_7691 : Nat.Prime 7691 := by
  apply certify 13 7691 2 [2, 5, 769]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_769
  · decide

theorem prime_7699 : Nat.Prime 7699 := by
  apply certify 13 7699 3 [2, 3, 1283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1283
  · decide

theorem prime_7703 : Nat.Prime 7703 := by
  apply certify 13 7703 5 [2, 3851]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_3851
  · decide

theorem prime_7717 : Nat.Prime 7717 := by
  apply certify 13 7717 2 [2, 2, 3, 643]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_643
  · decide

theorem prime_7723 : Nat.Prime 7723 := by
  apply certify 13 7723 3 [2, 3, 3, 3, 11, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_13
  · decide

theorem prime_7727 : Nat.Prime 7727 := by
  apply certify 13 7727 5 [2, 3863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_3863
  · decide

theorem prime_7753 : Nat.Prime 7753 := by
  apply certify 13 7753 10 [2, 2, 2, 3, 17, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_19
  · decide

theorem prime_7759 : Nat.Prime 7759 := by
  apply certify 13 7759 3 [2, 3, 3, 431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_431
  · decide

theorem prime_7829 : Nat.Prime 7829 := by
  apply certify 13 7829 2 [2, 2, 19, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_103
  · decide

theorem prime_7867 : Nat.Prime 7867 := by
  apply certify 13 7867 3 [2, 3, 3, 19, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_19
    · exact prime_23
  · decide

theorem prime_7879 : Nat.Prime 7879 := by
  apply certify 13 7879 3 [2, 3, 13, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_101
  · decide

theorem prime_7883 : Nat.Prime 7883 := by
  apply certify 13 7883 2 [2, 7, 563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_563
  · decide

theorem prime_7901 : Nat.Prime 7901 := by
  apply certify 13 7901 2 [2, 2, 5, 5, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_79
  · decide

theorem prime_7919 : Nat.Prime 7919 := by
  apply certify 13 7919 7 [2, 37, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_107
  · decide

theorem prime_7937 : Nat.Prime 7937 := by
  apply certify 13 7937 3 [2, 2, 2, 2, 2, 2, 2, 2, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_31
  · decide

theorem prime_7963 : Nat.Prime 7963 := by
  apply certify 13 7963 5 [2, 3, 1327]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1327
  · decide

theorem prime_8009 : Nat.Prime 8009 := by
  apply certify 13 8009 3 [2, 2, 2, 7, 11, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_13
  · decide

theorem prime_8011 : Nat.Prime 8011 := by
  apply certify 13 8011 14 [2, 3, 3, 5, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_89
  · decide

theorem prime_8017 : Nat.Prime 8017 := by
  apply certify 13 8017 5 [2, 2, 2, 2, 3, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_167
  · decide

theorem prime_8081 : Nat.Prime 8081 := by
  apply certify 13 8081 3 [2, 2, 2, 2, 5, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_101
  · decide

theorem prime_8087 : Nat.Prime 8087 := by
  apply certify 13 8087 5 [2, 13, 311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_311
  · decide

theorem prime_8089 : Nat.Prime 8089 := by
  apply certify 13 8089 17 [2, 2, 2, 3, 337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_337
  · decide

theorem prime_8093 : Nat.Prime 8093 := by
  apply certify 13 8093 2 [2, 2, 7, 17, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_17
  · decide

theorem prime_8111 : Nat.Prime 8111 := by
  apply certify 13 8111 11 [2, 5, 811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_811
  · decide

theorem prime_8209 : Nat.Prime 8209 := by
  apply certify 14 8209 7 [2, 2, 2, 2, 3, 3, 3, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_19
  · decide

theorem prime_8233 : Nat.Prime 8233 := by
  apply certify 14 8233 10 [2, 2, 2, 3, 7, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_7
  · decide

theorem prime_8243 : Nat.Prime 8243 := by
  apply certify 14 8243 2 [2, 13, 317]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_317
  · decide

theorem prime_8263 : Nat.Prime 8263 := by
  apply certify 14 8263 3 [2, 3, 3, 3, 3, 3, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_17
  · decide

theorem prime_8269 : Nat.Prime 8269 := by
  apply certify 14 8269 2 [2, 2, 3, 13, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_53
  · decide

theorem prime_8287 : Nat.Prime 8287 := by
  apply certify 14 8287 3 [2, 3, 1381]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1381
  · decide

theorem prime_8311 : Nat.Prime 8311 := by
  apply certify 14 8311 3 [2, 3, 5, 277]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_277
  · decide

theorem prime_8329 : Nat.Prime 8329 := by
  apply certify 14 8329 7 [2, 2, 2, 3, 347]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_347
  · decide

theorem prime_8377 : Nat.Prime 8377 := by
  apply certify 14 8377 5 [2, 2, 2, 3, 349]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_349
  · decide

theorem prime_8387 : Nat.Prime 8387 := by
  apply certify 14 8387 2 [2, 7, 599]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_599
  · decide

theorem prime_8419 : Nat.Prime 8419 := by
  apply certify 14 8419 3 [2, 3, 23, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_61
  · decide

theorem prime_8443 : Nat.Prime 8443 := by
  apply certify 14 8443 2 [2, 3, 3, 7, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_67
  · decide

theorem prime_8447 : Nat.Prime 8447 := by
  apply certify 14 8447 5 [2, 41, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_103
  · decide

theorem prime_8461 : Nat.Prime 8461 := by
  apply certify 14 8461 6 [2, 2, 3, 3, 5, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_47
  · decide

theorem prime_8467 : Nat.Prime 8467 := by
  apply certify 14 8467 2 [2, 3, 17, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_83
  · decide

theorem prime_8501 : Nat.Prime 8501 := by
  apply certify 14 8501 7 [2, 2, 5, 5, 5, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_17
  · decide

theorem prime_8599 : Nat.Prime 8599 := by
  apply certify 14 8599 3 [2, 3, 1433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1433
  · decide

theorem prime_8627 : Nat.Prime 8627 := by
  apply certify 14 8627 2 [2, 19, 227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_227
  · decide

theorem prime_8663 : Nat.Prime 8663 := by
  apply certify 14 8663 5 [2, 61, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_61
    · exact prime_71
  · decide

theorem prime_8669 : Nat.Prime 8669 := by
  apply certify 14 8669 2 [2, 2, 11, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_197
  · decide

theorem prime_8677 : Nat.Prime 8677 := by
  apply certify 14 8677 2 [2, 2, 3, 3, 241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_241
  · decide

theorem prime_8681 : Nat.Prime 8681 := by
  apply certify 14 8681 15 [2, 2, 2, 5, 7, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_31
  · decide

theorem prime_8719 : Nat.Prime 8719 := by
  apply certify 14 8719 3 [2, 3, 1453]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1453
  · decide

theorem prime_8731 : Nat.Prime 8731 := by
  apply certify 14 8731 2 [2, 3, 3, 5, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_97
  · decide

theorem prime_8741 : Nat.Prime 8741 := by
  apply certify 14 8741 2 [2, 2, 5, 19, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_23
  · decide

theorem prime_8747 : Nat.Prime 8747 := by
  apply certify 14 8747 2 [2, 4373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_4373
  · decide

theorem prime_8761 : Nat.Prime 8761 := by
  apply certify 14 8761 23 [2, 2, 2, 3, 5, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_73
  · decide

theorem prime_8779 : Nat.Prime 8779 := by
  apply certify 14 8779 11 [2, 3, 7, 11, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_19
  · decide

theorem prime_8783 : Nat.Prime 8783 := by
  apply certify 14 8783 5 [2, 4391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_4391
  · decide

theorem prime_8819 : Nat.Prime 8819 := by
  apply certify 14 8819 2 [2, 4409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_4409
  · decide

theorem prime_8849 : Nat.Prime 8849 := by
  apply certify 14 8849 3 [2, 2, 2, 2, 7, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_79
  · decide

theorem prime_8861 : Nat.Prime 8861 := by
  apply certify 14 8861 2 [2, 2, 5, 443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_443
  · decide

theorem prime_8863 : Nat.Prime 8863 := by
  apply certify 14 8863 3 [2, 3, 7, 211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_211
  · decide

theorem prime_8867 : Nat.Prime 8867 := by
  apply certify 14 8867 2 [2, 11, 13, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_13
    · exact prime_31
  · decide

theorem prime_8887 : Nat.Prime 8887 := by
  apply certify 14 8887 3 [2, 3, 1481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1481
  · decide

theorem prime_8893 : Nat.Prime 8893 := by
  apply certify 14 8893 5 [2, 2, 3, 3, 13, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_19
  · decide

theorem prime_8929 : Nat.Prime 8929 := by
  apply certify 14 8929 11 [2, 2, 2, 2, 2, 3, 3, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_31
  · decide

theorem prime_8933 : Nat.Prime 8933 := by
  apply certify 14 8933 2 [2, 2, 7, 11, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_29
  · decide

theorem prime_8951 : Nat.Prime 8951 := by
  apply certify 14 8951 13 [2, 5, 5, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_179
  · decide

theorem prime_8963 : Nat.Prime 8963 := by
  apply certify 14 8963 2 [2, 4481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_4481
  · decide

theorem prime_8969 : Nat.Prime 8969 := by
  apply certify 14 8969 3 [2, 2, 2, 19, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_59
  · decide

theorem prime_8971 : Nat.Prime 8971 := by
  apply certify 14 8971 2 [2, 3, 5, 13, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_23
  · decide

theorem prime_8999 : Nat.Prime 8999 := by
  apply certify 14 8999 7 [2, 11, 409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_409
  · decide

theorem prime_9001 : Nat.Prime 9001 := by
  apply certify 14 9001 7 [2, 2, 2, 3, 3, 5, 5, 5]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
  · decide

theorem prime_9091 : Nat.Prime 9091 := by
  apply certify 14 9091 3 [2, 3, 3, 5, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_101
  · decide

theorem prime_9151 : Nat.Prime 9151 := by
  apply certify 14 9151 3 [2, 3, 5, 5, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_61
  · decide

theorem prime_9181 : Nat.Prime 9181 := by
  apply certify 14 9181 2 [2, 2, 3, 3, 3, 5, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_17
  · decide

theorem prime_9239 : Nat.Prime 9239 := by
  apply certify 14 9239 19 [2, 31, 149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_149
  · decide

theorem prime_9277 : Nat.Prime 9277 := by
  apply certify 14 9277 5 [2, 2, 3, 773]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_773
  · decide

theorem prime_9281 : Nat.Prime 9281 := by
  apply certify 14 9281 3 [2, 2, 2, 2, 2, 2, 5, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_29
  · decide

theorem prime_9283 : Nat.Prime 9283 := by
  apply certify 14 9283 2 [2, 3, 7, 13, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_17
  · decide

theorem prime_9337 : Nat.Prime 9337 := by
  apply certify 14 9337 5 [2, 2, 2, 3, 389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_389
  · decide

theorem prime_9341 : Nat.Prime 9341 := by
  apply certify 14 9341 2 [2, 2, 5, 467]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_467
  · decide

theorem prime_9343 : Nat.Prime 9343 := by
  apply certify 14 9343 5 [2, 3, 3, 3, 173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_173
  · decide

theorem prime_9371 : Nat.Prime 9371 := by
  apply certify 14 9371 2 [2, 5, 937]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_937
  · decide

theorem prime_9397 : Nat.Prime 9397 := by
  apply certify 14 9397 2 [2, 2, 3, 3, 3, 3, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_29
  · decide

theorem prime_9419 : Nat.Prime 9419 := by
  apply certify 14 9419 2 [2, 17, 277]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_277
  · decide

theorem prime_9421 : Nat.Prime 9421 := by
  apply certify 14 9421 2 [2, 2, 3, 5, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_157
  · decide

theorem prime_9439 : Nat.Prime 9439 := by
  apply certify 14 9439 22 [2, 3, 11, 11, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_13
  · decide

theorem prime_9467 : Nat.Prime 9467 := by
  apply certify 14 9467 2 [2, 4733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_4733
  · decide

theorem prime_9479 : Nat.Prime 9479 := by
  apply certify 14 9479 7 [2, 7, 677]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_677
  · decide

theorem prime_9497 : Nat.Prime 9497 := by
  apply certify 14 9497 3 [2, 2, 2, 1187]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1187
  · decide

theorem prime_9511 : Nat.Prime 9511 := by
  apply certify 14 9511 3 [2, 3, 5, 317]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_317
  · decide

theorem prime_9521 : Nat.Prime 9521 := by
  apply certify 14 9521 3 [2, 2, 2, 2, 5, 7, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_17
  · decide

theorem prime_9539 : Nat.Prime 9539 := by
  apply certify 14 9539 2 [2, 19, 251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_251
  · decide

theorem prime_9587 : Nat.Prime 9587 := by
  apply certify 14 9587 2 [2, 4793]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_4793
  · decide

theorem prime_9623 : Nat.Prime 9623 := by
  apply certify 14 9623 5 [2, 17, 283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_283
  · decide

theorem prime_9631 : Nat.Prime 9631 := by
  apply certify 14 9631 3 [2, 3, 3, 5, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_107
  · decide

theorem prime_9649 : Nat.Prime 9649 := by
  apply certify 14 9649 7 [2, 2, 2, 2, 3, 3, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_67
  · decide

theorem prime_9661 : Nat.Prime 9661 := by
  apply certify 14 9661 2 [2, 2, 3, 5, 7, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_23
  · decide

theorem prime_9677 : Nat.Prime 9677 := by
  apply certify 14 9677 2 [2, 2, 41, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_41
    · exact prime_59
  · decide

theorem prime_9679 : Nat.Prime 9679 := by
  apply certify 14 9679 3 [2, 3, 1613]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1613
  · decide

theorem prime_9689 : Nat.Prime 9689 := by
  apply certify 14 9689 3 [2, 2, 2, 7, 173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_173
  · decide

theorem prime_9697 : Nat.Prime 9697 := by
  apply certify 14 9697 10 [2, 2, 2, 2, 2, 3, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_101
  · decide

theorem prime_9721 : Nat.Prime 9721 := by
  apply certify 14 9721 7 [2, 2, 2, 3, 3, 3, 3, 3, 5]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
  · decide

theorem prime_9733 : Nat.Prime 9733 := by
  apply certify 14 9733 2 [2, 2, 3, 811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_811
  · decide

theorem prime_9739 : Nat.Prime 9739 := by
  apply certify 14 9739 3 [2, 3, 3, 541]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_541
  · decide

theorem prime_9767 : Nat.Prime 9767 := by
  apply certify 14 9767 5 [2, 19, 257]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_257
  · decide

theorem prime_9781 : Nat.Prime 9781 := by
  apply certify 14 9781 6 [2, 2, 3, 5, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_163
  · decide

theorem prime_9787 : Nat.Prime 9787 := by
  apply certify 14 9787 3 [2, 3, 7, 233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_233
  · decide

theorem prime_9791 : Nat.Prime 9791 := by
  apply certify 14 9791 11 [2, 5, 11, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_89
  · decide

theorem prime_9811 : Nat.Prime 9811 := by
  apply certify 14 9811 3 [2, 3, 3, 5, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_109
  · decide

theorem prime_9829 : Nat.Prime 9829 := by
  apply certify 14 9829 10 [2, 2, 3, 3, 3, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
  · decide

theorem prime_9833 : Nat.Prime 9833 := by
  apply certify 14 9833 3 [2, 2, 2, 1229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1229
  · decide

theorem prime_9851 : Nat.Prime 9851 := by
  apply certify 14 9851 2 [2, 5, 5, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_197
  · decide

theorem prime_9871 : Nat.Prime 9871 := by
  apply certify 14 9871 3 [2, 3, 5, 7, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_47
  · decide

theorem prime_9883 : Nat.Prime 9883 := by
  apply certify 14 9883 2 [2, 3, 3, 3, 3, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_61
  · decide

theorem prime_9887 : Nat.Prime 9887 := by
  apply certify 14 9887 5 [2, 4943]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_4943
  · decide

theorem prime_9901 : Nat.Prime 9901 := by
  apply certify 14 9901 2 [2, 2, 3, 3, 5, 5, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
  · decide

theorem prime_9907 : Nat.Prime 9907 := by
  apply certify 14 9907 2 [2, 3, 13, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_127
  · decide

theorem prime_9929 : Nat.Prime 9929 := by
  apply certify 14 9929 3 [2, 2, 2, 17, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_73
  · decide

theorem prime_9931 : Nat.Prime 9931 := by
  apply certify 14 9931 10 [2, 3, 5, 331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_331
  · decide

theorem prime_10037 : Nat.Prime 10037 := by
  apply certify 14 10037 2 [2, 2, 13, 193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_193
  · decide

theorem prime_10079 : Nat.Prime 10079 := by
  apply certify 14 10079 11 [2, 5039]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_5039
  · decide

theorem prime_10091 : Nat.Prime 10091 := by
  apply certify 14 10091 2 [2, 5, 1009]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1009
  · decide

theorem prime_10099 : Nat.Prime 10099 := by
  apply certify 14 10099 2 [2, 3, 3, 3, 11, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_17
  · decide

theorem prime_10133 : Nat.Prime 10133 := by
  apply certify 14 10133 2 [2, 2, 17, 149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_149
  · decide

theorem prime_10139 : Nat.Prime 10139 := by
  apply certify 14 10139 2 [2, 37, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_137
  · decide

theorem prime_10141 : Nat.Prime 10141 := by
  apply certify 14 10141 2 [2, 2, 3, 5, 13, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_13
  · decide

theorem prime_10151 : Nat.Prime 10151 := by
  apply certify 14 10151 7 [2, 5, 5, 7, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_29
  · decide

theorem prime_10159 : Nat.Prime 10159 := by
  apply certify 14 10159 3 [2, 3, 1693]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1693
  · decide

theorem prime_10169 : Nat.Prime 10169 := by
  apply certify 14 10169 3 [2, 2, 2, 31, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_41
  · decide

theorem prime_10177 : Nat.Prime 10177 := by
  apply certify 14 10177 7 [2, 2, 2, 2, 2, 2, 3, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_53
  · decide

theorem prime_10181 : Nat.Prime 10181 := by
  apply certify 14 10181 2 [2, 2, 5, 509]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_509
  · decide

theorem prime_10193 : Nat.Prime 10193 := by
  apply certify 14 10193 3 [2, 2, 2, 2, 7, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_13
  · decide

theorem prime_10211 : Nat.Prime 10211 := by
  apply certify 14 10211 6 [2, 5, 1021]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1021
  · decide

theorem prime_10253 : Nat.Prime 10253 := by
  apply certify 14 10253 2 [2, 2, 11, 233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_233
  · decide

theorem prime_10259 : Nat.Prime 10259 := by
  apply certify 14 10259 2 [2, 23, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_223
  · decide

theorem prime_10267 : Nat.Prime 10267 := by
  apply certify 14 10267 2 [2, 3, 29, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_59
  · decide

theorem prime_10271 : Nat.Prime 10271 := by
  apply certify 14 10271 7 [2, 5, 13, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_79
  · decide

theorem prime_10273 : Nat.Prime 10273 := by
  apply certify 14 10273 10 [2, 2, 2, 2, 2, 3, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_107
  · decide

theorem prime_10289 : Nat.Prime 10289 := by
  apply certify 14 10289 3 [2, 2, 2, 2, 643]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_643
  · decide

theorem prime_10313 : Nat.Prime 10313 := by
  apply certify 14 10313 3 [2, 2, 2, 1289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1289
  · decide

theorem prime_10321 : Nat.Prime 10321 := by
  apply certify 14 10321 7 [2, 2, 2, 2, 3, 5, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_43
  · decide

theorem prime_10331 : Nat.Prime 10331 := by
  apply certify 14 10331 2 [2, 5, 1033]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1033
  · decide

theorem prime_10343 : Nat.Prime 10343 := by
  apply certify 14 10343 5 [2, 5171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_5171
  · decide

theorem prime_10357 : Nat.Prime 10357 := by
  apply certify 14 10357 2 [2, 2, 3, 863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_863
  · decide

theorem prime_10399 : Nat.Prime 10399 := by
  apply certify 14 10399 6 [2, 3, 1733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1733
  · decide

theorem prime_10427 : Nat.Prime 10427 := by
  apply certify 14 10427 2 [2, 13, 401]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_401
  · decide

theorem prime_10453 : Nat.Prime 10453 := by
  apply certify 14 10453 5 [2, 2, 3, 13, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_67
  · decide

theorem prime_10457 : Nat.Prime 10457 := by
  apply certify 14 10457 3 [2, 2, 2, 1307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1307
  · decide

theorem prime_10477 : Nat.Prime 10477 := by
  apply certify 14 10477 2 [2, 2, 3, 3, 3, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_97
  · decide

theorem prime_10487 : Nat.Prime 10487 := by
  apply certify 14 10487 5 [2, 7, 7, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_107
  · decide

theorem prime_10499 : Nat.Prime 10499 := by
  apply certify 14 10499 2 [2, 29, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_181
  · decide

theorem prime_10529 : Nat.Prime 10529 := by
  apply certify 14 10529 3 [2, 2, 2, 2, 2, 7, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_47
  · decide

theorem prime_10567 : Nat.Prime 10567 := by
  apply certify 14 10567 6 [2, 3, 3, 587]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_587
  · decide

theorem prime_10589 : Nat.Prime 10589 := by
  apply certify 14 10589 2 [2, 2, 2647]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2647
  · decide

theorem prime_10601 : Nat.Prime 10601 := by
  apply certify 14 10601 3 [2, 2, 2, 5, 5, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_53
  · decide

theorem prime_10627 : Nat.Prime 10627 := by
  apply certify 14 10627 5 [2, 3, 7, 11, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_23
  · decide

theorem prime_10663 : Nat.Prime 10663 := by
  apply certify 14 10663 3 [2, 3, 1777]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1777
  · decide

theorem prime_10667 : Nat.Prime 10667 := by
  apply certify 14 10667 2 [2, 5333]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_5333
  · decide

theorem prime_10687 : Nat.Prime 10687 := by
  apply certify 14 10687 5 [2, 3, 13, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_137
  · decide

theorem prime_10733 : Nat.Prime 10733 := by
  apply certify 14 10733 2 [2, 2, 2683]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2683
  · decide

theorem prime_10753 : Nat.Prime 10753 := by
  apply certify 14 10753 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
  · decide

theorem prime_10771 : Nat.Prime 10771 := by
  apply certify 14 10771 3 [2, 3, 5, 359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_359
  · decide

theorem prime_10781 : Nat.Prime 10781 := by
  apply certify 14 10781 10 [2, 2, 5, 7, 7, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
  · decide

theorem prime_10789 : Nat.Prime 10789 := by
  apply certify 14 10789 2 [2, 2, 3, 29, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_31
  · decide

theorem prime_10889 : Nat.Prime 10889 := by
  apply certify 14 10889 3 [2, 2, 2, 1361]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1361
  · decide

theorem prime_10979 : Nat.Prime 10979 := by
  apply certify 14 10979 2 [2, 11, 499]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_499
  · decide

theorem prime_10987 : Nat.Prime 10987 := by
  apply certify 14 10987 2 [2, 3, 1831]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1831
  · decide

theorem prime_10993 : Nat.Prime 10993 := by
  apply certify 14 10993 7 [2, 2, 2, 2, 3, 229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_229
  · decide

theorem prime_11047 : Nat.Prime 11047 := by
  apply certify 14 11047 3 [2, 3, 7, 263]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_263
  · decide

theorem prime_11057 : Nat.Prime 11057 := by
  apply certify 14 11057 3 [2, 2, 2, 2, 691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_691
  · decide

theorem prime_11059 : Nat.Prime 11059 := by
  apply certify 14 11059 10 [2, 3, 19, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_97
  · decide

theorem prime_11071 : Nat.Prime 11071 := by
  apply certify 14 11071 3 [2, 3, 3, 3, 5, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_41
  · decide

theorem prime_11083 : Nat.Prime 11083 := by
  apply certify 14 11083 2 [2, 3, 1847]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1847
  · decide

theorem prime_11131 : Nat.Prime 11131 := by
  apply certify 14 11131 2 [2, 3, 5, 7, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_53
  · decide

theorem prime_11161 : Nat.Prime 11161 := by
  apply certify 14 11161 7 [2, 2, 2, 3, 3, 5, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_31
  · decide

theorem prime_11171 : Nat.Prime 11171 := by
  apply certify 14 11171 2 [2, 5, 1117]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1117
  · decide

theorem prime_11197 : Nat.Prime 11197 := by
  apply certify 14 11197 2 [2, 2, 3, 3, 311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_311
  · decide

theorem prime_11213 : Nat.Prime 11213 := by
  apply certify 14 11213 2 [2, 2, 2803]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2803
  · decide

theorem prime_11251 : Nat.Prime 11251 := by
  apply certify 14 11251 13 [2, 3, 3, 5, 5, 5, 5]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
  · decide

theorem prime_11257 : Nat.Prime 11257 := by
  apply certify 14 11257 10 [2, 2, 2, 3, 7, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_67
  · decide

theorem prime_11273 : Nat.Prime 11273 := by
  apply certify 14 11273 3 [2, 2, 2, 1409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1409
  · decide

theorem prime_11279 : Nat.Prime 11279 := by
  apply certify 14 11279 7 [2, 5639]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_5639
  · decide

theorem prime_11329 : Nat.Prime 11329 := by
  apply certify 14 11329 7 [2, 2, 2, 2, 2, 2, 3, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_59
  · decide

theorem prime_11369 : Nat.Prime 11369 := by
  apply certify 14 11369 3 [2, 2, 2, 7, 7, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_29
  · decide

theorem prime_11393 : Nat.Prime 11393 := by
  apply certify 14 11393 3 [2, 2, 2, 2, 2, 2, 2, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_89
  · decide

theorem prime_11411 : Nat.Prime 11411 := by
  apply certify 14 11411 7 [2, 5, 7, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_163
  · decide

theorem prime_11423 : Nat.Prime 11423 := by
  apply certify 14 11423 5 [2, 5711]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_5711
  · decide

theorem prime_11437 : Nat.Prime 11437 := by
  apply certify 14 11437 2 [2, 2, 3, 953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_953
  · decide

theorem prime_11471 : Nat.Prime 11471 := by
  apply certify 14 11471 11 [2, 5, 31, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_37
  · decide

theorem prime_11483 : Nat.Prime 11483 := by
  apply certify 14 11483 2 [2, 5741]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_5741
  · decide

theorem prime_11491 : Nat.Prime 11491 := by
  apply certify 14 11491 3 [2, 3, 5, 383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_383
  · decide

theorem prime_11497 : Nat.Prime 11497 := by
  apply certify 14 11497 7 [2, 2, 2, 3, 479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_479
  · decide

theorem prime_11527 : Nat.Prime 11527 := by
  apply certify 14 11527 5 [2, 3, 17, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_113
  · decide

theorem prime_11549 : Nat.Prime 11549 := by
  apply certify 14 11549 2 [2, 2, 2887]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2887
  · decide

theorem prime_11617 : Nat.Prime 11617 := by
  apply certify 14 11617 10 [2, 2, 2, 2, 2, 3, 11, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
  · decide

theorem prime_11657 : Nat.Prime 11657 := by
  apply certify 14 11657 3 [2, 2, 2, 31, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_47
  · decide

theorem prime_11699 : Nat.Prime 11699 := by
  apply certify 14 11699 2 [2, 5849]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_5849
  · decide

theorem prime_11743 : Nat.Prime 11743 := by
  apply certify 14 11743 3 [2, 3, 19, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_103
  · decide

theorem prime_11783 : Nat.Prime 11783 := by
  apply certify 14 11783 5 [2, 43, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_137
  · decide

theorem prime_11801 : Nat.Prime 11801 := by
  apply certify 14 11801 3 [2, 2, 2, 5, 5, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_59
  · decide

theorem prime_11827 : Nat.Prime 11827 := by
  apply certify 14 11827 2 [2, 3, 3, 3, 3, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_73
  · decide

theorem prime_11833 : Nat.Prime 11833 := by
  apply certify 14 11833 5 [2, 2, 2, 3, 17, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_29
  · decide

theorem prime_11863 : Nat.Prime 11863 := by
  apply certify 14 11863 3 [2, 3, 3, 659]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_659
  · decide

theorem prime_11897 : Nat.Prime 11897 := by
  apply certify 14 11897 3 [2, 2, 2, 1487]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1487
  · decide

theorem prime_11909 : Nat.Prime 11909 := by
  apply certify 14 11909 2 [2, 2, 13, 229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_229
  · decide

theorem prime_11923 : Nat.Prime 11923 := by
  apply certify 14 11923 5 [2, 3, 1987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1987
  · decide

theorem prime_11933 : Nat.Prime 11933 := by
  apply certify 14 11933 2 [2, 2, 19, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_157
  · decide

theorem prime_11953 : Nat.Prime 11953 := by
  apply certify 14 11953 5 [2, 2, 2, 2, 3, 3, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_83
  · decide

theorem prime_11959 : Nat.Prime 11959 := by
  apply certify 14 11959 3 [2, 3, 1993]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1993
  · decide

theorem prime_11981 : Nat.Prime 11981 := by
  apply certify 14 11981 2 [2, 2, 5, 599]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_599
  · decide

theorem prime_11987 : Nat.Prime 11987 := by
  apply certify 14 11987 2 [2, 13, 461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_461
  · decide

theorem prime_12007 : Nat.Prime 12007 := by
  apply certify 14 12007 13 [2, 3, 3, 23, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_23
    · exact prime_29
  · decide

theorem prime_12011 : Nat.Prime 12011 := by
  apply certify 14 12011 2 [2, 5, 1201]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1201
  · decide

theorem prime_12049 : Nat.Prime 12049 := by
  apply certify 14 12049 13 [2, 2, 2, 2, 3, 251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_251
  · decide

theorem prime_12071 : Nat.Prime 12071 := by
  apply certify 14 12071 11 [2, 5, 17, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_71
  · decide

theorem prime_12107 : Nat.Prime 12107 := by
  apply certify 14 12107 2 [2, 6053]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_6053
  · decide

theorem prime_12109 : Nat.Prime 12109 := by
  apply certify 14 12109 6 [2, 2, 3, 1009]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1009
  · decide

theorem prime_12119 : Nat.Prime 12119 := by
  apply certify 14 12119 7 [2, 73, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_73
    · exact prime_83
  · decide

theorem prime_12149 : Nat.Prime 12149 := by
  apply certify 14 12149 2 [2, 2, 3037]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3037
  · decide

theorem prime_12227 : Nat.Prime 12227 := by
  apply certify 14 12227 2 [2, 6113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_6113
  · decide

theorem prime_12241 : Nat.Prime 12241 := by
  apply certify 14 12241 7 [2, 2, 2, 2, 3, 3, 5, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_17
  · decide

theorem prime_12263 : Nat.Prime 12263 := by
  apply certify 14 12263 5 [2, 6131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_6131
  · decide

theorem prime_12269 : Nat.Prime 12269 := by
  apply certify 14 12269 2 [2, 2, 3067]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3067
  · decide

theorem prime_12323 : Nat.Prime 12323 := by
  apply certify 14 12323 2 [2, 61, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_61
    · exact prime_101
  · decide

theorem prime_12329 : Nat.Prime 12329 := by
  apply certify 14 12329 3 [2, 2, 2, 23, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_67
  · decide

theorem prime_12473 : Nat.Prime 12473 := by
  apply certify 14 12473 3 [2, 2, 2, 1559]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1559
  · decide

theorem prime_12497 : Nat.Prime 12497 := by
  apply certify 14 12497 3 [2, 2, 2, 2, 11, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_71
  · decide

theorem prime_12517 : Nat.Prime 12517 := by
  apply certify 14 12517 6 [2, 2, 3, 7, 149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_149
  · decide

theorem prime_12553 : Nat.Prime 12553 := by
  apply certify 14 12553 5 [2, 2, 2, 3, 523]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_523
  · decide

theorem prime_12569 : Nat.Prime 12569 := by
  apply certify 14 12569 3 [2, 2, 2, 1571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1571
  · decide

theorem prime_12577 : Nat.Prime 12577 := by
  apply certify 14 12577 10 [2, 2, 2, 2, 2, 3, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_131
  · decide

theorem prime_12601 : Nat.Prime 12601 := by
  apply certify 14 12601 11 [2, 2, 2, 3, 3, 5, 5, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
  · decide

theorem prime_12647 : Nat.Prime 12647 := by
  apply certify 14 12647 5 [2, 6323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_6323
  · decide

theorem prime_12659 : Nat.Prime 12659 := by
  apply certify 14 12659 2 [2, 6329]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_6329
  · decide

theorem prime_12689 : Nat.Prime 12689 := by
  apply certify 14 12689 3 [2, 2, 2, 2, 13, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_61
  · decide

theorem prime_12697 : Nat.Prime 12697 := by
  apply certify 14 12697 7 [2, 2, 2, 3, 23, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_23
  · decide

theorem prime_12721 : Nat.Prime 12721 := by
  apply certify 14 12721 13 [2, 2, 2, 2, 3, 5, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_53
  · decide

theorem prime_12757 : Nat.Prime 12757 := by
  apply certify 14 12757 2 [2, 2, 3, 1063]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1063
  · decide

theorem prime_12763 : Nat.Prime 12763 := by
  apply certify 14 12763 2 [2, 3, 3, 709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_709
  · decide

theorem prime_12791 : Nat.Prime 12791 := by
  apply certify 14 12791 7 [2, 5, 1279]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1279
  · decide

theorem prime_12823 : Nat.Prime 12823 := by
  apply certify 14 12823 3 [2, 3, 2137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2137
  · decide

theorem prime_12829 : Nat.Prime 12829 := by
  apply certify 14 12829 2 [2, 2, 3, 1069]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1069
  · decide

theorem prime_12853 : Nat.Prime 12853 := by
  apply certify 14 12853 5 [2, 2, 3, 3, 3, 7, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_17
  · decide

theorem prime_12893 : Nat.Prime 12893 := by
  apply certify 14 12893 3 [2, 2, 11, 293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_293
  · decide

theorem prime_12907 : Nat.Prime 12907 := by
  apply certify 14 12907 2 [2, 3, 3, 3, 239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_239
  · decide

theorem prime_12911 : Nat.Prime 12911 := by
  apply certify 14 12911 23 [2, 5, 1291]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1291
  · decide

theorem prime_12917 : Nat.Prime 12917 := by
  apply certify 14 12917 2 [2, 2, 3229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3229
  · decide

theorem prime_12919 : Nat.Prime 12919 := by
  apply certify 14 12919 6 [2, 3, 2153]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2153
  · decide

theorem prime_12923 : Nat.Prime 12923 := by
  apply certify 14 12923 2 [2, 7, 13, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_71
  · decide

theorem prime_12941 : Nat.Prime 12941 := by
  apply certify 14 12941 2 [2, 2, 5, 647]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_647
  · decide

theorem prime_12967 : Nat.Prime 12967 := by
  apply certify 14 12967 3 [2, 3, 2161]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2161
  · decide

theorem prime_12973 : Nat.Prime 12973 := by
  apply certify 14 12973 14 [2, 2, 3, 23, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_47
  · decide

theorem prime_12983 : Nat.Prime 12983 := by
  apply certify 14 12983 5 [2, 6491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_6491
  · decide

theorem prime_13001 : Nat.Prime 13001 := by
  apply certify 14 13001 3 [2, 2, 2, 5, 5, 5, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_13
  · decide

theorem prime_13003 : Nat.Prime 13003 := by
  apply certify 14 13003 5 [2, 3, 11, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_197
  · decide

theorem prime_13007 : Nat.Prime 13007 := by
  apply certify 14 13007 5 [2, 7, 929]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_929
  · decide

theorem prime_13009 : Nat.Prime 13009 := by
  apply certify 14 13009 7 [2, 2, 2, 2, 3, 271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_271
  · decide

theorem prime_13043 : Nat.Prime 13043 := by
  apply certify 14 13043 2 [2, 6521]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_6521
  · decide

theorem prime_13099 : Nat.Prime 13099 := by
  apply certify 14 13099 3 [2, 3, 37, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_59
  · decide

theorem prime_13151 : Nat.Prime 13151 := by
  apply certify 14 13151 13 [2, 5, 5, 263]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_263
  · decide

theorem prime_13171 : Nat.Prime 13171 := by
  apply certify 14 13171 11 [2, 3, 5, 439]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_439
  · decide

theorem prime_13177 : Nat.Prime 13177 := by
  apply certify 14 13177 5 [2, 2, 2, 3, 3, 3, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_61
  · decide

theorem prime_13219 : Nat.Prime 13219 := by
  apply certify 14 13219 3 [2, 3, 2203]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2203
  · decide

end OrdowskiPrimes.Supplement
