import PrimeBlock03

namespace OrdowskiPrimes.Supplement
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_29077 : Nat.Prime 29077 := by
  apply certify 15 29077 2 [2, 2, 3, 2423]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2423
  · decide

theorem prime_29147 : Nat.Prime 29147 := by
  apply certify 15 29147 2 [2, 13, 19, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_19
    · exact prime_59
  · decide

theorem prime_29363 : Nat.Prime 29363 := by
  apply certify 15 29363 2 [2, 53, 277]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_53
    · exact prime_277
  · decide

theorem prime_29437 : Nat.Prime 29437 := by
  apply certify 15 29437 2 [2, 2, 3, 11, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_223
  · decide

theorem prime_29567 : Nat.Prime 29567 := by
  apply certify 15 29567 5 [2, 14783]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_14783
  · decide

theorem prime_29573 : Nat.Prime 29573 := by
  apply certify 15 29573 2 [2, 2, 7393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7393
  · decide

theorem prime_29789 : Nat.Prime 29789 := by
  apply certify 15 29789 2 [2, 2, 11, 677]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_677
  · decide

theorem prime_29851 : Nat.Prime 29851 := by
  apply certify 15 29851 2 [2, 3, 5, 5, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_199
  · decide

theorem prime_29881 : Nat.Prime 29881 := by
  apply certify 15 29881 7 [2, 2, 2, 3, 3, 5, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_83
  · decide

theorem prime_29917 : Nat.Prime 29917 := by
  apply certify 15 29917 2 [2, 2, 3, 3, 3, 277]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_277
  · decide

theorem prime_29927 : Nat.Prime 29927 := by
  apply certify 15 29927 5 [2, 13, 1151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_1151
  · decide

theorem prime_29959 : Nat.Prime 29959 := by
  apply certify 15 29959 6 [2, 3, 4993]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4993
  · decide

theorem prime_30103 : Nat.Prime 30103 := by
  apply certify 15 30103 3 [2, 3, 29, 173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_173
  · decide

theorem prime_30119 : Nat.Prime 30119 := by
  apply certify 15 30119 11 [2, 11, 37, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_37
    · exact prime_37
  · decide

theorem prime_30181 : Nat.Prime 30181 := by
  apply certify 15 30181 2 [2, 2, 3, 5, 503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_503
  · decide

theorem prime_30253 : Nat.Prime 30253 := by
  apply certify 15 30253 2 [2, 2, 3, 2521]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2521
  · decide

theorem prime_30259 : Nat.Prime 30259 := by
  apply certify 15 30259 3 [2, 3, 3, 41, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_41
    · exact prime_41
  · decide

theorem prime_30293 : Nat.Prime 30293 := by
  apply certify 15 30293 2 [2, 2, 7573]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7573
  · decide

theorem prime_30319 : Nat.Prime 30319 := by
  apply certify 15 30319 3 [2, 3, 31, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_163
  · decide

theorem prime_30427 : Nat.Prime 30427 := by
  apply certify 15 30427 5 [2, 3, 11, 461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_461
  · decide

theorem prime_30449 : Nat.Prime 30449 := by
  apply certify 15 30449 3 [2, 2, 2, 2, 11, 173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_173
  · decide

theorem prime_30539 : Nat.Prime 30539 := by
  apply certify 15 30539 2 [2, 15269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_15269
  · decide

theorem prime_30559 : Nat.Prime 30559 := by
  apply certify 15 30559 7 [2, 3, 11, 463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_463
  · decide

theorem prime_30593 : Nat.Prime 30593 := by
  apply certify 15 30593 3 [2, 2, 2, 2, 2, 2, 2, 239]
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
    · exact prime_239
  · decide

theorem prime_30643 : Nat.Prime 30643 := by
  apply certify 15 30643 2 [2, 3, 5107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5107
  · decide

theorem prime_30689 : Nat.Prime 30689 := by
  apply certify 15 30689 3 [2, 2, 2, 2, 2, 7, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_137
  · decide

theorem prime_30697 : Nat.Prime 30697 := by
  apply certify 15 30697 10 [2, 2, 2, 3, 1279]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1279
  · decide

theorem prime_30763 : Nat.Prime 30763 := by
  apply certify 15 30763 2 [2, 3, 3, 1709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1709
  · decide

theorem prime_30817 : Nat.Prime 30817 := by
  apply certify 15 30817 5 [2, 2, 2, 2, 2, 3, 3, 107]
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
    · exact prime_107
  · decide

theorem prime_30851 : Nat.Prime 30851 := by
  apply certify 15 30851 2 [2, 5, 5, 617]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_617
  · decide

theorem prime_30869 : Nat.Prime 30869 := by
  apply certify 15 30869 2 [2, 2, 7717]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7717
  · decide

theorem prime_30937 : Nat.Prime 30937 := by
  apply certify 15 30937 15 [2, 2, 2, 3, 1289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1289
  · decide

theorem prime_31013 : Nat.Prime 31013 := by
  apply certify 15 31013 2 [2, 2, 7753]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7753
  · decide

theorem prime_31063 : Nat.Prime 31063 := by
  apply certify 15 31063 3 [2, 3, 31, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_167
  · decide

theorem prime_31091 : Nat.Prime 31091 := by
  apply certify 15 31091 2 [2, 5, 3109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_3109
  · decide

theorem prime_31121 : Nat.Prime 31121 := by
  apply certify 15 31121 3 [2, 2, 2, 2, 5, 389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_389
  · decide

theorem prime_31151 : Nat.Prime 31151 := by
  apply certify 15 31151 7 [2, 5, 5, 7, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_89
  · decide

theorem prime_31249 : Nat.Prime 31249 := by
  apply certify 15 31249 23 [2, 2, 2, 2, 3, 3, 7, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_31
  · decide

theorem prime_31393 : Nat.Prime 31393 := by
  apply certify 15 31393 5 [2, 2, 2, 2, 2, 3, 3, 109]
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
    · exact prime_109
  · decide

theorem prime_31469 : Nat.Prime 31469 := by
  apply certify 15 31469 2 [2, 2, 7867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7867
  · decide

theorem prime_31489 : Nat.Prime 31489 := by
  apply certify 15 31489 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_41
  · decide

theorem prime_31541 : Nat.Prime 31541 := by
  apply certify 15 31541 3 [2, 2, 5, 19, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_83
  · decide

theorem prime_31543 : Nat.Prime 31543 := by
  apply certify 15 31543 3 [2, 3, 7, 751]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_751
  · decide

theorem prime_31601 : Nat.Prime 31601 := by
  apply certify 15 31601 3 [2, 2, 2, 2, 5, 5, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_79
  · decide

theorem prime_31649 : Nat.Prime 31649 := by
  apply certify 15 31649 3 [2, 2, 2, 2, 2, 23, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_43
  · decide

theorem prime_31657 : Nat.Prime 31657 := by
  apply certify 15 31657 5 [2, 2, 2, 3, 1319]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1319
  · decide

theorem prime_31663 : Nat.Prime 31663 := by
  apply certify 15 31663 3 [2, 3, 3, 1759]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1759
  · decide

theorem prime_31723 : Nat.Prime 31723 := by
  apply certify 15 31723 3 [2, 3, 17, 311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_311
  · decide

theorem prime_32083 : Nat.Prime 32083 := by
  apply certify 15 32083 2 [2, 3, 5347]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5347
  · decide

theorem prime_32203 : Nat.Prime 32203 := by
  apply certify 15 32203 2 [2, 3, 3, 1789]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1789
  · decide

theorem prime_32531 : Nat.Prime 32531 := by
  apply certify 15 32531 2 [2, 5, 3253]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_3253
  · decide

theorem prime_32561 : Nat.Prime 32561 := by
  apply certify 15 32561 6 [2, 2, 2, 2, 5, 11, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_37
  · decide

theorem prime_32563 : Nat.Prime 32563 := by
  apply certify 15 32563 2 [2, 3, 3, 3, 3, 3, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_67
  · decide

theorem prime_32647 : Nat.Prime 32647 := by
  apply certify 15 32647 3 [2, 3, 5441]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5441
  · decide

theorem prime_32653 : Nat.Prime 32653 := by
  apply certify 15 32653 2 [2, 2, 3, 3, 907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_907
  · decide

theorem prime_32749 : Nat.Prime 32749 := by
  apply certify 15 32749 2 [2, 2, 3, 2729]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2729
  · decide

theorem prime_32869 : Nat.Prime 32869 := by
  apply certify 16 32869 6 [2, 2, 3, 3, 11, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_83
  · decide

theorem prime_33013 : Nat.Prime 33013 := by
  apply certify 16 33013 5 [2, 2, 3, 3, 7, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_131
  · decide

theorem prime_33053 : Nat.Prime 33053 := by
  apply certify 16 33053 2 [2, 2, 8263]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_8263
  · decide

theorem prime_33119 : Nat.Prime 33119 := by
  apply certify 16 33119 7 [2, 29, 571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_571
  · decide

theorem prime_33161 : Nat.Prime 33161 := by
  apply certify 16 33161 3 [2, 2, 2, 5, 829]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_829
  · decide

theorem prime_33347 : Nat.Prime 33347 := by
  apply certify 16 33347 2 [2, 16673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_16673
  · decide

theorem prime_33377 : Nat.Prime 33377 := by
  apply certify 16 33377 5 [2, 2, 2, 2, 2, 7, 149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_149
  · decide

theorem prime_33533 : Nat.Prime 33533 := by
  apply certify 16 33533 2 [2, 2, 83, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_83
    · exact prime_101
  · decide

theorem prime_33577 : Nat.Prime 33577 := by
  apply certify 16 33577 5 [2, 2, 2, 3, 1399]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1399
  · decide

theorem prime_33581 : Nat.Prime 33581 := by
  apply certify 16 33581 2 [2, 2, 5, 23, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_23
    · exact prime_73
  · decide

theorem prime_33601 : Nat.Prime 33601 := by
  apply certify 16 33601 29 [2, 2, 2, 2, 2, 2, 3, 5, 5, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
  · decide

theorem prime_33637 : Nat.Prime 33637 := by
  apply certify 16 33637 2 [2, 2, 3, 2803]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2803
  · decide

theorem prime_33703 : Nat.Prime 33703 := by
  apply certify 16 33703 5 [2, 3, 41, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_137
  · decide

theorem prime_33773 : Nat.Prime 33773 := by
  apply certify 16 33773 2 [2, 2, 8443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_8443
  · decide

theorem prime_33791 : Nat.Prime 33791 := by
  apply certify 16 33791 7 [2, 5, 31, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_109
  · decide

theorem prime_33829 : Nat.Prime 33829 := by
  apply certify 16 33829 2 [2, 2, 3, 2819]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2819
  · decide

theorem prime_33871 : Nat.Prime 33871 := by
  apply certify 16 33871 15 [2, 3, 5, 1129]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1129
  · decide

theorem prime_33931 : Nat.Prime 33931 := by
  apply certify 16 33931 2 [2, 3, 3, 5, 13, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_29
  · decide

theorem prime_34061 : Nat.Prime 34061 := by
  apply certify 16 34061 2 [2, 2, 5, 13, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_131
  · decide

theorem prime_34159 : Nat.Prime 34159 := by
  apply certify 16 34159 3 [2, 3, 5693]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5693
  · decide

theorem prime_34283 : Nat.Prime 34283 := by
  apply certify 16 34283 2 [2, 61, 281]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_61
    · exact prime_281
  · decide

theorem prime_34301 : Nat.Prime 34301 := by
  apply certify 16 34301 3 [2, 2, 5, 5, 7, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
  · decide

theorem prime_34327 : Nat.Prime 34327 := by
  apply certify 16 34327 5 [2, 3, 3, 1907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1907
  · decide

theorem prime_34519 : Nat.Prime 34519 := by
  apply certify 16 34519 3 [2, 3, 11, 523]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_523
  · decide

theorem prime_34679 : Nat.Prime 34679 := by
  apply certify 16 34679 7 [2, 7, 2477]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_2477
  · decide

theorem prime_34739 : Nat.Prime 34739 := by
  apply certify 16 34739 6 [2, 11, 1579]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_1579
  · decide

theorem prime_34747 : Nat.Prime 34747 := by
  apply certify 16 34747 2 [2, 3, 5791]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5791
  · decide

theorem prime_34963 : Nat.Prime 34963 := by
  apply certify 16 34963 2 [2, 3, 5827]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5827
  · decide

theorem prime_35069 : Nat.Prime 35069 := by
  apply certify 16 35069 2 [2, 2, 11, 797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_797
  · decide

theorem prime_35081 : Nat.Prime 35081 := by
  apply certify 16 35081 3 [2, 2, 2, 5, 877]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_877
  · decide

theorem prime_35141 : Nat.Prime 35141 := by
  apply certify 16 35141 2 [2, 2, 5, 7, 251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_251
  · decide

theorem prime_35267 : Nat.Prime 35267 := by
  apply certify 16 35267 2 [2, 7, 11, 229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_229
  · decide

theorem prime_35363 : Nat.Prime 35363 := by
  apply certify 16 35363 2 [2, 17681]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_17681
  · decide

theorem prime_35521 : Nat.Prime 35521 := by
  apply certify 16 35521 7 [2, 2, 2, 2, 2, 2, 3, 5, 37]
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
    · exact prime_5
    · exact prime_37
  · decide

theorem prime_35677 : Nat.Prime 35677 := by
  apply certify 16 35677 2 [2, 2, 3, 3, 991]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_991
  · decide

theorem prime_35731 : Nat.Prime 35731 := by
  apply certify 16 35731 2 [2, 3, 3, 5, 397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_397
  · decide

theorem prime_35771 : Nat.Prime 35771 := by
  apply certify 16 35771 6 [2, 5, 7, 7, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_73
  · decide

theorem prime_35899 : Nat.Prime 35899 := by
  apply certify 16 35899 2 [2, 3, 31, 193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_193
  · decide

theorem prime_36109 : Nat.Prime 36109 := by
  apply certify 16 36109 2 [2, 2, 3, 3, 17, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_59
  · decide

theorem prime_36191 : Nat.Prime 36191 := by
  apply certify 16 36191 7 [2, 5, 7, 11, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_47
  · decide

theorem prime_36217 : Nat.Prime 36217 := by
  apply certify 16 36217 19 [2, 2, 2, 3, 3, 503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_503
  · decide

theorem prime_36263 : Nat.Prime 36263 := by
  apply certify 16 36263 5 [2, 18131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_18131
  · decide

theorem prime_36277 : Nat.Prime 36277 := by
  apply certify 16 36277 2 [2, 2, 3, 3023]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3023
  · decide

theorem prime_36383 : Nat.Prime 36383 := by
  apply certify 16 36383 5 [2, 18191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_18191
  · decide

theorem prime_36529 : Nat.Prime 36529 := by
  apply certify 16 36529 7 [2, 2, 2, 2, 3, 761]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_761
  · decide

theorem prime_36739 : Nat.Prime 36739 := by
  apply certify 16 36739 2 [2, 3, 3, 13, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_157
  · decide

theorem prime_36791 : Nat.Prime 36791 := by
  apply certify 16 36791 17 [2, 5, 13, 283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_283
  · decide

theorem prime_36793 : Nat.Prime 36793 := by
  apply certify 16 36793 15 [2, 2, 2, 3, 3, 7, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_73
  · decide

theorem prime_36821 : Nat.Prime 36821 := by
  apply certify 16 36821 2 [2, 2, 5, 7, 263]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_263
  · decide

theorem prime_36929 : Nat.Prime 36929 := by
  apply certify 16 36929 3 [2, 2, 2, 2, 2, 2, 577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_577
  · decide

theorem prime_36997 : Nat.Prime 36997 := by
  apply certify 16 36997 2 [2, 2, 3, 3083]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3083
  · decide

theorem prime_37171 : Nat.Prime 37171 := by
  apply certify 16 37171 3 [2, 3, 3, 5, 7, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_59
  · decide

theorem prime_37243 : Nat.Prime 37243 := by
  apply certify 16 37243 2 [2, 3, 3, 2069]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_2069
  · decide

theorem prime_37337 : Nat.Prime 37337 := by
  apply certify 16 37337 3 [2, 2, 2, 13, 359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_359
  · decide

theorem prime_37339 : Nat.Prime 37339 := by
  apply certify 16 37339 3 [2, 3, 7, 7, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_127
  · decide

theorem prime_37483 : Nat.Prime 37483 := by
  apply certify 16 37483 2 [2, 3, 6247]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_6247
  · decide

theorem prime_37489 : Nat.Prime 37489 := by
  apply certify 16 37489 19 [2, 2, 2, 2, 3, 11, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_71
  · decide

theorem prime_37567 : Nat.Prime 37567 := by
  apply certify 16 37567 3 [2, 3, 3, 2087]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_2087
  · decide

theorem prime_37811 : Nat.Prime 37811 := by
  apply certify 16 37811 6 [2, 5, 19, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_199
  · decide

theorem prime_37997 : Nat.Prime 37997 := by
  apply certify 16 37997 2 [2, 2, 7, 23, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_23
    · exact prime_59
  · decide

theorem prime_38069 : Nat.Prime 38069 := by
  apply certify 16 38069 2 [2, 2, 31, 307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_307
  · decide

theorem prime_38177 : Nat.Prime 38177 := by
  apply certify 16 38177 3 [2, 2, 2, 2, 2, 1193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1193
  · decide

theorem prime_38231 : Nat.Prime 38231 := by
  apply certify 16 38231 13 [2, 5, 3823]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_3823
  · decide

theorem prime_38327 : Nat.Prime 38327 := by
  apply certify 16 38327 5 [2, 19163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_19163
  · decide

theorem prime_38351 : Nat.Prime 38351 := by
  apply certify 16 38351 11 [2, 5, 5, 13, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_59
  · decide

theorem prime_38393 : Nat.Prime 38393 := by
  apply certify 16 38393 3 [2, 2, 2, 4799]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_4799
  · decide

theorem prime_38567 : Nat.Prime 38567 := by
  apply certify 16 38567 5 [2, 11, 1753]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_1753
  · decide

theorem prime_38639 : Nat.Prime 38639 := by
  apply certify 16 38639 29 [2, 19319]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_19319
  · decide

theorem prime_38653 : Nat.Prime 38653 := by
  apply certify 16 38653 2 [2, 2, 3, 3221]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3221
  · decide

theorem prime_38711 : Nat.Prime 38711 := by
  apply certify 16 38711 7 [2, 5, 7, 7, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_79
  · decide

theorem prime_38713 : Nat.Prime 38713 := by
  apply certify 16 38713 5 [2, 2, 2, 3, 1613]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1613
  · decide

theorem prime_38851 : Nat.Prime 38851 := by
  apply certify 16 38851 3 [2, 3, 5, 5, 7, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_37
  · decide

theorem prime_39107 : Nat.Prime 39107 := by
  apply certify 16 39107 2 [2, 19553]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_19553
  · decide

theorem prime_39119 : Nat.Prime 39119 := by
  apply certify 16 39119 11 [2, 19559]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_19559
  · decide

theorem prime_39157 : Nat.Prime 39157 := by
  apply certify 16 39157 6 [2, 2, 3, 13, 251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_251
  · decide

theorem prime_39241 : Nat.Prime 39241 := by
  apply certify 16 39241 7 [2, 2, 2, 3, 3, 5, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_109
  · decide

theorem prime_39301 : Nat.Prime 39301 := by
  apply certify 16 39301 7 [2, 2, 3, 5, 5, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_131
  · decide

theorem prime_39373 : Nat.Prime 39373 := by
  apply certify 16 39373 22 [2, 2, 3, 17, 193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_193
  · decide

theorem prime_39383 : Nat.Prime 39383 := by
  apply certify 16 39383 5 [2, 7, 29, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_29
    · exact prime_97
  · decide

theorem prime_39443 : Nat.Prime 39443 := by
  apply certify 16 39443 2 [2, 13, 37, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_37
    · exact prime_41
  · decide

theorem prime_39499 : Nat.Prime 39499 := by
  apply certify 16 39499 2 [2, 3, 29, 227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_227
  · decide

theorem prime_39511 : Nat.Prime 39511 := by
  apply certify 16 39511 3 [2, 3, 3, 5, 439]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_439
  · decide

theorem prime_39551 : Nat.Prime 39551 := by
  apply certify 16 39551 7 [2, 5, 5, 7, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_113
  · decide

theorem prime_39569 : Nat.Prime 39569 := by
  apply certify 16 39569 3 [2, 2, 2, 2, 2473]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2473
  · decide

theorem prime_39679 : Nat.Prime 39679 := by
  apply certify 16 39679 6 [2, 3, 17, 389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_389
  · decide

theorem prime_39703 : Nat.Prime 39703 := by
  apply certify 16 39703 5 [2, 3, 13, 509]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_509
  · decide

theorem prime_39709 : Nat.Prime 39709 := by
  apply certify 16 39709 6 [2, 2, 3, 3, 1103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1103
  · decide

theorem prime_39733 : Nat.Prime 39733 := by
  apply certify 16 39733 2 [2, 2, 3, 7, 11, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_43
  · decide

theorem prime_39937 : Nat.Prime 39937 := by
  apply certify 16 39937 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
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
    · exact prime_13
  · decide

theorem prime_39989 : Nat.Prime 39989 := by
  apply certify 16 39989 2 [2, 2, 13, 769]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_769
  · decide

theorem prime_40013 : Nat.Prime 40013 := by
  apply certify 16 40013 2 [2, 2, 7, 1429]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_1429
  · decide

theorem prime_40099 : Nat.Prime 40099 := by
  apply certify 16 40099 3 [2, 3, 41, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_163
  · decide

theorem prime_40169 : Nat.Prime 40169 := by
  apply certify 16 40169 3 [2, 2, 2, 5021]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5021
  · decide

theorem prime_40423 : Nat.Prime 40423 := by
  apply certify 16 40423 3 [2, 3, 6737]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_6737
  · decide

theorem prime_40583 : Nat.Prime 40583 := by
  apply certify 16 40583 5 [2, 103, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_197
  · decide

theorem prime_40609 : Nat.Prime 40609 := by
  apply certify 16 40609 22 [2, 2, 2, 2, 2, 3, 3, 3, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_47
  · decide

theorem prime_40751 : Nat.Prime 40751 := by
  apply certify 16 40751 14 [2, 5, 5, 5, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_163
  · decide

theorem prime_40759 : Nat.Prime 40759 := by
  apply certify 16 40759 3 [2, 3, 6793]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_6793
  · decide

theorem prime_40813 : Nat.Prime 40813 := by
  apply certify 16 40813 2 [2, 2, 3, 19, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_179
  · decide

theorem prime_40939 : Nat.Prime 40939 := by
  apply certify 16 40939 2 [2, 3, 6823]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_6823
  · decide

theorem prime_41023 : Nat.Prime 41023 := by
  apply certify 16 41023 5 [2, 3, 3, 43, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_43
    · exact prime_53
  · decide

theorem prime_41057 : Nat.Prime 41057 := by
  apply certify 16 41057 3 [2, 2, 2, 2, 2, 1283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1283
  · decide

theorem prime_41143 : Nat.Prime 41143 := by
  apply certify 16 41143 3 [2, 3, 6857]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_6857
  · decide

theorem prime_41183 : Nat.Prime 41183 := by
  apply certify 16 41183 5 [2, 59, 349]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_349
  · decide

theorem prime_41281 : Nat.Prime 41281 := by
  apply certify 16 41281 17 [2, 2, 2, 2, 2, 2, 3, 5, 43]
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
    · exact prime_5
    · exact prime_43
  · decide

theorem prime_41387 : Nat.Prime 41387 := by
  apply certify 16 41387 2 [2, 20693]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_20693
  · decide

theorem prime_41389 : Nat.Prime 41389 := by
  apply certify 16 41389 6 [2, 2, 3, 3449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3449
  · decide

theorem prime_41893 : Nat.Prime 41893 := by
  apply certify 16 41893 2 [2, 2, 3, 3491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3491
  · decide

theorem prime_41969 : Nat.Prime 41969 := by
  apply certify 16 41969 3 [2, 2, 2, 2, 43, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_43
    · exact prime_61
  · decide

theorem prime_42181 : Nat.Prime 42181 := by
  apply certify 16 42181 10 [2, 2, 3, 5, 19, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_37
  · decide

theorem prime_42187 : Nat.Prime 42187 := by
  apply certify 16 42187 13 [2, 3, 79, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_89
  · decide

theorem prime_42193 : Nat.Prime 42193 := by
  apply certify 16 42193 15 [2, 2, 2, 2, 3, 3, 293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_293
  · decide

theorem prime_42407 : Nat.Prime 42407 := by
  apply certify 16 42407 5 [2, 7, 13, 233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_233
  · decide

theorem prime_42433 : Nat.Prime 42433 := by
  apply certify 16 42433 10 [2, 2, 2, 2, 2, 2, 3, 13, 17]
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
    · exact prime_13
    · exact prime_17
  · decide

theorem prime_42491 : Nat.Prime 42491 := by
  apply certify 16 42491 2 [2, 5, 7, 607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_607
  · decide

theorem prime_42677 : Nat.Prime 42677 := by
  apply certify 16 42677 2 [2, 2, 47, 227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_47
    · exact prime_227
  · decide

theorem prime_42703 : Nat.Prime 42703 := by
  apply certify 16 42703 5 [2, 3, 11, 647]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_647
  · decide

theorem prime_42863 : Nat.Prime 42863 := by
  apply certify 16 42863 5 [2, 29, 739]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_739
  · decide

theorem prime_42899 : Nat.Prime 42899 := by
  apply certify 16 42899 2 [2, 89, 241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_89
    · exact prime_241
  · decide

theorem prime_43117 : Nat.Prime 43117 := by
  apply certify 16 43117 2 [2, 2, 3, 3593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3593
  · decide

theorem prime_43487 : Nat.Prime 43487 := by
  apply certify 16 43487 5 [2, 17, 1279]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_1279
  · decide

theorem prime_43609 : Nat.Prime 43609 := by
  apply certify 16 43609 14 [2, 2, 2, 3, 23, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_79
  · decide

theorem prime_43717 : Nat.Prime 43717 := by
  apply certify 16 43717 5 [2, 2, 3, 3643]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3643
  · decide

theorem prime_43721 : Nat.Prime 43721 := by
  apply certify 16 43721 3 [2, 2, 2, 5, 1093]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_1093
  · decide

theorem prime_43759 : Nat.Prime 43759 := by
  apply certify 16 43759 3 [2, 3, 3, 11, 13, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_17
  · decide

theorem prime_43781 : Nat.Prime 43781 := by
  apply certify 16 43781 2 [2, 2, 5, 11, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_199
  · decide

theorem prime_43801 : Nat.Prime 43801 := by
  apply certify 16 43801 31 [2, 2, 2, 3, 5, 5, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_73
  · decide

theorem prime_43867 : Nat.Prime 43867 := by
  apply certify 16 43867 3 [2, 3, 3, 2437]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_2437
  · decide

theorem prime_43973 : Nat.Prime 43973 := by
  apply certify 16 43973 2 [2, 2, 10993]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_10993
  · decide

theorem prime_43987 : Nat.Prime 43987 := by
  apply certify 16 43987 2 [2, 3, 7331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7331
  · decide

theorem prime_43991 : Nat.Prime 43991 := by
  apply certify 16 43991 17 [2, 5, 53, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_53
    · exact prime_83
  · decide

theorem prime_44027 : Nat.Prime 44027 := by
  apply certify 16 44027 2 [2, 22013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_22013
  · decide

theorem prime_44053 : Nat.Prime 44053 := by
  apply certify 16 44053 2 [2, 2, 3, 3671]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3671
  · decide

theorem prime_44203 : Nat.Prime 44203 := by
  apply certify 16 44203 5 [2, 3, 53, 139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_53
    · exact prime_139
  · decide

theorem prime_44221 : Nat.Prime 44221 := by
  apply certify 16 44221 2 [2, 2, 3, 5, 11, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_67
  · decide

theorem prime_44449 : Nat.Prime 44449 := by
  apply certify 16 44449 13 [2, 2, 2, 2, 2, 3, 463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_463
  · decide

theorem prime_44507 : Nat.Prime 44507 := by
  apply certify 16 44507 2 [2, 7, 11, 17, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_17
  · decide

theorem prime_44533 : Nat.Prime 44533 := by
  apply certify 16 44533 2 [2, 2, 3, 3, 1237]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1237
  · decide

theorem prime_44537 : Nat.Prime 44537 := by
  apply certify 16 44537 3 [2, 2, 2, 19, 293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_293
  · decide

theorem prime_44687 : Nat.Prime 44687 := by
  apply certify 16 44687 5 [2, 22343]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_22343
  · decide

theorem prime_44887 : Nat.Prime 44887 := by
  apply certify 16 44887 5 [2, 3, 7481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7481
  · decide

theorem prime_45053 : Nat.Prime 45053 := by
  apply certify 16 45053 2 [2, 2, 7, 1609]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_1609
  · decide

theorem prime_45119 : Nat.Prime 45119 := by
  apply certify 16 45119 7 [2, 17, 1327]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_1327
  · decide

theorem prime_45127 : Nat.Prime 45127 := by
  apply certify 16 45127 12 [2, 3, 3, 23, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_23
    · exact prime_109
  · decide

theorem prime_45317 : Nat.Prime 45317 := by
  apply certify 16 45317 2 [2, 2, 11329]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11329
  · decide

theorem prime_45557 : Nat.Prime 45557 := by
  apply certify 16 45557 3 [2, 2, 7, 1627]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_1627
  · decide

theorem prime_45757 : Nat.Prime 45757 := by
  apply certify 16 45757 2 [2, 2, 3, 3, 31, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_31
    · exact prime_41
  · decide

theorem prime_45823 : Nat.Prime 45823 := by
  apply certify 16 45823 3 [2, 3, 7, 1091]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1091
  · decide

theorem prime_45863 : Nat.Prime 45863 := by
  apply certify 16 45863 10 [2, 23, 997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_997
  · decide

theorem prime_45949 : Nat.Prime 45949 := by
  apply certify 16 45949 2 [2, 2, 3, 7, 547]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_547
  · decide

theorem prime_45959 : Nat.Prime 45959 := by
  apply certify 16 45959 7 [2, 11, 2089]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_2089
  · decide

theorem prime_45979 : Nat.Prime 45979 := by
  apply certify 16 45979 2 [2, 3, 79, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_97
  · decide

theorem prime_46181 : Nat.Prime 46181 := by
  apply certify 16 46181 2 [2, 2, 5, 2309]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_2309
  · decide

theorem prime_46199 : Nat.Prime 46199 := by
  apply certify 16 46199 17 [2, 23099]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_23099
  · decide

theorem prime_46237 : Nat.Prime 46237 := by
  apply certify 16 46237 2 [2, 2, 3, 3853]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3853
  · decide

theorem prime_46457 : Nat.Prime 46457 := by
  apply certify 16 46457 3 [2, 2, 2, 5807]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5807
  · decide

theorem prime_46523 : Nat.Prime 46523 := by
  apply certify 16 46523 5 [2, 7, 3323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_3323
  · decide

theorem prime_46633 : Nat.Prime 46633 := by
  apply certify 16 46633 5 [2, 2, 2, 3, 29, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_67
  · decide

theorem prime_46819 : Nat.Prime 46819 := by
  apply certify 16 46819 2 [2, 3, 3, 3, 3, 17, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_17
  · decide

theorem prime_46867 : Nat.Prime 46867 := by
  apply certify 16 46867 2 [2, 3, 73, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_73
    · exact prime_107
  · decide

theorem prime_47017 : Nat.Prime 47017 := by
  apply certify 16 47017 7 [2, 2, 2, 3, 3, 653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_653
  · decide

theorem prime_47059 : Nat.Prime 47059 := by
  apply certify 16 47059 2 [2, 3, 11, 23, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_23
    · exact prime_31
  · decide

theorem prime_47147 : Nat.Prime 47147 := by
  apply certify 16 47147 2 [2, 11, 2143]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_2143
  · decide

theorem prime_47189 : Nat.Prime 47189 := by
  apply certify 16 47189 2 [2, 2, 47, 251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_47
    · exact prime_251
  · decide

theorem prime_47339 : Nat.Prime 47339 := by
  apply certify 16 47339 2 [2, 23669]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_23669
  · decide

theorem prime_47351 : Nat.Prime 47351 := by
  apply certify 16 47351 13 [2, 5, 5, 947]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_947
  · decide

theorem prime_47501 : Nat.Prime 47501 := by
  apply certify 16 47501 3 [2, 2, 5, 5, 5, 5, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_19
  · decide

theorem prime_47569 : Nat.Prime 47569 := by
  apply certify 16 47569 17 [2, 2, 2, 2, 3, 991]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_991
  · decide

theorem prime_47609 : Nat.Prime 47609 := by
  apply certify 16 47609 6 [2, 2, 2, 11, 541]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_541
  · decide

theorem prime_47911 : Nat.Prime 47911 := by
  apply certify 16 47911 3 [2, 3, 5, 1597]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1597
  · decide

theorem prime_47939 : Nat.Prime 47939 := by
  apply certify 16 47939 2 [2, 11, 2179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_2179
  · decide

theorem prime_48049 : Nat.Prime 48049 := by
  apply certify 16 48049 17 [2, 2, 2, 2, 3, 7, 11, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_13
  · decide

theorem prime_48193 : Nat.Prime 48193 := by
  apply certify 16 48193 7 [2, 2, 2, 2, 2, 2, 3, 251]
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
    · exact prime_251
  · decide

theorem prime_48299 : Nat.Prime 48299 := by
  apply certify 16 48299 2 [2, 19, 31, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_31
    · exact prime_41
  · decide

theorem prime_48337 : Nat.Prime 48337 := by
  apply certify 16 48337 10 [2, 2, 2, 2, 3, 19, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_53
  · decide

theorem prime_48353 : Nat.Prime 48353 := by
  apply certify 16 48353 3 [2, 2, 2, 2, 2, 1511]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1511
  · decide

theorem prime_48397 : Nat.Prime 48397 := by
  apply certify 16 48397 5 [2, 2, 3, 37, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_109
  · decide

theorem prime_48437 : Nat.Prime 48437 := by
  apply certify 16 48437 2 [2, 2, 12109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_12109
  · decide

theorem prime_48593 : Nat.Prime 48593 := by
  apply certify 16 48593 3 [2, 2, 2, 2, 3037]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3037
  · decide

theorem prime_49009 : Nat.Prime 49009 := by
  apply certify 16 49009 19 [2, 2, 2, 2, 3, 1021]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1021
  · decide

theorem prime_49033 : Nat.Prime 49033 := by
  apply certify 16 49033 10 [2, 2, 2, 3, 3, 3, 227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_227
  · decide

theorem prime_49081 : Nat.Prime 49081 := by
  apply certify 16 49081 11 [2, 2, 2, 3, 5, 409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_409
  · decide

theorem prime_49139 : Nat.Prime 49139 := by
  apply certify 16 49139 2 [2, 79, 311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_79
    · exact prime_311
  · decide

theorem prime_49279 : Nat.Prime 49279 := by
  apply certify 16 49279 3 [2, 3, 43, 191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_191
  · decide

theorem prime_49477 : Nat.Prime 49477 := by
  apply certify 16 49477 11 [2, 2, 3, 7, 19, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_31
  · decide

theorem prime_49757 : Nat.Prime 49757 := by
  apply certify 16 49757 2 [2, 2, 7, 1777]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_1777
  · decide

theorem prime_49823 : Nat.Prime 49823 := by
  apply certify 16 49823 5 [2, 29, 859]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_859
  · decide

theorem prime_49843 : Nat.Prime 49843 := by
  apply certify 16 49843 2 [2, 3, 3, 3, 13, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_71
  · decide

theorem prime_49919 : Nat.Prime 49919 := by
  apply certify 16 49919 7 [2, 11, 2269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_2269
  · decide

theorem prime_49937 : Nat.Prime 49937 := by
  apply certify 16 49937 3 [2, 2, 2, 2, 3121]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3121
  · decide

theorem prime_50021 : Nat.Prime 50021 := by
  apply certify 16 50021 2 [2, 2, 5, 41, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_41
    · exact prime_61
  · decide

theorem prime_50159 : Nat.Prime 50159 := by
  apply certify 16 50159 7 [2, 31, 809]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_809
  · decide

theorem prime_50341 : Nat.Prime 50341 := by
  apply certify 16 50341 2 [2, 2, 3, 5, 839]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_839
  · decide

theorem prime_50503 : Nat.Prime 50503 := by
  apply certify 16 50503 5 [2, 3, 19, 443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_443
  · decide

theorem prime_50707 : Nat.Prime 50707 := by
  apply certify 16 50707 3 [2, 3, 3, 3, 3, 313]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_313
  · decide

theorem prime_50723 : Nat.Prime 50723 := by
  apply certify 16 50723 2 [2, 7, 3623]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_3623
  · decide

theorem prime_50767 : Nat.Prime 50767 := by
  apply certify 16 50767 5 [2, 3, 8461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_8461
  · decide

theorem prime_50789 : Nat.Prime 50789 := by
  apply certify 16 50789 2 [2, 2, 12697]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_12697
  · decide

theorem prime_50971 : Nat.Prime 50971 := by
  apply certify 16 50971 2 [2, 3, 5, 1699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1699
  · decide

theorem prime_51551 : Nat.Prime 51551 := by
  apply certify 16 51551 11 [2, 5, 5, 1031]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_1031
  · decide

theorem prime_51613 : Nat.Prime 51613 := by
  apply certify 16 51613 2 [2, 2, 3, 11, 17, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_17
    · exact prime_23
  · decide

theorem prime_51869 : Nat.Prime 51869 := by
  apply certify 16 51869 2 [2, 2, 12967]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_12967
  · decide

theorem prime_52163 : Nat.Prime 52163 := by
  apply certify 16 52163 2 [2, 11, 2371]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_2371
  · decide

theorem prime_52291 : Nat.Prime 52291 := by
  apply certify 16 52291 7 [2, 3, 3, 5, 7, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_83
  · decide

theorem prime_52369 : Nat.Prime 52369 := by
  apply certify 16 52369 13 [2, 2, 2, 2, 3, 1091]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1091
  · decide

theorem prime_52457 : Nat.Prime 52457 := by
  apply certify 16 52457 3 [2, 2, 2, 79, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_79
    · exact prime_83
  · decide

theorem prime_52541 : Nat.Prime 52541 := by
  apply certify 16 52541 2 [2, 2, 5, 37, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_37
    · exact prime_71
  · decide

theorem prime_52571 : Nat.Prime 52571 := by
  apply certify 16 52571 2 [2, 5, 7, 751]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_751
  · decide

theorem prime_52639 : Nat.Prime 52639 := by
  apply certify 16 52639 3 [2, 3, 31, 283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_283
  · decide

theorem prime_52711 : Nat.Prime 52711 := by
  apply certify 16 52711 23 [2, 3, 5, 7, 251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_251
  · decide

theorem prime_52901 : Nat.Prime 52901 := by
  apply certify 16 52901 3 [2, 2, 5, 5, 23, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_23
    · exact prime_23
  · decide

theorem prime_53093 : Nat.Prime 53093 := by
  apply certify 16 53093 2 [2, 2, 13, 1021]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_1021
  · decide

theorem prime_53401 : Nat.Prime 53401 := by
  apply certify 16 53401 7 [2, 2, 2, 3, 5, 5, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_89
  · decide

theorem prime_53453 : Nat.Prime 53453 := by
  apply certify 16 53453 2 [2, 2, 7, 23, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_23
    · exact prime_83
  · decide

theorem prime_53527 : Nat.Prime 53527 := by
  apply certify 16 53527 3 [2, 3, 11, 811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_811
  · decide

theorem prime_53609 : Nat.Prime 53609 := by
  apply certify 16 53609 3 [2, 2, 2, 6701]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_6701
  · decide

theorem prime_53617 : Nat.Prime 53617 := by
  apply certify 16 53617 5 [2, 2, 2, 2, 3, 1117]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1117
  · decide

theorem prime_53881 : Nat.Prime 53881 := by
  apply certify 16 53881 31 [2, 2, 2, 3, 5, 449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_449
  · decide

theorem prime_54167 : Nat.Prime 54167 := by
  apply certify 16 54167 5 [2, 7, 53, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_53
    · exact prime_73
  · decide

theorem prime_54277 : Nat.Prime 54277 := by
  apply certify 16 54277 5 [2, 2, 3, 4523]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_4523
  · decide

theorem prime_54421 : Nat.Prime 54421 := by
  apply certify 16 54421 2 [2, 2, 3, 5, 907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_907
  · decide

theorem prime_54547 : Nat.Prime 54547 := by
  apply certify 16 54547 3 [2, 3, 9091]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_9091
  · decide

theorem prime_54559 : Nat.Prime 54559 := by
  apply certify 16 54559 3 [2, 3, 3, 7, 433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_433
  · decide

theorem prime_54581 : Nat.Prime 54581 := by
  apply certify 16 54581 10 [2, 2, 5, 2729]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_2729
  · decide

theorem prime_54631 : Nat.Prime 54631 := by
  apply certify 16 54631 6 [2, 3, 3, 5, 607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_607
  · decide

theorem prime_54979 : Nat.Prime 54979 := by
  apply certify 16 54979 3 [2, 3, 7, 7, 11, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_17
  · decide

theorem prime_55313 : Nat.Prime 55313 := by
  apply certify 16 55313 3 [2, 2, 2, 2, 3457]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3457
  · decide

theorem prime_55817 : Nat.Prime 55817 := by
  apply certify 16 55817 3 [2, 2, 2, 6977]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_6977
  · decide

theorem prime_55901 : Nat.Prime 55901 := by
  apply certify 16 55901 2 [2, 2, 5, 5, 13, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_43
  · decide

theorem prime_56453 : Nat.Prime 56453 := by
  apply certify 16 56453 2 [2, 2, 11, 1283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_1283
  · decide

theorem prime_56477 : Nat.Prime 56477 := by
  apply certify 16 56477 2 [2, 2, 7, 2017]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_2017
  · decide

theorem prime_56503 : Nat.Prime 56503 := by
  apply certify 16 56503 3 [2, 3, 3, 43, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_43
    · exact prime_73
  · decide

theorem prime_56531 : Nat.Prime 56531 := by
  apply certify 16 56531 2 [2, 5, 5653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5653
  · decide

theorem prime_56663 : Nat.Prime 56663 := by
  apply certify 16 56663 5 [2, 41, 691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_691
  · decide

theorem prime_56687 : Nat.Prime 56687 := by
  apply certify 16 56687 5 [2, 7, 4049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_4049
  · decide

theorem prime_56731 : Nat.Prime 56731 := by
  apply certify 16 56731 2 [2, 3, 5, 31, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_31
    · exact prime_61
  · decide

theorem prime_56737 : Nat.Prime 56737 := by
  apply certify 16 56737 10 [2, 2, 2, 2, 2, 3, 3, 197]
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
    · exact prime_197
  · decide

theorem prime_56783 : Nat.Prime 56783 := by
  apply certify 16 56783 5 [2, 11, 29, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_29
    · exact prime_89
  · decide

theorem prime_56821 : Nat.Prime 56821 := by
  apply certify 16 56821 6 [2, 2, 3, 5, 947]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_947
  · decide

theorem prime_56891 : Nat.Prime 56891 := by
  apply certify 16 56891 2 [2, 5, 5689]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5689
  · decide

theorem prime_57413 : Nat.Prime 57413 := by
  apply certify 16 57413 2 [2, 2, 31, 463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_463
  · decide

theorem prime_57557 : Nat.Prime 57557 := by
  apply certify 16 57557 2 [2, 2, 14389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_14389
  · decide

theorem prime_57593 : Nat.Prime 57593 := by
  apply certify 16 57593 3 [2, 2, 2, 23, 313]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_313
  · decide

theorem prime_57641 : Nat.Prime 57641 := by
  apply certify 16 57641 3 [2, 2, 2, 5, 11, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_131
  · decide

theorem prime_57653 : Nat.Prime 57653 := by
  apply certify 16 57653 2 [2, 2, 7, 29, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_29
    · exact prime_71
  · decide

theorem prime_57923 : Nat.Prime 57923 := by
  apply certify 16 57923 2 [2, 28961]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_28961
  · decide

theorem prime_58217 : Nat.Prime 58217 := by
  apply certify 16 58217 3 [2, 2, 2, 19, 383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_383
  · decide

theorem prime_58451 : Nat.Prime 58451 := by
  apply certify 16 58451 10 [2, 5, 5, 7, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_167
  · decide

theorem prime_59023 : Nat.Prime 59023 := by
  apply certify 16 59023 5 [2, 3, 3, 3, 1093]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_1093
  · decide

theorem prime_59083 : Nat.Prime 59083 := by
  apply certify 16 59083 2 [2, 3, 43, 229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_229
  · decide

theorem prime_59107 : Nat.Prime 59107 := by
  apply certify 16 59107 2 [2, 3, 9851]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_9851
  · decide

theorem prime_59183 : Nat.Prime 59183 := by
  apply certify 16 59183 5 [2, 127, 233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_127
    · exact prime_233
  · decide

theorem prime_59393 : Nat.Prime 59393 := by
  apply certify 16 59393 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_29
  · decide

theorem prime_59443 : Nat.Prime 59443 := by
  apply certify 16 59443 2 [2, 3, 9907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_9907
  · decide

theorem prime_59581 : Nat.Prime 59581 := by
  apply certify 16 59581 6 [2, 2, 3, 3, 5, 331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_331
  · decide

theorem prime_59971 : Nat.Prime 59971 := by
  apply certify 16 59971 3 [2, 3, 5, 1999]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1999
  · decide

theorem prime_60101 : Nat.Prime 60101 := by
  apply certify 16 60101 3 [2, 2, 5, 5, 601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_601
  · decide

theorem prime_60443 : Nat.Prime 60443 := by
  apply certify 16 60443 2 [2, 47, 643]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_643
  · decide

theorem prime_60449 : Nat.Prime 60449 := by
  apply certify 16 60449 3 [2, 2, 2, 2, 2, 1889]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1889
  · decide

theorem prime_60623 : Nat.Prime 60623 := by
  apply certify 16 60623 5 [2, 17, 1783]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_1783
  · decide

theorem prime_60631 : Nat.Prime 60631 := by
  apply certify 16 60631 6 [2, 3, 5, 43, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_43
    · exact prime_47
  · decide

theorem prime_60859 : Nat.Prime 60859 := by
  apply certify 16 60859 3 [2, 3, 3, 3, 7, 7, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_23
  · decide

theorem prime_60899 : Nat.Prime 60899 := by
  apply certify 16 60899 2 [2, 30449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_30449
  · decide

theorem prime_60923 : Nat.Prime 60923 := by
  apply certify 16 60923 2 [2, 83, 367]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_83
    · exact prime_367
  · decide

theorem prime_61141 : Nat.Prime 61141 := by
  apply certify 16 61141 6 [2, 2, 3, 5, 1019]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1019
  · decide

theorem prime_61153 : Nat.Prime 61153 := by
  apply certify 16 61153 10 [2, 2, 2, 2, 2, 3, 7, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
  · decide

theorem prime_61331 : Nat.Prime 61331 := by
  apply certify 16 61331 2 [2, 5, 6133]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_6133
  · decide

theorem prime_61511 : Nat.Prime 61511 := by
  apply certify 16 61511 7 [2, 5, 6151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_6151
  · decide

theorem prime_61627 : Nat.Prime 61627 := by
  apply certify 16 61627 3 [2, 3, 10271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_10271
  · decide

theorem prime_61637 : Nat.Prime 61637 := by
  apply certify 16 61637 2 [2, 2, 19, 811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_811
  · decide

theorem prime_61751 : Nat.Prime 61751 := by
  apply certify 16 61751 7 [2, 5, 5, 5, 13, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_19
  · decide

theorem prime_62207 : Nat.Prime 62207 := by
  apply certify 16 62207 5 [2, 19, 1637]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_1637
  · decide

theorem prime_62563 : Nat.Prime 62563 := by
  apply certify 16 62563 3 [2, 3, 10427]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_10427
  · decide

theorem prime_62633 : Nat.Prime 62633 := by
  apply certify 16 62633 3 [2, 2, 2, 7829]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7829
  · decide

theorem prime_62969 : Nat.Prime 62969 := by
  apply certify 16 62969 3 [2, 2, 2, 17, 463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_463
  · decide

theorem prime_63197 : Nat.Prime 63197 := by
  apply certify 16 63197 2 [2, 2, 7, 37, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_37
    · exact prime_61
  · decide

theorem prime_63277 : Nat.Prime 63277 := by
  apply certify 16 63277 2 [2, 2, 3, 5273]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5273
  · decide

theorem prime_63353 : Nat.Prime 63353 := by
  apply certify 16 63353 3 [2, 2, 2, 7919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7919
  · decide

theorem prime_63419 : Nat.Prime 63419 := by
  apply certify 16 63419 2 [2, 37, 857]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_857
  · decide

theorem prime_63589 : Nat.Prime 63589 := by
  apply certify 16 63589 2 [2, 2, 3, 7, 757]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_757
  · decide

theorem prime_63727 : Nat.Prime 63727 := by
  apply certify 16 63727 6 [2, 3, 13, 19, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_19
    · exact prime_43
  · decide

theorem prime_63863 : Nat.Prime 63863 := by
  apply certify 16 63863 5 [2, 37, 863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_863
  · decide

theorem prime_64013 : Nat.Prime 64013 := by
  apply certify 16 64013 2 [2, 2, 13, 1231]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_1231
  · decide

theorem prime_64399 : Nat.Prime 64399 := by
  apply certify 16 64399 3 [2, 3, 10733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_10733
  · decide

theorem prime_64483 : Nat.Prime 64483 := by
  apply certify 16 64483 2 [2, 3, 11, 977]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_977
  · decide

theorem prime_64679 : Nat.Prime 64679 := by
  apply certify 16 64679 17 [2, 73, 443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_73
    · exact prime_443
  · decide

theorem prime_64901 : Nat.Prime 64901 := by
  apply certify 16 64901 2 [2, 2, 5, 5, 11, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_59
  · decide

theorem prime_65089 : Nat.Prime 65089 := by
  apply certify 16 65089 7 [2, 2, 2, 2, 2, 2, 3, 3, 113]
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
    · exact prime_113
  · decide

theorem prime_65123 : Nat.Prime 65123 := by
  apply certify 16 65123 2 [2, 32561]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_32561
  · decide

theorem prime_65609 : Nat.Prime 65609 := by
  apply certify 17 65609 3 [2, 2, 2, 59, 139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_59
    · exact prime_139
  · decide

theorem prime_66037 : Nat.Prime 66037 := by
  apply certify 17 66037 2 [2, 2, 3, 5503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5503
  · decide

theorem prime_66041 : Nat.Prime 66041 := by
  apply certify 17 66041 3 [2, 2, 2, 5, 13, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_127
  · decide

theorem prime_66137 : Nat.Prime 66137 := by
  apply certify 17 66137 3 [2, 2, 2, 7, 1181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_1181
  · decide

theorem prime_66169 : Nat.Prime 66169 := by
  apply certify 17 66169 14 [2, 2, 2, 3, 3, 919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_919
  · decide

end OrdowskiPrimes.Supplement
