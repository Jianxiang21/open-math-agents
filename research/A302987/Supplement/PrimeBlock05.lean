import PrimeBlock04

namespace OrdowskiPrimes.Supplement
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_66239 : Nat.Prime 66239 := by
  apply certify 17 66239 17 [2, 33119]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_33119
  · decide

theorem prime_66617 : Nat.Prime 66617 := by
  apply certify 17 66617 3 [2, 2, 2, 11, 757]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_757
  · decide

theorem prime_66943 : Nat.Prime 66943 := by
  apply certify 17 66943 3 [2, 3, 3, 3719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3719
  · decide

theorem prime_67073 : Nat.Prime 67073 := by
  apply certify 17 67073 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 131]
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
    · exact prime_2
    · exact prime_131
  · decide

theorem prime_67157 : Nat.Prime 67157 := by
  apply certify 17 67157 2 [2, 2, 103, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_103
    · exact prime_163
  · decide

theorem prime_67187 : Nat.Prime 67187 := by
  apply certify 17 67187 2 [2, 7, 4799]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_4799
  · decide

theorem prime_67339 : Nat.Prime 67339 := by
  apply certify 17 67339 3 [2, 3, 3, 3, 29, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_29
    · exact prime_43
  · decide

theorem prime_67481 : Nat.Prime 67481 := by
  apply certify 17 67481 3 [2, 2, 2, 5, 7, 241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_241
  · decide

theorem prime_67607 : Nat.Prime 67607 := by
  apply certify 17 67607 5 [2, 7, 11, 439]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_439
  · decide

theorem prime_67631 : Nat.Prime 67631 := by
  apply certify 17 67631 7 [2, 5, 6763]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_6763
  · decide

theorem prime_67987 : Nat.Prime 67987 := by
  apply certify 17 67987 2 [2, 3, 3, 3, 1259]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_1259
  · decide

theorem prime_68147 : Nat.Prime 68147 := by
  apply certify 17 68147 2 [2, 13, 2621]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_2621
  · decide

theorem prime_68437 : Nat.Prime 68437 := by
  apply certify 17 68437 2 [2, 2, 3, 3, 1901]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1901
  · decide

theorem prime_68477 : Nat.Prime 68477 := by
  apply certify 17 68477 2 [2, 2, 17, 19, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_19
    · exact prime_53
  · decide

theorem prime_68501 : Nat.Prime 68501 := by
  apply certify 17 68501 3 [2, 2, 5, 5, 5, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_137
  · decide

theorem prime_68819 : Nat.Prime 68819 := by
  apply certify 17 68819 2 [2, 19, 1811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_1811
  · decide

theorem prime_68821 : Nat.Prime 68821 := by
  apply certify 17 68821 14 [2, 2, 3, 5, 31, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_31
    · exact prime_37
  · decide

theorem prime_68903 : Nat.Prime 68903 := by
  apply certify 17 68903 5 [2, 47, 733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_733
  · decide

theorem prime_69109 : Nat.Prime 69109 := by
  apply certify 17 69109 2 [2, 2, 3, 13, 443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_443
  · decide

theorem prime_69191 : Nat.Prime 69191 := by
  apply certify 17 69191 11 [2, 5, 11, 17, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_17
    · exact prime_37
  · decide

theorem prime_69379 : Nat.Prime 69379 := by
  apply certify 17 69379 2 [2, 3, 31, 373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_373
  · decide

theorem prime_69677 : Nat.Prime 69677 := by
  apply certify 17 69677 2 [2, 2, 17419]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17419
  · decide

theorem prime_69931 : Nat.Prime 69931 := by
  apply certify 17 69931 3 [2, 3, 3, 3, 5, 7, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_37
  · decide

theorem prime_69997 : Nat.Prime 69997 := by
  apply certify 17 69997 2 [2, 2, 3, 19, 307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_307
  · decide

theorem prime_70139 : Nat.Prime 70139 := by
  apply certify 17 70139 2 [2, 35069]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_35069
  · decide

theorem prime_70249 : Nat.Prime 70249 := by
  apply certify 17 70249 23 [2, 2, 2, 3, 2927]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2927
  · decide

theorem prime_70937 : Nat.Prime 70937 := by
  apply certify 17 70937 3 [2, 2, 2, 8867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_8867
  · decide

theorem prime_70979 : Nat.Prime 70979 := by
  apply certify 17 70979 2 [2, 23, 1543]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_1543
  · decide

theorem prime_71059 : Nat.Prime 71059 := by
  apply certify 17 71059 7 [2, 3, 13, 911]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_911
  · decide

theorem prime_71167 : Nat.Prime 71167 := by
  apply certify 17 71167 3 [2, 3, 29, 409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_409
  · decide

theorem prime_71249 : Nat.Prime 71249 := by
  apply certify 17 71249 3 [2, 2, 2, 2, 61, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_61
    · exact prime_73
  · decide

theorem prime_71353 : Nat.Prime 71353 := by
  apply certify 17 71353 5 [2, 2, 2, 3, 3, 991]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_991
  · decide

theorem prime_71483 : Nat.Prime 71483 := by
  apply certify 17 71483 2 [2, 103, 347]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_347
  · decide

theorem prime_71551 : Nat.Prime 71551 := by
  apply certify 17 71551 6 [2, 3, 3, 3, 5, 5, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_53
  · decide

theorem prime_71917 : Nat.Prime 71917 := by
  apply certify 17 71917 2 [2, 2, 3, 13, 461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_461
  · decide

theorem prime_72101 : Nat.Prime 72101 := by
  apply certify 17 72101 2 [2, 2, 5, 5, 7, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_103
  · decide

theorem prime_72767 : Nat.Prime 72767 := by
  apply certify 17 72767 5 [2, 36383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_36383
  · decide

theorem prime_72823 : Nat.Prime 72823 := by
  apply certify 17 72823 5 [2, 3, 53, 229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_53
    · exact prime_229
  · decide

theorem prime_72973 : Nat.Prime 72973 := by
  apply certify 17 72973 2 [2, 2, 3, 3, 2027]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_2027
  · decide

theorem prime_73181 : Nat.Prime 73181 := by
  apply certify 17 73181 2 [2, 2, 5, 3659]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_3659
  · decide

theorem prime_73291 : Nat.Prime 73291 := by
  apply certify 17 73291 3 [2, 3, 5, 7, 349]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_349
  · decide

theorem prime_73331 : Nat.Prime 73331 := by
  apply certify 17 73331 2 [2, 5, 7333]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7333
  · decide

theorem prime_73433 : Nat.Prime 73433 := by
  apply certify 17 73433 3 [2, 2, 2, 67, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_67
    · exact prime_137
  · decide

theorem prime_74573 : Nat.Prime 74573 := by
  apply certify 17 74573 2 [2, 2, 103, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_103
    · exact prime_181
  · decide

theorem prime_74653 : Nat.Prime 74653 := by
  apply certify 17 74653 2 [2, 2, 3, 6221]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_6221
  · decide

theorem prime_74729 : Nat.Prime 74729 := by
  apply certify 17 74729 3 [2, 2, 2, 9341]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_9341
  · decide

theorem prime_74761 : Nat.Prime 74761 := by
  apply certify 17 74761 19 [2, 2, 2, 3, 5, 7, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_89
  · decide

theorem prime_75169 : Nat.Prime 75169 := by
  apply certify 17 75169 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_29
  · decide

theorem prime_75211 : Nat.Prime 75211 := by
  apply certify 17 75211 2 [2, 3, 5, 23, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_109
  · decide

theorem prime_75853 : Nat.Prime 75853 := by
  apply certify 17 75853 5 [2, 2, 3, 3, 7, 7, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_43
  · decide

theorem prime_75941 : Nat.Prime 75941 := by
  apply certify 17 75941 2 [2, 2, 5, 3797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_3797
  · decide

theorem prime_76213 : Nat.Prime 76213 := by
  apply certify 17 76213 5 [2, 2, 3, 3, 29, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_29
    · exact prime_73
  · decide

theorem prime_76343 : Nat.Prime 76343 := by
  apply certify 17 76343 5 [2, 7, 7, 19, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_41
  · decide

theorem prime_76651 : Nat.Prime 76651 := by
  apply certify 17 76651 3 [2, 3, 5, 5, 7, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_73
  · decide

theorem prime_76781 : Nat.Prime 76781 := by
  apply certify 17 76781 2 [2, 2, 5, 11, 349]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_349
  · decide

theorem prime_77069 : Nat.Prime 77069 := by
  apply certify 17 77069 2 [2, 2, 19267]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19267
  · decide

theorem prime_77081 : Nat.Prime 77081 := by
  apply certify 17 77081 3 [2, 2, 2, 5, 41, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_41
    · exact prime_47
  · decide

theorem prime_77317 : Nat.Prime 77317 := by
  apply certify 17 77317 2 [2, 2, 3, 17, 379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_379
  · decide

theorem prime_77351 : Nat.Prime 77351 := by
  apply certify 17 77351 14 [2, 5, 5, 7, 13, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_17
  · decide

theorem prime_77573 : Nat.Prime 77573 := by
  apply certify 17 77573 2 [2, 2, 11, 41, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_41
    · exact prime_43
  · decide

theorem prime_77761 : Nat.Prime 77761 := by
  apply certify 17 77761 11 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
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

theorem prime_77893 : Nat.Prime 77893 := by
  apply certify 17 77893 2 [2, 2, 3, 6491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_6491
  · decide

theorem prime_78607 : Nat.Prime 78607 := by
  apply certify 17 78607 3 [2, 3, 3, 11, 397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_397
  · decide

theorem prime_78887 : Nat.Prime 78887 := by
  apply certify 17 78887 5 [2, 39443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_39443
  · decide

theorem prime_79147 : Nat.Prime 79147 := by
  apply certify 17 79147 2 [2, 3, 3, 4397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_4397
  · decide

theorem prime_79357 : Nat.Prime 79357 := by
  apply certify 17 79357 7 [2, 2, 3, 17, 389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_389
  · decide

theorem prime_79423 : Nat.Prime 79423 := by
  apply certify 17 79423 3 [2, 3, 7, 31, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_31
    · exact prime_61
  · decide

theorem prime_79537 : Nat.Prime 79537 := by
  apply certify 17 79537 7 [2, 2, 2, 2, 3, 1657]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1657
  · decide

theorem prime_79669 : Nat.Prime 79669 := by
  apply certify 17 79669 10 [2, 2, 3, 3, 2213]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_2213
  · decide

theorem prime_79889 : Nat.Prime 79889 := by
  apply certify 17 79889 3 [2, 2, 2, 2, 4993]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_4993
  · decide

theorem prime_79979 : Nat.Prime 79979 := by
  apply certify 17 79979 2 [2, 39989]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_39989
  · decide

theorem prime_80021 : Nat.Prime 80021 := by
  apply certify 17 80021 2 [2, 2, 5, 4001]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_4001
  · decide

theorem prime_80111 : Nat.Prime 80111 := by
  apply certify 17 80111 11 [2, 5, 8011]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_8011
  · decide

theorem prime_80407 : Nat.Prime 80407 := by
  apply certify 17 80407 3 [2, 3, 3, 3, 1489]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_1489
  · decide

theorem prime_80599 : Nat.Prime 80599 := by
  apply certify 17 80599 3 [2, 3, 7, 19, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_101
  · decide

theorem prime_80831 : Nat.Prime 80831 := by
  apply certify 17 80831 7 [2, 5, 59, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_59
    · exact prime_137
  · decide

theorem prime_81343 : Nat.Prime 81343 := by
  apply certify 17 81343 6 [2, 3, 3, 4519]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_4519
  · decide

theorem prime_81353 : Nat.Prime 81353 := by
  apply certify 17 81353 3 [2, 2, 2, 10169]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_10169
  · decide

theorem prime_81967 : Nat.Prime 81967 := by
  apply certify 17 81967 5 [2, 3, 19, 719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_719
  · decide

theorem prime_82009 : Nat.Prime 82009 := by
  apply certify 17 82009 13 [2, 2, 2, 3, 3, 17, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_67
  · decide

theorem prime_82129 : Nat.Prime 82129 := by
  apply certify 17 82129 13 [2, 2, 2, 2, 3, 29, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_59
  · decide

theorem prime_82261 : Nat.Prime 82261 := by
  apply certify 17 82261 6 [2, 2, 3, 3, 5, 457]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_457
  · decide

theorem prime_82307 : Nat.Prime 82307 := by
  apply certify 17 82307 2 [2, 7, 5879]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_5879
  · decide

theorem prime_83009 : Nat.Prime 83009 := by
  apply certify 17 83009 3 [2, 2, 2, 2, 2, 2, 1297]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1297
  · decide

theorem prime_83059 : Nat.Prime 83059 := by
  apply certify 17 83059 2 [2, 3, 109, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_109
    · exact prime_127
  · decide

theorem prime_83417 : Nat.Prime 83417 := by
  apply certify 17 83417 3 [2, 2, 2, 10427]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_10427
  · decide

theorem prime_83621 : Nat.Prime 83621 := by
  apply certify 17 83621 2 [2, 2, 5, 37, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_37
    · exact prime_113
  · decide

theorem prime_83717 : Nat.Prime 83717 := by
  apply certify 17 83717 2 [2, 2, 20929]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_20929
  · decide

theorem prime_83873 : Nat.Prime 83873 := by
  apply certify 17 83873 3 [2, 2, 2, 2, 2, 2621]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2621
  · decide

theorem prime_84059 : Nat.Prime 84059 := by
  apply certify 17 84059 2 [2, 13, 53, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_53
    · exact prime_61
  · decide

theorem prime_84121 : Nat.Prime 84121 := by
  apply certify 17 84121 13 [2, 2, 2, 3, 5, 701]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_701
  · decide

theorem prime_84191 : Nat.Prime 84191 := by
  apply certify 17 84191 7 [2, 5, 8419]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_8419
  · decide

theorem prime_84407 : Nat.Prime 84407 := by
  apply certify 17 84407 5 [2, 7, 6029]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_6029
  · decide

theorem prime_84437 : Nat.Prime 84437 := by
  apply certify 17 84437 2 [2, 2, 11, 19, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_19
    · exact prime_101
  · decide

theorem prime_84697 : Nat.Prime 84697 := by
  apply certify 17 84697 11 [2, 2, 2, 3, 3529]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3529
  · decide

theorem prime_84761 : Nat.Prime 84761 := by
  apply certify 17 84761 7 [2, 2, 2, 5, 13, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_163
  · decide

theorem prime_84967 : Nat.Prime 84967 := by
  apply certify 17 84967 3 [2, 3, 7, 7, 17, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_17
  · decide

theorem prime_85303 : Nat.Prime 85303 := by
  apply certify 17 85303 5 [2, 3, 3, 7, 677]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_677
  · decide

theorem prime_85331 : Nat.Prime 85331 := by
  apply certify 17 85331 2 [2, 5, 7, 23, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_53
  · decide

theorem prime_85429 : Nat.Prime 85429 := by
  apply certify 17 85429 6 [2, 2, 3, 3, 3, 7, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_113
  · decide

theorem prime_85453 : Nat.Prime 85453 := by
  apply certify 17 85453 2 [2, 2, 3, 7121]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7121
  · decide

theorem prime_85469 : Nat.Prime 85469 := by
  apply certify 17 85469 3 [2, 2, 23, 929]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_929
  · decide

theorem prime_85549 : Nat.Prime 85549 := by
  apply certify 17 85549 2 [2, 2, 3, 7129]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7129
  · decide

theorem prime_85793 : Nat.Prime 85793 := by
  apply certify 17 85793 3 [2, 2, 2, 2, 2, 7, 383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_383
  · decide

theorem prime_86243 : Nat.Prime 86243 := by
  apply certify 17 86243 2 [2, 13, 31, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_31
    · exact prime_107
  · decide

theorem prime_86501 : Nat.Prime 86501 := by
  apply certify 17 86501 2 [2, 2, 5, 5, 5, 173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_173
  · decide

theorem prime_86509 : Nat.Prime 86509 := by
  apply certify 17 86509 6 [2, 2, 3, 3, 3, 3, 3, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_89
  · decide

theorem prime_87049 : Nat.Prime 87049 := by
  apply certify 17 87049 19 [2, 2, 2, 3, 3, 3, 13, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_31
  · decide

theorem prime_87359 : Nat.Prime 87359 := by
  apply certify 17 87359 19 [2, 31, 1409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_1409
  · decide

theorem prime_88007 : Nat.Prime 88007 := by
  apply certify 17 88007 5 [2, 79, 557]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_79
    · exact prime_557
  · decide

theorem prime_88177 : Nat.Prime 88177 := by
  apply certify 17 88177 5 [2, 2, 2, 2, 3, 11, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_167
  · decide

theorem prime_88427 : Nat.Prime 88427 := by
  apply certify 17 88427 2 [2, 13, 19, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_19
    · exact prime_179
  · decide

theorem prime_88493 : Nat.Prime 88493 := by
  apply certify 17 88493 2 [2, 2, 22123]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_22123
  · decide

theorem prime_88607 : Nat.Prime 88607 := by
  apply certify 17 88607 5 [2, 7, 6329]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_6329
  · decide

theorem prime_88651 : Nat.Prime 88651 := by
  apply certify 17 88651 3 [2, 3, 3, 5, 5, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_197
  · decide

theorem prime_88817 : Nat.Prime 88817 := by
  apply certify 17 88817 3 [2, 2, 2, 2, 7, 13, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_61
  · decide

theorem prime_88843 : Nat.Prime 88843 := by
  apply certify 17 88843 2 [2, 3, 13, 17, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_17
    · exact prime_67
  · decide

theorem prime_88861 : Nat.Prime 88861 := by
  apply certify 17 88861 2 [2, 2, 3, 5, 1481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1481
  · decide

theorem prime_89041 : Nat.Prime 89041 := by
  apply certify 17 89041 29 [2, 2, 2, 2, 3, 5, 7, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_53
  · decide

theorem prime_89261 : Nat.Prime 89261 := by
  apply certify 17 89261 2 [2, 2, 5, 4463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_4463
  · decide

theorem prime_89891 : Nat.Prime 89891 := by
  apply certify 17 89891 7 [2, 5, 89, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_89
    · exact prime_101
  · decide

theorem prime_89897 : Nat.Prime 89897 := by
  apply certify 17 89897 3 [2, 2, 2, 17, 661]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_661
  · decide

theorem prime_90023 : Nat.Prime 90023 := by
  apply certify 17 90023 5 [2, 19, 23, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_23
    · exact prime_103
  · decide

theorem prime_90187 : Nat.Prime 90187 := by
  apply certify 17 90187 2 [2, 3, 15031]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_15031
  · decide

theorem prime_90239 : Nat.Prime 90239 := by
  apply certify 17 90239 7 [2, 45119]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_45119
  · decide

theorem prime_90271 : Nat.Prime 90271 := by
  apply certify 17 90271 3 [2, 3, 3, 5, 17, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_59
  · decide

theorem prime_90529 : Nat.Prime 90529 := by
  apply certify 17 90529 7 [2, 2, 2, 2, 2, 3, 23, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_41
  · decide

theorem prime_90533 : Nat.Prime 90533 := by
  apply certify 17 90533 2 [2, 2, 13, 1741]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_1741
  · decide

theorem prime_90703 : Nat.Prime 90703 := by
  apply certify 17 90703 3 [2, 3, 3, 5039]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5039
  · decide

theorem prime_91121 : Nat.Prime 91121 := by
  apply certify 17 91121 6 [2, 2, 2, 2, 5, 17, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_67
  · decide

theorem prime_91141 : Nat.Prime 91141 := by
  apply certify 17 91141 6 [2, 2, 3, 5, 7, 7, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_31
  · decide

theorem prime_92077 : Nat.Prime 92077 := by
  apply certify 17 92077 2 [2, 2, 3, 7673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7673
  · decide

theorem prime_92173 : Nat.Prime 92173 := by
  apply certify 17 92173 2 [2, 2, 3, 7681]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7681
  · decide

theorem prime_92363 : Nat.Prime 92363 := by
  apply certify 17 92363 2 [2, 46181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_46181
  · decide

theorem prime_92647 : Nat.Prime 92647 := by
  apply certify 17 92647 3 [2, 3, 3, 5147]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5147
  · decide

theorem prime_92867 : Nat.Prime 92867 := by
  apply certify 17 92867 2 [2, 59, 787]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_787
  · decide

theorem prime_93089 : Nat.Prime 93089 := by
  apply certify 17 93089 3 [2, 2, 2, 2, 2, 2909]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2909
  · decide

theorem prime_93371 : Nat.Prime 93371 := by
  apply certify 17 93371 2 [2, 5, 9337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_9337
  · decide

theorem prime_93719 : Nat.Prime 93719 := by
  apply certify 17 93719 13 [2, 47, 997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_997
  · decide

theorem prime_94169 : Nat.Prime 94169 := by
  apply certify 17 94169 3 [2, 2, 2, 79, 149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_79
    · exact prime_149
  · decide

theorem prime_94379 : Nat.Prime 94379 := by
  apply certify 17 94379 2 [2, 47189]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_47189
  · decide

theorem prime_94841 : Nat.Prime 94841 := by
  apply certify 17 94841 3 [2, 2, 2, 5, 2371]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_2371
  · decide

theorem prime_94999 : Nat.Prime 94999 := by
  apply certify 17 94999 3 [2, 3, 71, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_71
    · exact prime_223
  · decide

theorem prime_95189 : Nat.Prime 95189 := by
  apply certify 17 95189 2 [2, 2, 53, 449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_53
    · exact prime_449
  · decide

theorem prime_95881 : Nat.Prime 95881 := by
  apply certify 17 95881 13 [2, 2, 2, 3, 5, 17, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_47
  · decide

theorem prime_95923 : Nat.Prime 95923 := by
  apply certify 17 95923 3 [2, 3, 3, 73, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_73
    · exact prime_73
  · decide

theorem prime_96079 : Nat.Prime 96079 := by
  apply certify 17 96079 3 [2, 3, 67, 239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_239
  · decide

theorem prime_96179 : Nat.Prime 96179 := by
  apply certify 17 96179 2 [2, 19, 2531]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_2531
  · decide

theorem prime_96221 : Nat.Prime 96221 := by
  apply certify 17 96221 2 [2, 2, 5, 17, 283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_283
  · decide

theorem prime_96233 : Nat.Prime 96233 := by
  apply certify 17 96233 3 [2, 2, 2, 23, 523]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_523
  · decide

theorem prime_96293 : Nat.Prime 96293 := by
  apply certify 17 96293 2 [2, 2, 7, 19, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_181
  · decide

theorem prime_96323 : Nat.Prime 96323 := by
  apply certify 17 96323 2 [2, 17, 2833]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_2833
  · decide

theorem prime_96487 : Nat.Prime 96487 := by
  apply certify 17 96487 3 [2, 3, 13, 1237]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_1237
  · decide

theorem prime_96601 : Nat.Prime 96601 := by
  apply certify 17 96601 11 [2, 2, 2, 3, 5, 5, 7, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_23
  · decide

theorem prime_97241 : Nat.Prime 97241 := by
  apply certify 17 97241 3 [2, 2, 2, 5, 11, 13, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_17
  · decide

theorem prime_97379 : Nat.Prime 97379 := by
  apply certify 17 97379 2 [2, 181, 269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_181
    · exact prime_269
  · decide

theorem prime_97511 : Nat.Prime 97511 := by
  apply certify 17 97511 7 [2, 5, 7, 7, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_199
  · decide

theorem prime_97613 : Nat.Prime 97613 := by
  apply certify 17 97613 2 [2, 2, 23, 1061]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_1061
  · decide

theorem prime_97771 : Nat.Prime 97771 := by
  apply certify 17 97771 3 [2, 3, 5, 3259]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_3259
  · decide

theorem prime_97847 : Nat.Prime 97847 := by
  apply certify 17 97847 5 [2, 7, 29, 241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_29
    · exact prime_241
  · decide

theorem prime_97879 : Nat.Prime 97879 := by
  apply certify 17 97879 6 [2, 3, 11, 1483]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1483
  · decide

theorem prime_97967 : Nat.Prime 97967 := by
  apply certify 17 97967 5 [2, 11, 61, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_61
    · exact prime_73
  · decide

theorem prime_98143 : Nat.Prime 98143 := by
  apply certify 17 98143 5 [2, 3, 11, 1487]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1487
  · decide

theorem prime_98377 : Nat.Prime 98377 := by
  apply certify 17 98377 5 [2, 2, 2, 3, 4099]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_4099
  · decide

theorem prime_98563 : Nat.Prime 98563 := by
  apply certify 17 98563 2 [2, 3, 16427]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_16427
  · decide

theorem prime_98737 : Nat.Prime 98737 := by
  apply certify 17 98737 5 [2, 2, 2, 2, 3, 11, 11, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_17
  · decide

theorem prime_99173 : Nat.Prime 99173 := by
  apply certify 17 99173 2 [2, 2, 24793]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_24793
  · decide

theorem prime_99257 : Nat.Prime 99257 := by
  apply certify 17 99257 3 [2, 2, 2, 19, 653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_653
  · decide

theorem prime_99839 : Nat.Prime 99839 := by
  apply certify 17 99839 11 [2, 49919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_49919
  · decide

theorem prime_100363 : Nat.Prime 100363 := by
  apply certify 17 100363 2 [2, 3, 43, 389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_389
  · decide

theorem prime_100733 : Nat.Prime 100733 := by
  apply certify 17 100733 2 [2, 2, 25183]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_25183
  · decide

theorem prime_100811 : Nat.Prime 100811 := by
  apply certify 17 100811 2 [2, 5, 17, 593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_593
  · decide

theorem prime_100999 : Nat.Prime 100999 := by
  apply certify 17 100999 3 [2, 3, 3, 31, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_31
    · exact prime_181
  · decide

theorem prime_101359 : Nat.Prime 101359 := by
  apply certify 17 101359 3 [2, 3, 3, 3, 1877]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_1877
  · decide

theorem prime_101653 : Nat.Prime 101653 := by
  apply certify 17 101653 5 [2, 2, 3, 43, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_197
  · decide

theorem prime_101693 : Nat.Prime 101693 := by
  apply certify 17 101693 2 [2, 2, 25423]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_25423
  · decide

theorem prime_101719 : Nat.Prime 101719 := by
  apply certify 17 101719 3 [2, 3, 3, 5651]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5651
  · decide

theorem prime_101999 : Nat.Prime 101999 := by
  apply certify 17 101999 7 [2, 13, 3923]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_3923
  · decide

theorem prime_102503 : Nat.Prime 102503 := by
  apply certify 17 102503 5 [2, 53, 967]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_53
    · exact prime_967
  · decide

theorem prime_102611 : Nat.Prime 102611 := by
  apply certify 17 102611 2 [2, 5, 31, 331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_331
  · decide

theorem prime_102643 : Nat.Prime 102643 := by
  apply certify 17 102643 7 [2, 3, 17107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17107
  · decide

theorem prime_103307 : Nat.Prime 103307 := by
  apply certify 17 103307 2 [2, 7, 47, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_47
    · exact prime_157
  · decide

theorem prime_103813 : Nat.Prime 103813 := by
  apply certify 17 103813 6 [2, 2, 3, 41, 211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_211
  · decide

theorem prime_104047 : Nat.Prime 104047 := by
  apply certify 17 104047 5 [2, 3, 17341]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17341
  · decide

theorem prime_104311 : Nat.Prime 104311 := by
  apply certify 17 104311 6 [2, 3, 3, 5, 19, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_61
  · decide

theorem prime_104327 : Nat.Prime 104327 := by
  apply certify 17 104327 5 [2, 52163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_52163
  · decide

theorem prime_104471 : Nat.Prime 104471 := by
  apply certify 17 104471 11 [2, 5, 31, 337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_337
  · decide

theorem prime_104789 : Nat.Prime 104789 := by
  apply certify 17 104789 2 [2, 2, 17, 23, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_23
    · exact prime_67
  · decide

theorem prime_105031 : Nat.Prime 105031 := by
  apply certify 17 105031 3 [2, 3, 3, 3, 5, 389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_389
  · decide

theorem prime_105373 : Nat.Prime 105373 := by
  apply certify 17 105373 2 [2, 2, 3, 3, 2927]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_2927
  · decide

theorem prime_105601 : Nat.Prime 105601 := by
  apply certify 17 105601 17 [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 11]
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
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
  · decide

theorem prime_105701 : Nat.Prime 105701 := by
  apply certify 17 105701 3 [2, 2, 5, 5, 7, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_151
  · decide

theorem prime_105829 : Nat.Prime 105829 := by
  apply certify 17 105829 2 [2, 2, 3, 8819]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_8819
  · decide

theorem prime_105977 : Nat.Prime 105977 := by
  apply certify 17 105977 5 [2, 2, 2, 13, 1019]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_1019
  · decide

theorem prime_105997 : Nat.Prime 105997 := by
  apply certify 17 105997 5 [2, 2, 3, 11, 11, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_73
  · decide

theorem prime_106189 : Nat.Prime 106189 := by
  apply certify 17 106189 6 [2, 2, 3, 8849]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_8849
  · decide

theorem prime_106357 : Nat.Prime 106357 := by
  apply certify 17 106357 2 [2, 2, 3, 8863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_8863
  · decide

theorem prime_106759 : Nat.Prime 106759 := by
  apply certify 17 106759 6 [2, 3, 3, 3, 3, 659]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_659
  · decide

theorem prime_108541 : Nat.Prime 108541 := by
  apply certify 17 108541 2 [2, 2, 3, 3, 3, 3, 5, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_67
  · decide

theorem prime_108877 : Nat.Prime 108877 := by
  apply certify 17 108877 2 [2, 2, 3, 43, 211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_211
  · decide

theorem prime_108923 : Nat.Prime 108923 := by
  apply certify 17 108923 2 [2, 11, 4951]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_4951
  · decide

theorem prime_108971 : Nat.Prime 108971 := by
  apply certify 17 108971 2 [2, 5, 17, 641]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_641
  · decide

theorem prime_109663 : Nat.Prime 109663 := by
  apply certify 17 109663 11 [2, 3, 7, 7, 373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_373
  · decide

theorem prime_109873 : Nat.Prime 109873 := by
  apply certify 17 109873 15 [2, 2, 2, 2, 3, 3, 7, 109]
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
    · exact prime_109
  · decide

theorem prime_109987 : Nat.Prime 109987 := by
  apply certify 17 109987 3 [2, 3, 23, 797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_797
  · decide

theorem prime_110587 : Nat.Prime 110587 := by
  apply certify 17 110587 2 [2, 3, 7, 2633]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_2633
  · decide

theorem prime_110977 : Nat.Prime 110977 := by
  apply certify 17 110977 5 [2, 2, 2, 2, 2, 2, 2, 3, 17, 17]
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
    · exact prime_3
    · exact prime_17
    · exact prime_17
  · decide

theorem prime_111029 : Nat.Prime 111029 := by
  apply certify 17 111029 2 [2, 2, 41, 677]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_41
    · exact prime_677
  · decide

theorem prime_111227 : Nat.Prime 111227 := by
  apply certify 17 111227 2 [2, 19, 2927]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_2927
  · decide

theorem prime_111271 : Nat.Prime 111271 := by
  apply certify 17 111271 3 [2, 3, 5, 3709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_3709
  · decide

theorem prime_111611 : Nat.Prime 111611 := by
  apply certify 17 111611 2 [2, 5, 11161]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11161
  · decide

theorem prime_112261 : Nat.Prime 112261 := by
  apply certify 17 112261 6 [2, 2, 3, 5, 1871]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1871
  · decide

theorem prime_112339 : Nat.Prime 112339 := by
  apply certify 17 112339 2 [2, 3, 3, 79, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_79
    · exact prime_79
  · decide

theorem prime_112571 : Nat.Prime 112571 := by
  apply certify 17 112571 6 [2, 5, 11257]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11257
  · decide

theorem prime_112799 : Nat.Prime 112799 := by
  apply certify 17 112799 7 [2, 7, 7, 1151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_1151
  · decide

theorem prime_112807 : Nat.Prime 112807 := by
  apply certify 17 112807 3 [2, 3, 3, 3, 2089]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_2089
  · decide

theorem prime_112951 : Nat.Prime 112951 := by
  apply certify 17 112951 3 [2, 3, 3, 5, 5, 251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_251
  · decide

theorem prime_113327 : Nat.Prime 113327 := by
  apply certify 17 113327 5 [2, 56663]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_56663
  · decide

theorem prime_113539 : Nat.Prime 113539 := by
  apply certify 17 113539 2 [2, 3, 127, 149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_127
    · exact prime_149
  · decide

theorem prime_113933 : Nat.Prime 113933 := by
  apply certify 17 113933 2 [2, 2, 7, 13, 313]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_313
  · decide

theorem prime_114577 : Nat.Prime 114577 := by
  apply certify 17 114577 15 [2, 2, 2, 2, 3, 7, 11, 31]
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
    · exact prime_31
  · decide

theorem prime_114599 : Nat.Prime 114599 := by
  apply certify 17 114599 7 [2, 11, 5209]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_5209
  · decide

theorem prime_115469 : Nat.Prime 115469 := by
  apply certify 17 115469 2 [2, 2, 28867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_28867
  · decide

theorem prime_115849 : Nat.Prime 115849 := by
  apply certify 17 115849 13 [2, 2, 2, 3, 3, 1609]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1609
  · decide

theorem prime_115879 : Nat.Prime 115879 := by
  apply certify 17 115879 7 [2, 3, 7, 31, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_31
    · exact prime_89
  · decide

theorem prime_116911 : Nat.Prime 116911 := by
  apply certify 17 116911 3 [2, 3, 3, 3, 5, 433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_433
  · decide

theorem prime_117371 : Nat.Prime 117371 := by
  apply certify 17 117371 7 [2, 5, 11, 11, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_97
  · decide

theorem prime_117413 : Nat.Prime 117413 := by
  apply certify 17 117413 2 [2, 2, 149, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_149
    · exact prime_197
  · decide

theorem prime_117437 : Nat.Prime 117437 := by
  apply certify 17 117437 2 [2, 2, 11, 17, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_17
    · exact prime_157
  · decide

theorem prime_117751 : Nat.Prime 117751 := by
  apply certify 17 117751 7 [2, 3, 5, 5, 5, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_157
  · decide

theorem prime_117881 : Nat.Prime 117881 := by
  apply certify 17 117881 3 [2, 2, 2, 5, 7, 421]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_421
  · decide

theorem prime_117973 : Nat.Prime 117973 := by
  apply certify 17 117973 5 [2, 2, 3, 3, 29, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_29
    · exact prime_113
  · decide

theorem prime_118409 : Nat.Prime 118409 := by
  apply certify 17 118409 3 [2, 2, 2, 19, 19, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_19
    · exact prime_41
  · decide

theorem prime_118543 : Nat.Prime 118543 := by
  apply certify 17 118543 6 [2, 3, 23, 859]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_859
  · decide

theorem prime_118757 : Nat.Prime 118757 := by
  apply certify 17 118757 2 [2, 2, 11, 2699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_2699
  · decide

theorem prime_119551 : Nat.Prime 119551 := by
  apply certify 17 119551 3 [2, 3, 5, 5, 797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_797
  · decide

theorem prime_119747 : Nat.Prime 119747 := by
  apply certify 17 119747 2 [2, 11, 5443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_5443
  · decide

theorem prime_119971 : Nat.Prime 119971 := by
  apply certify 17 119971 3 [2, 3, 3, 5, 31, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_31
    · exact prime_43
  · decide

theorem prime_120079 : Nat.Prime 120079 := by
  apply certify 17 120079 3 [2, 3, 3, 7, 953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_953
  · decide

theorem prime_120293 : Nat.Prime 120293 := by
  apply certify 17 120293 2 [2, 2, 17, 29, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_29
    · exact prime_61
  · decide

theorem prime_120413 : Nat.Prime 120413 := by
  apply certify 17 120413 2 [2, 2, 30103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_30103
  · decide

theorem prime_120847 : Nat.Prime 120847 := by
  apply certify 17 120847 5 [2, 3, 11, 1831]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1831
  · decide

theorem prime_120941 : Nat.Prime 120941 := by
  apply certify 17 120941 2 [2, 2, 5, 6047]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_6047
  · decide

theorem prime_121267 : Nat.Prime 121267 := by
  apply certify 17 121267 3 [2, 3, 3, 6737]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_6737
  · decide

theorem prime_121283 : Nat.Prime 121283 := by
  apply certify 17 121283 5 [2, 7, 8663]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_8663
  · decide

theorem prime_121909 : Nat.Prime 121909 := by
  apply certify 17 121909 6 [2, 2, 3, 10159]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_10159
  · decide

theorem prime_122027 : Nat.Prime 122027 := by
  apply certify 17 122027 2 [2, 17, 37, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_37
    · exact prime_97
  · decide

theorem prime_122363 : Nat.Prime 122363 := by
  apply certify 17 122363 2 [2, 193, 317]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_193
    · exact prime_317
  · decide

theorem prime_122789 : Nat.Prime 122789 := by
  apply certify 17 122789 2 [2, 2, 30697]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_30697
  · decide

theorem prime_122957 : Nat.Prime 122957 := by
  apply certify 17 122957 2 [2, 2, 59, 521]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_59
    · exact prime_521
  · decide

theorem prime_123503 : Nat.Prime 123503 := by
  apply certify 17 123503 5 [2, 61751]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_61751
  · decide

theorem prime_123631 : Nat.Prime 123631 := by
  apply certify 17 123631 3 [2, 3, 5, 13, 317]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_317
  · decide

theorem prime_123941 : Nat.Prime 123941 := by
  apply certify 17 123941 2 [2, 2, 5, 6197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_6197
  · decide

theorem prime_124513 : Nat.Prime 124513 := by
  apply certify 17 124513 5 [2, 2, 2, 2, 2, 3, 1297]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1297
  · decide

theorem prime_124753 : Nat.Prime 124753 := by
  apply certify 17 124753 5 [2, 2, 2, 2, 3, 23, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_113
  · decide

theorem prime_124771 : Nat.Prime 124771 := by
  apply certify 17 124771 10 [2, 3, 5, 4159]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_4159
  · decide

theorem prime_125017 : Nat.Prime 125017 := by
  apply certify 17 125017 5 [2, 2, 2, 3, 5209]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5209
  · decide

theorem prime_125131 : Nat.Prime 125131 := by
  apply certify 17 125131 2 [2, 3, 5, 43, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_43
    · exact prime_97
  · decide

theorem prime_125201 : Nat.Prime 125201 := by
  apply certify 17 125201 3 [2, 2, 2, 2, 5, 5, 313]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_313
  · decide

theorem prime_125399 : Nat.Prime 125399 := by
  apply certify 17 125399 7 [2, 7, 13, 13, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_53
  · decide

theorem prime_126173 : Nat.Prime 126173 := by
  apply certify 17 126173 2 [2, 2, 31543]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_31543
  · decide

theorem prime_126349 : Nat.Prime 126349 := by
  apply certify 17 126349 2 [2, 2, 3, 10529]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_10529
  · decide

theorem prime_126653 : Nat.Prime 126653 := by
  apply certify 17 126653 2 [2, 2, 31663]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_31663
  · decide

theorem prime_126839 : Nat.Prime 126839 := by
  apply certify 17 126839 11 [2, 63419]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_63419
  · decide

theorem prime_126923 : Nat.Prime 126923 := by
  apply certify 17 126923 2 [2, 17, 3733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_3733
  · decide

theorem prime_127189 : Nat.Prime 127189 := by
  apply certify 17 127189 2 [2, 2, 3, 3, 3533]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3533
  · decide

theorem prime_127727 : Nat.Prime 127727 := by
  apply certify 17 127727 5 [2, 63863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_63863
  · decide

theorem prime_127849 : Nat.Prime 127849 := by
  apply certify 17 127849 11 [2, 2, 2, 3, 7, 761]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_761
  · decide

theorem prime_128483 : Nat.Prime 128483 := by
  apply certify 17 128483 2 [2, 227, 283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_227
    · exact prime_283
  · decide

theorem prime_129281 : Nat.Prime 129281 := by
  apply certify 17 129281 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 101]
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
    · exact prime_5
    · exact prime_101
  · decide

theorem prime_129553 : Nat.Prime 129553 := by
  apply certify 17 129553 5 [2, 2, 2, 2, 3, 2699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2699
  · decide

theorem prime_129641 : Nat.Prime 129641 := by
  apply certify 17 129641 3 [2, 2, 2, 5, 7, 463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_463
  · decide

theorem prime_129671 : Nat.Prime 129671 := by
  apply certify 17 129671 11 [2, 5, 12967]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_12967
  · decide

theorem prime_129803 : Nat.Prime 129803 := by
  apply certify 17 129803 2 [2, 64901]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_64901
  · decide

theorem prime_129853 : Nat.Prime 129853 := by
  apply certify 17 129853 5 [2, 2, 3, 3, 3607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3607
  · decide

theorem prime_130261 : Nat.Prime 130261 := by
  apply certify 17 130261 7 [2, 2, 3, 5, 13, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_167
  · decide

theorem prime_130589 : Nat.Prime 130589 := by
  apply certify 17 130589 2 [2, 2, 32647]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_32647
  · decide

theorem prime_130957 : Nat.Prime 130957 := by
  apply certify 17 130957 2 [2, 2, 3, 7, 1559]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1559
  · decide

theorem prime_131143 : Nat.Prime 131143 := by
  apply certify 18 131143 3 [2, 3, 11, 1987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1987
  · decide

theorem prime_131711 : Nat.Prime 131711 := by
  apply certify 18 131711 13 [2, 5, 13171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13171
  · decide

theorem prime_131797 : Nat.Prime 131797 := by
  apply certify 18 131797 5 [2, 2, 3, 3, 7, 523]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_523
  · decide

theorem prime_131939 : Nat.Prime 131939 := by
  apply certify 18 131939 2 [2, 41, 1609]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_1609
  · decide

theorem prime_132173 : Nat.Prime 132173 := by
  apply certify 18 132173 2 [2, 2, 173, 191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_173
    · exact prime_191
  · decide

theorem prime_132233 : Nat.Prime 132233 := by
  apply certify 18 132233 3 [2, 2, 2, 16529]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_16529
  · decide

theorem prime_132947 : Nat.Prime 132947 := by
  apply certify 18 132947 2 [2, 11, 6043]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_6043
  · decide

theorem prime_133013 : Nat.Prime 133013 := by
  apply certify 18 133013 2 [2, 2, 11, 3023]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_3023
  · decide

theorem prime_133391 : Nat.Prime 133391 := by
  apply certify 18 133391 11 [2, 5, 13339]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13339
  · decide

theorem prime_133673 : Nat.Prime 133673 := by
  apply certify 18 133673 3 [2, 2, 2, 7, 7, 11, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_31
  · decide

theorem prime_134161 : Nat.Prime 134161 := by
  apply certify 18 134161 7 [2, 2, 2, 2, 3, 5, 13, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_43
  · decide

theorem prime_134873 : Nat.Prime 134873 := by
  apply certify 18 134873 3 [2, 2, 2, 23, 733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_733
  · decide

theorem prime_134921 : Nat.Prime 134921 := by
  apply certify 18 134921 3 [2, 2, 2, 5, 3373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_3373
  · decide

theorem prime_135049 : Nat.Prime 135049 := by
  apply certify 18 135049 7 [2, 2, 2, 3, 17, 331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_331
  · decide

theorem prime_136013 : Nat.Prime 136013 := by
  apply certify 18 136013 2 [2, 2, 37, 919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_37
    · exact prime_919
  · decide

theorem prime_136379 : Nat.Prime 136379 := by
  apply certify 18 136379 6 [2, 11, 6199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_6199
  · decide

theorem prime_137201 : Nat.Prime 137201 := by
  apply certify 18 137201 3 [2, 2, 2, 2, 5, 5, 7, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
  · decide

theorem prime_137443 : Nat.Prime 137443 := by
  apply certify 18 137443 2 [2, 3, 22907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_22907
  · decide

theorem prime_138401 : Nat.Prime 138401 := by
  apply certify 18 138401 3 [2, 2, 2, 2, 2, 5, 5, 173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_173
  · decide

theorem prime_138577 : Nat.Prime 138577 := by
  apply certify 18 138577 5 [2, 2, 2, 2, 3, 2887]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2887
  · decide

theorem prime_139697 : Nat.Prime 139697 := by
  apply certify 18 139697 3 [2, 2, 2, 2, 8731]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_8731
  · decide

theorem prime_140053 : Nat.Prime 140053 := by
  apply certify 18 140053 5 [2, 2, 3, 11, 1061]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1061
  · decide

theorem prime_140191 : Nat.Prime 140191 := by
  apply certify 18 140191 3 [2, 3, 5, 4673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_4673
  · decide

theorem prime_140207 : Nat.Prime 140207 := by
  apply certify 18 140207 5 [2, 11, 6373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_6373
  · decide

theorem prime_140449 : Nat.Prime 140449 := by
  apply certify 18 140449 17 [2, 2, 2, 2, 2, 3, 7, 11, 19]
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
    · exact prime_11
    · exact prime_19
  · decide

theorem prime_140681 : Nat.Prime 140681 := by
  apply certify 18 140681 3 [2, 2, 2, 5, 3517]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_3517
  · decide

theorem prime_141439 : Nat.Prime 141439 := by
  apply certify 18 141439 3 [2, 3, 11, 2143]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_2143
  · decide

theorem prime_141481 : Nat.Prime 141481 := by
  apply certify 18 141481 11 [2, 2, 2, 3, 3, 3, 5, 131]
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
    · exact prime_131
  · decide

theorem prime_141793 : Nat.Prime 141793 := by
  apply certify 18 141793 5 [2, 2, 2, 2, 2, 3, 7, 211]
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
    · exact prime_211
  · decide

theorem prime_142097 : Nat.Prime 142097 := by
  apply certify 18 142097 3 [2, 2, 2, 2, 83, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_83
    · exact prime_107
  · decide

theorem prime_142867 : Nat.Prime 142867 := by
  apply certify 18 142867 2 [2, 3, 3, 7937]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7937
  · decide

theorem prime_142949 : Nat.Prime 142949 := by
  apply certify 18 142949 2 [2, 2, 13, 2749]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_2749
  · decide

theorem prime_143137 : Nat.Prime 143137 := by
  apply certify 18 143137 5 [2, 2, 2, 2, 2, 3, 3, 7, 71]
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
    · exact prime_7
    · exact prime_71
  · decide

theorem prime_143519 : Nat.Prime 143519 := by
  apply certify 18 143519 17 [2, 73, 983]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_73
    · exact prime_983
  · decide

theorem prime_143813 : Nat.Prime 143813 := by
  apply certify 18 143813 2 [2, 2, 157, 229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_157
    · exact prime_229
  · decide

theorem prime_144061 : Nat.Prime 144061 := by
  apply certify 18 144061 2 [2, 2, 3, 5, 7, 7, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
  · decide

theorem prime_144169 : Nat.Prime 144169 := by
  apply certify 18 144169 23 [2, 2, 2, 3, 6007]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_6007
  · decide

theorem prime_145121 : Nat.Prime 145121 := by
  apply certify 18 145121 3 [2, 2, 2, 2, 2, 5, 907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_907
  · decide

theorem prime_145417 : Nat.Prime 145417 := by
  apply certify 18 145417 5 [2, 2, 2, 3, 73, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_73
    · exact prime_83
  · decide

theorem prime_145721 : Nat.Prime 145721 := by
  apply certify 18 145721 3 [2, 2, 2, 5, 3643]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_3643
  · decide

theorem prime_145963 : Nat.Prime 145963 := by
  apply certify 18 145963 2 [2, 3, 3, 3, 3, 17, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_53
  · decide

theorem prime_146117 : Nat.Prime 146117 := by
  apply certify 18 146117 2 [2, 2, 36529]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_36529
  · decide

theorem prime_146249 : Nat.Prime 146249 := by
  apply certify 18 146249 3 [2, 2, 2, 101, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_101
    · exact prime_181
  · decide

theorem prime_146297 : Nat.Prime 146297 := by
  apply certify 18 146297 3 [2, 2, 2, 18287]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_18287
  · decide

theorem prime_146369 : Nat.Prime 146369 := by
  apply certify 18 146369 3 [2, 2, 2, 2, 2, 2, 2287]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2287
  · decide

theorem prime_146381 : Nat.Prime 146381 := by
  apply certify 18 146381 2 [2, 2, 5, 13, 563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_563
  · decide

theorem prime_147163 : Nat.Prime 147163 := by
  apply certify 18 147163 11 [2, 3, 24527]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_24527
  · decide

theorem prime_147377 : Nat.Prime 147377 := by
  apply certify 18 147377 3 [2, 2, 2, 2, 61, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_61
    · exact prime_151
  · decide

theorem prime_147661 : Nat.Prime 147661 := by
  apply certify 18 147661 7 [2, 2, 3, 5, 23, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_107
  · decide

theorem prime_148579 : Nat.Prime 148579 := by
  apply certify 18 148579 2 [2, 3, 24763]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_24763
  · decide

theorem prime_148861 : Nat.Prime 148861 := by
  apply certify 18 148861 6 [2, 2, 3, 3, 5, 827]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_827
  · decide

theorem prime_148891 : Nat.Prime 148891 := by
  apply certify 18 148891 2 [2, 3, 5, 7, 709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_709
  · decide

theorem prime_148927 : Nat.Prime 148927 := by
  apply certify 18 148927 3 [2, 3, 24821]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_24821
  · decide

theorem prime_148961 : Nat.Prime 148961 := by
  apply certify 18 148961 3 [2, 2, 2, 2, 2, 5, 7, 7, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_19
  · decide

theorem prime_149111 : Nat.Prime 149111 := by
  apply certify 18 149111 7 [2, 5, 13, 31, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_31
    · exact prime_37
  · decide

theorem prime_150107 : Nat.Prime 150107 := by
  apply certify 18 150107 5 [2, 11, 6823]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_6823
  · decide

theorem prime_150407 : Nat.Prime 150407 := by
  apply certify 18 150407 5 [2, 157, 479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_157
    · exact prime_479
  · decide

theorem prime_150889 : Nat.Prime 150889 := by
  apply certify 18 150889 11 [2, 2, 2, 3, 6287]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_6287
  · decide

theorem prime_151153 : Nat.Prime 151153 := by
  apply certify 18 151153 5 [2, 2, 2, 2, 3, 47, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_67
  · decide

theorem prime_151681 : Nat.Prime 151681 := by
  apply certify 18 151681 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 79]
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
    · exact prime_3
    · exact prime_5
    · exact prime_79
  · decide

theorem prime_151871 : Nat.Prime 151871 := by
  apply certify 18 151871 11 [2, 5, 15187]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_15187
  · decide

theorem prime_152851 : Nat.Prime 152851 := by
  apply certify 18 152851 3 [2, 3, 5, 5, 1019]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_1019
  · decide

theorem prime_152879 : Nat.Prime 152879 := by
  apply certify 18 152879 11 [2, 11, 6949]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_6949
  · decide

theorem prime_153343 : Nat.Prime 153343 := by
  apply certify 18 153343 5 [2, 3, 3, 7, 1217]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_1217
  · decide

theorem prime_154153 : Nat.Prime 154153 := by
  apply certify 18 154153 5 [2, 2, 2, 3, 3, 2141]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_2141
  · decide

theorem prime_154933 : Nat.Prime 154933 := by
  apply certify 18 154933 2 [2, 2, 3, 12911]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_12911
  · decide

theorem prime_155797 : Nat.Prime 155797 := by
  apply certify 18 155797 2 [2, 2, 3, 12983]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_12983
  · decide

theorem prime_156071 : Nat.Prime 156071 := by
  apply certify 18 156071 11 [2, 5, 15607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_15607
  · decide

theorem prime_156361 : Nat.Prime 156361 := by
  apply certify 18 156361 17 [2, 2, 2, 3, 5, 1303]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1303
  · decide

theorem prime_157057 : Nat.Prime 157057 := by
  apply certify 18 157057 10 [2, 2, 2, 2, 2, 2, 2, 3, 409]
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
    · exact prime_409
  · decide

theorem prime_157271 : Nat.Prime 157271 := by
  apply certify 18 157271 7 [2, 5, 15727]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_15727
  · decide

theorem prime_157907 : Nat.Prime 157907 := by
  apply certify 18 157907 2 [2, 7, 11279]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11279
  · decide

end OrdowskiPrimes.Supplement
