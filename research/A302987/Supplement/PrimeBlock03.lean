import PrimeBlock02

namespace OrdowskiPrimes.Supplement
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_13241 : Nat.Prime 13241 := by
  apply certify 14 13241 3 [2, 2, 2, 5, 331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_331
  · decide

theorem prime_13309 : Nat.Prime 13309 := by
  apply certify 14 13309 6 [2, 2, 3, 1109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1109
  · decide

theorem prime_13313 : Nat.Prime 13313 := by
  apply certify 14 13313 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13]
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
    · exact prime_2
    · exact prime_13
  · decide

theorem prime_13331 : Nat.Prime 13331 := by
  apply certify 14 13331 2 [2, 5, 31, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_43
  · decide

theorem prime_13339 : Nat.Prime 13339 := by
  apply certify 14 13339 2 [2, 3, 3, 3, 13, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_19
  · decide

theorem prime_13381 : Nat.Prime 13381 := by
  apply certify 14 13381 10 [2, 2, 3, 5, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_223
  · decide

theorem prime_13399 : Nat.Prime 13399 := by
  apply certify 14 13399 3 [2, 3, 7, 11, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_29
  · decide

theorem prime_13411 : Nat.Prime 13411 := by
  apply certify 14 13411 2 [2, 3, 3, 5, 149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_149
  · decide

theorem prime_13441 : Nat.Prime 13441 := by
  apply certify 14 13441 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7]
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
    · exact prime_7
  · decide

theorem prime_13451 : Nat.Prime 13451 := by
  apply certify 14 13451 2 [2, 5, 5, 269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_269
  · decide

theorem prime_13457 : Nat.Prime 13457 := by
  apply certify 14 13457 3 [2, 2, 2, 2, 29, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_29
    · exact prime_29
  · decide

theorem prime_13469 : Nat.Prime 13469 := by
  apply certify 14 13469 2 [2, 2, 7, 13, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_37
  · decide

theorem prime_13487 : Nat.Prime 13487 := by
  apply certify 14 13487 5 [2, 11, 613]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_613
  · decide

theorem prime_13513 : Nat.Prime 13513 := by
  apply certify 14 13513 5 [2, 2, 2, 3, 563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_563
  · decide

theorem prime_13613 : Nat.Prime 13613 := by
  apply certify 14 13613 2 [2, 2, 41, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_41
    · exact prime_83
  · decide

theorem prime_13619 : Nat.Prime 13619 := by
  apply certify 14 13619 2 [2, 11, 619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_619
  · decide

theorem prime_13633 : Nat.Prime 13633 := by
  apply certify 14 13633 5 [2, 2, 2, 2, 2, 2, 3, 71]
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
    · exact prime_71
  · decide

theorem prime_13649 : Nat.Prime 13649 := by
  apply certify 14 13649 3 [2, 2, 2, 2, 853]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_853
  · decide

theorem prime_13691 : Nat.Prime 13691 := by
  apply certify 14 13691 2 [2, 5, 37, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_37
    · exact prime_37
  · decide

theorem prime_13697 : Nat.Prime 13697 := by
  apply certify 14 13697 3 [2, 2, 2, 2, 2, 2, 2, 107]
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
    · exact prime_107
  · decide

theorem prime_13721 : Nat.Prime 13721 := by
  apply certify 14 13721 3 [2, 2, 2, 5, 7, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
  · decide

theorem prime_13723 : Nat.Prime 13723 := by
  apply certify 14 13723 2 [2, 3, 2287]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2287
  · decide

theorem prime_13751 : Nat.Prime 13751 := by
  apply certify 14 13751 11 [2, 5, 5, 5, 5, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_11
  · decide

theorem prime_13781 : Nat.Prime 13781 := by
  apply certify 14 13781 7 [2, 2, 5, 13, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_53
  · decide

theorem prime_13799 : Nat.Prime 13799 := by
  apply certify 14 13799 7 [2, 6899]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_6899
  · decide

theorem prime_13829 : Nat.Prime 13829 := by
  apply certify 14 13829 2 [2, 2, 3457]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3457
  · decide

theorem prime_13877 : Nat.Prime 13877 := by
  apply certify 14 13877 2 [2, 2, 3469]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3469
  · decide

theorem prime_13907 : Nat.Prime 13907 := by
  apply certify 14 13907 2 [2, 17, 409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_409
  · decide

theorem prime_13913 : Nat.Prime 13913 := by
  apply certify 14 13913 3 [2, 2, 2, 37, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_37
    · exact prime_47
  · decide

theorem prime_13921 : Nat.Prime 13921 := by
  apply certify 14 13921 7 [2, 2, 2, 2, 2, 3, 5, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29
  · decide

theorem prime_13933 : Nat.Prime 13933 := by
  apply certify 14 13933 2 [2, 2, 3, 3, 3, 3, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_43
  · decide

theorem prime_13963 : Nat.Prime 13963 := by
  apply certify 14 13963 3 [2, 3, 13, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_179
  · decide

theorem prime_13967 : Nat.Prime 13967 := by
  apply certify 14 13967 5 [2, 6983]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_6983
  · decide

theorem prime_14029 : Nat.Prime 14029 := by
  apply certify 14 14029 6 [2, 2, 3, 7, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_167
  · decide

theorem prime_14057 : Nat.Prime 14057 := by
  apply certify 14 14057 3 [2, 2, 2, 7, 251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_251
  · decide

theorem prime_14081 : Nat.Prime 14081 := by
  apply certify 14 14081 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 11]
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
    · exact prime_11
  · decide

theorem prime_14083 : Nat.Prime 14083 := by
  apply certify 14 14083 3 [2, 3, 2347]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2347
  · decide

theorem prime_14173 : Nat.Prime 14173 := by
  apply certify 14 14173 2 [2, 2, 3, 1181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1181
  · decide

theorem prime_14177 : Nat.Prime 14177 := by
  apply certify 14 14177 3 [2, 2, 2, 2, 2, 443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_443
  · decide

theorem prime_14197 : Nat.Prime 14197 := by
  apply certify 14 14197 11 [2, 2, 3, 7, 13, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_13
  · decide

theorem prime_14207 : Nat.Prime 14207 := by
  apply certify 14 14207 5 [2, 7103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_7103
  · decide

theorem prime_14341 : Nat.Prime 14341 := by
  apply certify 14 14341 2 [2, 2, 3, 5, 239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_239
  · decide

theorem prime_14369 : Nat.Prime 14369 := by
  apply certify 14 14369 3 [2, 2, 2, 2, 2, 449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_449
  · decide

theorem prime_14389 : Nat.Prime 14389 := by
  apply certify 14 14389 2 [2, 2, 3, 11, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_109
  · decide

theorem prime_14407 : Nat.Prime 14407 := by
  apply certify 14 14407 19 [2, 3, 7, 7, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
  · decide

theorem prime_14519 : Nat.Prime 14519 := by
  apply certify 14 14519 13 [2, 7, 17, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_61
  · decide

theorem prime_14549 : Nat.Prime 14549 := by
  apply certify 14 14549 2 [2, 2, 3637]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3637
  · decide

theorem prime_14621 : Nat.Prime 14621 := by
  apply certify 14 14621 2 [2, 2, 5, 17, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_43
  · decide

theorem prime_14633 : Nat.Prime 14633 := by
  apply certify 14 14633 3 [2, 2, 2, 31, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_59
  · decide

theorem prime_14713 : Nat.Prime 14713 := by
  apply certify 14 14713 5 [2, 2, 2, 3, 613]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_613
  · decide

theorem prime_14717 : Nat.Prime 14717 := by
  apply certify 14 14717 2 [2, 2, 13, 283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_283
  · decide

theorem prime_14723 : Nat.Prime 14723 := by
  apply certify 14 14723 2 [2, 17, 433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_433
  · decide

theorem prime_14779 : Nat.Prime 14779 := by
  apply certify 14 14779 3 [2, 3, 3, 821]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_821
  · decide

theorem prime_14783 : Nat.Prime 14783 := by
  apply certify 14 14783 5 [2, 19, 389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_389
  · decide

theorem prime_14831 : Nat.Prime 14831 := by
  apply certify 14 14831 11 [2, 5, 1483]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1483
  · decide

theorem prime_14869 : Nat.Prime 14869 := by
  apply certify 14 14869 2 [2, 2, 3, 3, 7, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_59
  · decide

theorem prime_14891 : Nat.Prime 14891 := by
  apply certify 14 14891 2 [2, 5, 1489]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1489
  · decide

theorem prime_14929 : Nat.Prime 14929 := by
  apply certify 14 14929 7 [2, 2, 2, 2, 3, 311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_311
  · decide

theorem prime_14951 : Nat.Prime 14951 := by
  apply certify 14 14951 19 [2, 5, 5, 13, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_23
  · decide

theorem prime_14983 : Nat.Prime 14983 := by
  apply certify 14 14983 3 [2, 3, 11, 227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_227
  · decide

theorem prime_15031 : Nat.Prime 15031 := by
  apply certify 14 15031 3 [2, 3, 3, 5, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_167
  · decide

theorem prime_15073 : Nat.Prime 15073 := by
  apply certify 14 15073 5 [2, 2, 2, 2, 2, 3, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_157
  · decide

theorem prime_15083 : Nat.Prime 15083 := by
  apply certify 14 15083 2 [2, 7541]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_7541
  · decide

theorem prime_15091 : Nat.Prime 15091 := by
  apply certify 14 15091 2 [2, 3, 5, 503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_503
  · decide

theorem prime_15131 : Nat.Prime 15131 := by
  apply certify 14 15131 2 [2, 5, 17, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_89
  · decide

theorem prime_15137 : Nat.Prime 15137 := by
  apply certify 14 15137 3 [2, 2, 2, 2, 2, 11, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_43
  · decide

theorem prime_15187 : Nat.Prime 15187 := by
  apply certify 14 15187 2 [2, 3, 2531]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2531
  · decide

theorem prime_15269 : Nat.Prime 15269 := by
  apply certify 14 15269 2 [2, 2, 11, 347]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_347
  · decide

theorem prime_15289 : Nat.Prime 15289 := by
  apply certify 14 15289 11 [2, 2, 2, 3, 7, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
  · decide

theorem prime_15329 : Nat.Prime 15329 := by
  apply certify 14 15329 3 [2, 2, 2, 2, 2, 479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_479
  · decide

theorem prime_15377 : Nat.Prime 15377 := by
  apply certify 14 15377 3 [2, 2, 2, 2, 31, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_31
  · decide

theorem prime_15443 : Nat.Prime 15443 := by
  apply certify 14 15443 2 [2, 7, 1103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1103
  · decide

theorem prime_15451 : Nat.Prime 15451 := by
  apply certify 14 15451 3 [2, 3, 5, 5, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_103
  · decide

theorem prime_15467 : Nat.Prime 15467 := by
  apply certify 14 15467 5 [2, 11, 19, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_19
    · exact prime_37
  · decide

theorem prime_15559 : Nat.Prime 15559 := by
  apply certify 14 15559 3 [2, 3, 2593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2593
  · decide

theorem prime_15581 : Nat.Prime 15581 := by
  apply certify 14 15581 2 [2, 2, 5, 19, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_41
  · decide

theorem prime_15607 : Nat.Prime 15607 := by
  apply certify 14 15607 3 [2, 3, 3, 3, 17, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_17
  · decide

theorem prime_15629 : Nat.Prime 15629 := by
  apply certify 14 15629 2 [2, 2, 3907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3907
  · decide

theorem prime_15727 : Nat.Prime 15727 := by
  apply certify 14 15727 3 [2, 3, 2621]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2621
  · decide

theorem prime_15731 : Nat.Prime 15731 := by
  apply certify 14 15731 2 [2, 5, 11, 11, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_13
  · decide

theorem prime_15739 : Nat.Prime 15739 := by
  apply certify 14 15739 2 [2, 3, 43, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_61
  · decide

theorem prime_15767 : Nat.Prime 15767 := by
  apply certify 14 15767 5 [2, 7883]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_7883
  · decide

theorem prime_15773 : Nat.Prime 15773 := by
  apply certify 14 15773 2 [2, 2, 3943]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3943
  · decide

theorem prime_15809 : Nat.Prime 15809 := by
  apply certify 14 15809 3 [2, 2, 2, 2, 2, 2, 13, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_19
  · decide

theorem prime_15817 : Nat.Prime 15817 := by
  apply certify 14 15817 5 [2, 2, 2, 3, 659]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_659
  · decide

theorem prime_15823 : Nat.Prime 15823 := by
  apply certify 14 15823 3 [2, 3, 3, 3, 293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_293
  · decide

theorem prime_15881 : Nat.Prime 15881 := by
  apply certify 14 15881 3 [2, 2, 2, 5, 397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_397
  · decide

theorem prime_15887 : Nat.Prime 15887 := by
  apply certify 14 15887 5 [2, 13, 13, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_13
    · exact prime_47
  · decide

theorem prime_15889 : Nat.Prime 15889 := by
  apply certify 14 15889 21 [2, 2, 2, 2, 3, 331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_331
  · decide

theorem prime_15937 : Nat.Prime 15937 := by
  apply certify 14 15937 7 [2, 2, 2, 2, 2, 2, 3, 83]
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
    · exact prime_83
  · decide

theorem prime_15959 : Nat.Prime 15959 := by
  apply certify 14 15959 11 [2, 79, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_79
    · exact prime_101
  · decide

theorem prime_15991 : Nat.Prime 15991 := by
  apply certify 14 15991 12 [2, 3, 5, 13, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_41
  · decide

theorem prime_16057 : Nat.Prime 16057 := by
  apply certify 14 16057 7 [2, 2, 2, 3, 3, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_223
  · decide

theorem prime_16097 : Nat.Prime 16097 := by
  apply certify 14 16097 3 [2, 2, 2, 2, 2, 503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_503
  · decide

theorem prime_16187 : Nat.Prime 16187 := by
  apply certify 14 16187 2 [2, 8093]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_8093
  · decide

theorem prime_16231 : Nat.Prime 16231 := by
  apply certify 14 16231 3 [2, 3, 5, 541]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_541
  · decide

theorem prime_16339 : Nat.Prime 16339 := by
  apply certify 14 16339 2 [2, 3, 7, 389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_389
  · decide

theorem prime_16349 : Nat.Prime 16349 := by
  apply certify 14 16349 2 [2, 2, 61, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_61
    · exact prime_67
  · decide

theorem prime_16369 : Nat.Prime 16369 := by
  apply certify 14 16369 7 [2, 2, 2, 2, 3, 11, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_31
  · decide

theorem prime_16381 : Nat.Prime 16381 := by
  apply certify 14 16381 2 [2, 2, 3, 3, 5, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
  · decide

theorem prime_16411 : Nat.Prime 16411 := by
  apply certify 15 16411 3 [2, 3, 5, 547]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_547
  · decide

theorem prime_16421 : Nat.Prime 16421 := by
  apply certify 15 16421 2 [2, 2, 5, 821]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_821
  · decide

theorem prime_16427 : Nat.Prime 16427 := by
  apply certify 15 16427 2 [2, 43, 191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_191
  · decide

theorem prime_16433 : Nat.Prime 16433 := by
  apply certify 15 16433 3 [2, 2, 2, 2, 13, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_79
  · decide

theorem prime_16451 : Nat.Prime 16451 := by
  apply certify 15 16451 7 [2, 5, 5, 7, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_47
  · decide

theorem prime_16481 : Nat.Prime 16481 := by
  apply certify 15 16481 6 [2, 2, 2, 2, 2, 5, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_103
  · decide

theorem prime_16487 : Nat.Prime 16487 := by
  apply certify 15 16487 5 [2, 8243]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_8243
  · decide

theorem prime_16529 : Nat.Prime 16529 := by
  apply certify 15 16529 3 [2, 2, 2, 2, 1033]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1033
  · decide

theorem prime_16553 : Nat.Prime 16553 := by
  apply certify 15 16553 3 [2, 2, 2, 2069]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2069
  · decide

theorem prime_16573 : Nat.Prime 16573 := by
  apply certify 15 16573 2 [2, 2, 3, 1381]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1381
  · decide

theorem prime_16603 : Nat.Prime 16603 := by
  apply certify 15 16603 2 [2, 3, 2767]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2767
  · decide

theorem prime_16651 : Nat.Prime 16651 := by
  apply certify 15 16651 2 [2, 3, 3, 5, 5, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_37
  · decide

theorem prime_16673 : Nat.Prime 16673 := by
  apply certify 15 16673 3 [2, 2, 2, 2, 2, 521]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_521
  · decide

theorem prime_16693 : Nat.Prime 16693 := by
  apply certify 15 16693 2 [2, 2, 3, 13, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_107
  · decide

theorem prime_16763 : Nat.Prime 16763 := by
  apply certify 15 16763 2 [2, 17, 17, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_17
    · exact prime_29
  · decide

theorem prime_16823 : Nat.Prime 16823 := by
  apply certify 15 16823 5 [2, 13, 647]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_647
  · decide

theorem prime_16831 : Nat.Prime 16831 := by
  apply certify 15 16831 6 [2, 3, 3, 5, 11, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_17
  · decide

theorem prime_16889 : Nat.Prime 16889 := by
  apply certify 15 16889 3 [2, 2, 2, 2111]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2111
  · decide

theorem prime_16979 : Nat.Prime 16979 := by
  apply certify 15 16979 2 [2, 13, 653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_653
  · decide

theorem prime_16981 : Nat.Prime 16981 := by
  apply certify 15 16981 2 [2, 2, 3, 5, 283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_283
  · decide

theorem prime_16993 : Nat.Prime 16993 := by
  apply certify 15 16993 10 [2, 2, 2, 2, 2, 3, 3, 59]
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
    · exact prime_59
  · decide

theorem prime_17047 : Nat.Prime 17047 := by
  apply certify 15 17047 3 [2, 3, 3, 947]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_947
  · decide

theorem prime_17107 : Nat.Prime 17107 := by
  apply certify 15 17107 3 [2, 3, 2851]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2851
  · decide

theorem prime_17117 : Nat.Prime 17117 := by
  apply certify 15 17117 3 [2, 2, 11, 389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_389
  · decide

theorem prime_17191 : Nat.Prime 17191 := by
  apply certify 15 17191 3 [2, 3, 3, 5, 191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_191
  · decide

theorem prime_17257 : Nat.Prime 17257 := by
  apply certify 15 17257 5 [2, 2, 2, 3, 719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_719
  · decide

theorem prime_17333 : Nat.Prime 17333 := by
  apply certify 15 17333 2 [2, 2, 7, 619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_619
  · decide

theorem prime_17341 : Nat.Prime 17341 := by
  apply certify 15 17341 6 [2, 2, 3, 5, 17, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_17
  · decide

theorem prime_17419 : Nat.Prime 17419 := by
  apply certify 15 17419 3 [2, 3, 2903]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2903
  · decide

theorem prime_17491 : Nat.Prime 17491 := by
  apply certify 15 17491 3 [2, 3, 5, 11, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_53
  · decide

theorem prime_17509 : Nat.Prime 17509 := by
  apply certify 15 17509 2 [2, 2, 3, 1459]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1459
  · decide

theorem prime_17597 : Nat.Prime 17597 := by
  apply certify 15 17597 2 [2, 2, 53, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_53
    · exact prime_83
  · decide

theorem prime_17599 : Nat.Prime 17599 := by
  apply certify 15 17599 6 [2, 3, 7, 419]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_419
  · decide

theorem prime_17681 : Nat.Prime 17681 := by
  apply certify 15 17681 3 [2, 2, 2, 2, 5, 13, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_17
  · decide

theorem prime_17729 : Nat.Prime 17729 := by
  apply certify 15 17729 3 [2, 2, 2, 2, 2, 2, 277]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_277
  · decide

theorem prime_17749 : Nat.Prime 17749 := by
  apply certify 15 17749 2 [2, 2, 3, 3, 17, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_29
  · decide

theorem prime_17959 : Nat.Prime 17959 := by
  apply certify 15 17959 6 [2, 3, 41, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_73
  · decide

theorem prime_17977 : Nat.Prime 17977 := by
  apply certify 15 17977 5 [2, 2, 2, 3, 7, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_107
  · decide

theorem prime_18047 : Nat.Prime 18047 := by
  apply certify 15 18047 5 [2, 7, 1289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1289
  · decide

theorem prime_18127 : Nat.Prime 18127 := by
  apply certify 15 18127 3 [2, 3, 3, 19, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_19
    · exact prime_53
  · decide

theorem prime_18131 : Nat.Prime 18131 := by
  apply certify 15 18131 7 [2, 5, 7, 7, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_37
  · decide

theorem prime_18191 : Nat.Prime 18191 := by
  apply certify 15 18191 29 [2, 5, 17, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_107
  · decide

theorem prime_18211 : Nat.Prime 18211 := by
  apply certify 15 18211 7 [2, 3, 5, 607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_607
  · decide

theorem prime_18287 : Nat.Prime 18287 := by
  apply certify 15 18287 5 [2, 41, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_223
  · decide

theorem prime_18289 : Nat.Prime 18289 := by
  apply certify 15 18289 13 [2, 2, 2, 2, 3, 3, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_127
  · decide

theorem prime_18311 : Nat.Prime 18311 := by
  apply certify 15 18311 13 [2, 5, 1831]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1831
  · decide

theorem prime_18313 : Nat.Prime 18313 := by
  apply certify 15 18313 10 [2, 2, 2, 3, 7, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_109
  · decide

theorem prime_18371 : Nat.Prime 18371 := by
  apply certify 15 18371 11 [2, 5, 11, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_167
  · decide

theorem prime_18433 : Nat.Prime 18433 := by
  apply certify 15 18433 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact prime_3
    · exact prime_3
  · decide

theorem prime_18457 : Nat.Prime 18457 := by
  apply certify 15 18457 5 [2, 2, 2, 3, 769]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_769
  · decide

theorem prime_18521 : Nat.Prime 18521 := by
  apply certify 15 18521 3 [2, 2, 2, 5, 463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_463
  · decide

theorem prime_18583 : Nat.Prime 18583 := by
  apply certify 15 18583 3 [2, 3, 19, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_163
  · decide

theorem prime_18671 : Nat.Prime 18671 := by
  apply certify 15 18671 7 [2, 5, 1867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1867
  · decide

theorem prime_18719 : Nat.Prime 18719 := by
  apply certify 15 18719 7 [2, 7, 7, 191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_191
  · decide

theorem prime_18917 : Nat.Prime 18917 := by
  apply certify 15 18917 2 [2, 2, 4729]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_4729
  · decide

theorem prime_18959 : Nat.Prime 18959 := by
  apply certify 15 18959 13 [2, 9479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_9479
  · decide

theorem prime_19037 : Nat.Prime 19037 := by
  apply certify 15 19037 2 [2, 2, 4759]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_4759
  · decide

theorem prime_19079 : Nat.Prime 19079 := by
  apply certify 15 19079 7 [2, 9539]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_9539
  · decide

theorem prime_19121 : Nat.Prime 19121 := by
  apply certify 15 19121 6 [2, 2, 2, 2, 5, 239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_239
  · decide

theorem prime_19163 : Nat.Prime 19163 := by
  apply certify 15 19163 2 [2, 11, 13, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_13
    · exact prime_67
  · decide

theorem prime_19183 : Nat.Prime 19183 := by
  apply certify 15 19183 3 [2, 3, 23, 139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_139
  · decide

theorem prime_19211 : Nat.Prime 19211 := by
  apply certify 15 19211 6 [2, 5, 17, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_113
  · decide

theorem prime_19231 : Nat.Prime 19231 := by
  apply certify 15 19231 6 [2, 3, 5, 641]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_641
  · decide

theorem prime_19237 : Nat.Prime 19237 := by
  apply certify 15 19237 2 [2, 2, 3, 7, 229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_229
  · decide

theorem prime_19267 : Nat.Prime 19267 := by
  apply certify 15 19267 3 [2, 3, 13, 13, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_13
    · exact prime_19
  · decide

theorem prime_19319 : Nat.Prime 19319 := by
  apply certify 15 19319 11 [2, 13, 743]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_743
  · decide

theorem prime_19333 : Nat.Prime 19333 := by
  apply certify 15 19333 2 [2, 2, 3, 3, 3, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_179
  · decide

theorem prime_19381 : Nat.Prime 19381 := by
  apply certify 15 19381 7 [2, 2, 3, 5, 17, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_19
  · decide

theorem prime_19387 : Nat.Prime 19387 := by
  apply certify 15 19387 2 [2, 3, 3, 3, 359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_359
  · decide

theorem prime_19403 : Nat.Prime 19403 := by
  apply certify 15 19403 2 [2, 89, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_89
    · exact prime_109
  · decide

theorem prime_19421 : Nat.Prime 19421 := by
  apply certify 15 19421 3 [2, 2, 5, 971]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_971
  · decide

theorem prime_19429 : Nat.Prime 19429 := by
  apply certify 15 19429 6 [2, 2, 3, 1619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1619
  · decide

theorem prime_19457 : Nat.Prime 19457 := by
  apply certify 15 19457 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19]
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
    · exact prime_2
    · exact prime_19
  · decide

theorem prime_19469 : Nat.Prime 19469 := by
  apply certify 15 19469 2 [2, 2, 31, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_157
  · decide

theorem prime_19477 : Nat.Prime 19477 := by
  apply certify 15 19477 6 [2, 2, 3, 3, 541]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_541
  · decide

theorem prime_19543 : Nat.Prime 19543 := by
  apply certify 15 19543 3 [2, 3, 3257]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3257
  · decide

theorem prime_19553 : Nat.Prime 19553 := by
  apply certify 15 19553 3 [2, 2, 2, 2, 2, 13, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_47
  · decide

theorem prime_19559 : Nat.Prime 19559 := by
  apply certify 15 19559 13 [2, 7, 11, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_127
  · decide

theorem prime_19583 : Nat.Prime 19583 := by
  apply certify 15 19583 5 [2, 9791]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_9791
  · decide

theorem prime_19681 : Nat.Prime 19681 := by
  apply certify 15 19681 11 [2, 2, 2, 2, 2, 3, 5, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_41
  · decide

theorem prime_19717 : Nat.Prime 19717 := by
  apply certify 15 19717 2 [2, 2, 3, 31, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_53
  · decide

theorem prime_19753 : Nat.Prime 19753 := by
  apply certify 15 19753 5 [2, 2, 2, 3, 823]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_823
  · decide

theorem prime_19843 : Nat.Prime 19843 := by
  apply certify 15 19843 19 [2, 3, 3307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3307
  · decide

theorem prime_19991 : Nat.Prime 19991 := by
  apply certify 15 19991 11 [2, 5, 1999]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1999
  · decide

theorem prime_19997 : Nat.Prime 19997 := by
  apply certify 15 19997 2 [2, 2, 4999]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_4999
  · decide

theorem prime_20101 : Nat.Prime 20101 := by
  apply certify 15 20101 6 [2, 2, 3, 5, 5, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_67
  · decide

theorem prime_20183 : Nat.Prime 20183 := by
  apply certify 15 20183 5 [2, 10091]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_10091
  · decide

theorem prime_20219 : Nat.Prime 20219 := by
  apply certify 15 20219 2 [2, 11, 919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_919
  · decide

theorem prime_20249 : Nat.Prime 20249 := by
  apply certify 15 20249 3 [2, 2, 2, 2531]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2531
  · decide

theorem prime_20287 : Nat.Prime 20287 := by
  apply certify 15 20287 5 [2, 3, 3, 7, 7, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_23
  · decide

theorem prime_20323 : Nat.Prime 20323 := by
  apply certify 15 20323 2 [2, 3, 3, 1129]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1129
  · decide

theorem prime_20347 : Nat.Prime 20347 := by
  apply certify 15 20347 3 [2, 3, 3391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3391
  · decide

theorem prime_20393 : Nat.Prime 20393 := by
  apply certify 15 20393 3 [2, 2, 2, 2549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2549
  · decide

theorem prime_20399 : Nat.Prime 20399 := by
  apply certify 15 20399 7 [2, 7, 31, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_31
    · exact prime_47
  · decide

theorem prime_20411 : Nat.Prime 20411 := by
  apply certify 15 20411 6 [2, 5, 13, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_157
  · decide

theorem prime_20441 : Nat.Prime 20441 := by
  apply certify 15 20441 3 [2, 2, 2, 5, 7, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_73
  · decide

theorem prime_20507 : Nat.Prime 20507 := by
  apply certify 15 20507 2 [2, 10253]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_10253
  · decide

theorem prime_20509 : Nat.Prime 20509 := by
  apply certify 15 20509 2 [2, 2, 3, 1709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1709
  · decide

theorem prime_20551 : Nat.Prime 20551 := by
  apply certify 15 20551 3 [2, 3, 5, 5, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_137
  · decide

theorem prime_20627 : Nat.Prime 20627 := by
  apply certify 15 20627 2 [2, 10313]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_10313
  · decide

theorem prime_20681 : Nat.Prime 20681 := by
  apply certify 15 20681 3 [2, 2, 2, 5, 11, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_47
  · decide

theorem prime_20693 : Nat.Prime 20693 := by
  apply certify 15 20693 2 [2, 2, 7, 739]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_739
  · decide

theorem prime_20753 : Nat.Prime 20753 := by
  apply certify 15 20753 3 [2, 2, 2, 2, 1297]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1297
  · decide

theorem prime_20887 : Nat.Prime 20887 := by
  apply certify 15 20887 3 [2, 3, 59, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_59
    · exact prime_59
  · decide

theorem prime_20897 : Nat.Prime 20897 := by
  apply certify 15 20897 3 [2, 2, 2, 2, 2, 653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_653
  · decide

theorem prime_20929 : Nat.Prime 20929 := by
  apply certify 15 20929 7 [2, 2, 2, 2, 2, 2, 3, 109]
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
    · exact prime_109
  · decide

theorem prime_21101 : Nat.Prime 21101 := by
  apply certify 15 21101 2 [2, 2, 5, 5, 211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_211
  · decide

theorem prime_21121 : Nat.Prime 21121 := by
  apply certify 15 21121 19 [2, 2, 2, 2, 2, 2, 2, 3, 5, 11]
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
    · exact prime_11
  · decide

theorem prime_21179 : Nat.Prime 21179 := by
  apply certify 15 21179 2 [2, 10589]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_10589
  · decide

theorem prime_21187 : Nat.Prime 21187 := by
  apply certify 15 21187 2 [2, 3, 3, 11, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_107
  · decide

theorem prime_21341 : Nat.Prime 21341 := by
  apply certify 15 21341 2 [2, 2, 5, 11, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_97
  · decide

theorem prime_21377 : Nat.Prime 21377 := by
  apply certify 15 21377 3 [2, 2, 2, 2, 2, 2, 2, 167]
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
    · exact prime_167
  · decide

theorem prime_21433 : Nat.Prime 21433 := by
  apply certify 15 21433 5 [2, 2, 2, 3, 19, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_47
  · decide

theorem prime_21481 : Nat.Prime 21481 := by
  apply certify 15 21481 13 [2, 2, 2, 3, 5, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_179
  · decide

theorem prime_21503 : Nat.Prime 21503 := by
  apply certify 15 21503 5 [2, 13, 827]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_827
  · decide

theorem prime_21517 : Nat.Prime 21517 := by
  apply certify 15 21517 5 [2, 2, 3, 11, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_163
  · decide

theorem prime_21563 : Nat.Prime 21563 := by
  apply certify 15 21563 2 [2, 10781]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_10781
  · decide

theorem prime_21569 : Nat.Prime 21569 := by
  apply certify 15 21569 3 [2, 2, 2, 2, 2, 2, 337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_337
  · decide

theorem prime_21647 : Nat.Prime 21647 := by
  apply certify 15 21647 5 [2, 79, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_79
    · exact prime_137
  · decide

theorem prime_21661 : Nat.Prime 21661 := by
  apply certify 15 21661 2 [2, 2, 3, 5, 19, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_19
  · decide

theorem prime_21991 : Nat.Prime 21991 := by
  apply certify 15 21991 3 [2, 3, 5, 733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_733
  · decide

theorem prime_21997 : Nat.Prime 21997 := by
  apply certify 15 21997 7 [2, 2, 3, 3, 13, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_47
  · decide

theorem prime_22013 : Nat.Prime 22013 := by
  apply certify 15 22013 2 [2, 2, 5503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5503
  · decide

theorem prime_22027 : Nat.Prime 22027 := by
  apply certify 15 22027 3 [2, 3, 3671]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3671
  · decide

theorem prime_22051 : Nat.Prime 22051 := by
  apply certify 15 22051 3 [2, 3, 3, 5, 5, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
  · decide

theorem prime_22091 : Nat.Prime 22091 := by
  apply certify 15 22091 2 [2, 5, 47, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_47
    · exact prime_47
  · decide

theorem prime_22093 : Nat.Prime 22093 := by
  apply certify 15 22093 6 [2, 2, 3, 7, 263]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_263
  · decide

theorem prime_22123 : Nat.Prime 22123 := by
  apply certify 15 22123 2 [2, 3, 3, 1229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1229
  · decide

theorem prime_22159 : Nat.Prime 22159 := by
  apply certify 15 22159 6 [2, 3, 3, 1231]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1231
  · decide

theorem prime_22277 : Nat.Prime 22277 := by
  apply certify 15 22277 2 [2, 2, 5569]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5569
  · decide

theorem prime_22291 : Nat.Prime 22291 := by
  apply certify 15 22291 3 [2, 3, 5, 743]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_743
  · decide

theorem prime_22343 : Nat.Prime 22343 := by
  apply certify 15 22343 5 [2, 11171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_11171
  · decide

theorem prime_22349 : Nat.Prime 22349 := by
  apply certify 15 22349 2 [2, 2, 37, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_37
    · exact prime_151
  · decide

theorem prime_22381 : Nat.Prime 22381 := by
  apply certify 15 22381 10 [2, 2, 3, 5, 373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_373
  · decide

theorem prime_22697 : Nat.Prime 22697 := by
  apply certify 15 22697 3 [2, 2, 2, 2837]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2837
  · decide

theorem prime_22717 : Nat.Prime 22717 := by
  apply certify 15 22717 2 [2, 2, 3, 3, 631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_631
  · decide

theorem prime_22787 : Nat.Prime 22787 := by
  apply certify 15 22787 2 [2, 11393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_11393
  · decide

theorem prime_22807 : Nat.Prime 22807 := by
  apply certify 15 22807 3 [2, 3, 3, 7, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_181
  · decide

theorem prime_22859 : Nat.Prime 22859 := by
  apply certify 15 22859 2 [2, 11, 1039]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_1039
  · decide

theorem prime_22871 : Nat.Prime 22871 := by
  apply certify 15 22871 7 [2, 5, 2287]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_2287
  · decide

theorem prime_22907 : Nat.Prime 22907 := by
  apply certify 15 22907 5 [2, 13, 881]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_881
  · decide

theorem prime_22937 : Nat.Prime 22937 := by
  apply certify 15 22937 3 [2, 2, 2, 47, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_47
    · exact prime_61
  · decide

theorem prime_22963 : Nat.Prime 22963 := by
  apply certify 15 22963 3 [2, 3, 43, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_89
  · decide

theorem prime_23099 : Nat.Prime 23099 := by
  apply certify 15 23099 2 [2, 11549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_11549
  · decide

theorem prime_23197 : Nat.Prime 23197 := by
  apply certify 15 23197 2 [2, 2, 3, 1933]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1933
  · decide

theorem prime_23227 : Nat.Prime 23227 := by
  apply certify 15 23227 3 [2, 3, 7, 7, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_79
  · decide

theorem prime_23417 : Nat.Prime 23417 := by
  apply certify 15 23417 3 [2, 2, 2, 2927]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2927
  · decide

theorem prime_23447 : Nat.Prime 23447 := by
  apply certify 15 23447 5 [2, 19, 617]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_617
  · decide

theorem prime_23473 : Nat.Prime 23473 := by
  apply certify 15 23473 5 [2, 2, 2, 2, 3, 3, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_163
  · decide

theorem prime_23531 : Nat.Prime 23531 := by
  apply certify 15 23531 2 [2, 5, 13, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_181
  · decide

theorem prime_23539 : Nat.Prime 23539 := by
  apply certify 15 23539 2 [2, 3, 3923]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3923
  · decide

theorem prime_23567 : Nat.Prime 23567 := by
  apply certify 15 23567 5 [2, 11783]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_11783
  · decide

theorem prime_23669 : Nat.Prime 23669 := by
  apply certify 15 23669 2 [2, 2, 61, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_61
    · exact prime_97
  · decide

theorem prime_23747 : Nat.Prime 23747 := by
  apply certify 15 23747 2 [2, 31, 383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_383
  · decide

theorem prime_23761 : Nat.Prime 23761 := by
  apply certify 15 23761 7 [2, 2, 2, 2, 3, 3, 3, 5, 11]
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
    · exact prime_5
    · exact prime_11
  · decide

theorem prime_23767 : Nat.Prime 23767 := by
  apply certify 15 23767 3 [2, 3, 17, 233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_233
  · decide

theorem prime_23789 : Nat.Prime 23789 := by
  apply certify 15 23789 2 [2, 2, 19, 313]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_313
  · decide

theorem prime_23813 : Nat.Prime 23813 := by
  apply certify 15 23813 2 [2, 2, 5953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5953
  · decide

theorem prime_23873 : Nat.Prime 23873 := by
  apply certify 15 23873 3 [2, 2, 2, 2, 2, 2, 373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_373
  · decide

theorem prime_23957 : Nat.Prime 23957 := by
  apply certify 15 23957 2 [2, 2, 53, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_53
    · exact prime_113
  · decide

theorem prime_23981 : Nat.Prime 23981 := by
  apply certify 15 23981 3 [2, 2, 5, 11, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_109
  · decide

theorem prime_23993 : Nat.Prime 23993 := by
  apply certify 15 23993 3 [2, 2, 2, 2999]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2999
  · decide

theorem prime_24029 : Nat.Prime 24029 := by
  apply certify 15 24029 2 [2, 2, 6007]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_6007
  · decide

theorem prime_24043 : Nat.Prime 24043 := by
  apply certify 15 24043 2 [2, 3, 4007]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4007
  · decide

theorem prime_24091 : Nat.Prime 24091 := by
  apply certify 15 24091 7 [2, 3, 5, 11, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_73
  · decide

theorem prime_24109 : Nat.Prime 24109 := by
  apply certify 15 24109 2 [2, 2, 3, 7, 7, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_41
  · decide

theorem prime_24113 : Nat.Prime 24113 := by
  apply certify 15 24113 3 [2, 2, 2, 2, 11, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_137
  · decide

theorem prime_24229 : Nat.Prime 24229 := by
  apply certify 15 24229 2 [2, 2, 3, 3, 673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_673
  · decide

theorem prime_24239 : Nat.Prime 24239 := by
  apply certify 15 24239 13 [2, 12119]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_12119
  · decide

theorem prime_24251 : Nat.Prime 24251 := by
  apply certify 15 24251 6 [2, 5, 5, 5, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_97
  · decide

theorem prime_24281 : Nat.Prime 24281 := by
  apply certify 15 24281 3 [2, 2, 2, 5, 607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_607
  · decide

theorem prime_24391 : Nat.Prime 24391 := by
  apply certify 15 24391 3 [2, 3, 3, 5, 271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_271
  · decide

theorem prime_24419 : Nat.Prime 24419 := by
  apply certify 15 24419 2 [2, 29, 421]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_421
  · decide

theorem prime_24527 : Nat.Prime 24527 := by
  apply certify 15 24527 5 [2, 12263]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_12263
  · decide

theorem prime_24547 : Nat.Prime 24547 := by
  apply certify 15 24547 2 [2, 3, 4091]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4091
  · decide

theorem prime_24683 : Nat.Prime 24683 := by
  apply certify 15 24683 2 [2, 7, 41, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_41
    · exact prime_43
  · decide

theorem prime_24763 : Nat.Prime 24763 := by
  apply certify 15 24763 2 [2, 3, 4127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4127
  · decide

theorem prime_24767 : Nat.Prime 24767 := by
  apply certify 15 24767 5 [2, 7, 29, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_29
    · exact prime_61
  · decide

theorem prime_24793 : Nat.Prime 24793 := by
  apply certify 15 24793 5 [2, 2, 2, 3, 1033]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1033
  · decide

theorem prime_24821 : Nat.Prime 24821 := by
  apply certify 15 24821 2 [2, 2, 5, 17, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_73
  · decide

theorem prime_25013 : Nat.Prime 25013 := by
  apply certify 15 25013 2 [2, 2, 13, 13, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_13
    · exact prime_37
  · decide

theorem prime_25073 : Nat.Prime 25073 := by
  apply certify 15 25073 3 [2, 2, 2, 2, 1567]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1567
  · decide

theorem prime_25183 : Nat.Prime 25183 := by
  apply certify 15 25183 5 [2, 3, 3, 1399]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1399
  · decide

theorem prime_25237 : Nat.Prime 25237 := by
  apply certify 15 25237 2 [2, 2, 3, 3, 701]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_701
  · decide

theorem prime_25253 : Nat.Prime 25253 := by
  apply certify 15 25253 2 [2, 2, 59, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_59
    · exact prime_107
  · decide

theorem prime_25261 : Nat.Prime 25261 := by
  apply certify 15 25261 7 [2, 2, 3, 5, 421]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_421
  · decide

theorem prime_25309 : Nat.Prime 25309 := by
  apply certify 15 25309 13 [2, 2, 3, 3, 19, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_19
    · exact prime_37
  · decide

theorem prime_25423 : Nat.Prime 25423 := by
  apply certify 15 25423 3 [2, 3, 19, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_223
  · decide

theorem prime_25447 : Nat.Prime 25447 := by
  apply certify 15 25447 3 [2, 3, 4241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4241
  · decide

theorem prime_25609 : Nat.Prime 25609 := by
  apply certify 15 25609 7 [2, 2, 2, 3, 11, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_97
  · decide

theorem prime_25621 : Nat.Prime 25621 := by
  apply certify 15 25621 10 [2, 2, 3, 5, 7, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_61
  · decide

theorem prime_25639 : Nat.Prime 25639 := by
  apply certify 15 25639 3 [2, 3, 4273]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4273
  · decide

theorem prime_25717 : Nat.Prime 25717 := by
  apply certify 15 25717 2 [2, 2, 3, 2143]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2143
  · decide

theorem prime_25759 : Nat.Prime 25759 := by
  apply certify 15 25759 3 [2, 3, 3, 3, 3, 3, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_53
  · decide

theorem prime_25819 : Nat.Prime 25819 := by
  apply certify 15 25819 3 [2, 3, 13, 331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_331
  · decide

theorem prime_25841 : Nat.Prime 25841 := by
  apply certify 15 25841 3 [2, 2, 2, 2, 5, 17, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_19
  · decide

theorem prime_25913 : Nat.Prime 25913 := by
  apply certify 15 25913 3 [2, 2, 2, 41, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_41
    · exact prime_79
  · decide

theorem prime_25931 : Nat.Prime 25931 := by
  apply certify 15 25931 2 [2, 5, 2593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_2593
  · decide

theorem prime_26021 : Nat.Prime 26021 := by
  apply certify 15 26021 2 [2, 2, 5, 1301]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_1301
  · decide

theorem prime_26177 : Nat.Prime 26177 := by
  apply certify 15 26177 3 [2, 2, 2, 2, 2, 2, 409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_409
  · decide

theorem prime_26249 : Nat.Prime 26249 := by
  apply certify 15 26249 3 [2, 2, 2, 17, 193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_193
  · decide

theorem prime_26263 : Nat.Prime 26263 := by
  apply certify 15 26263 3 [2, 3, 3, 1459]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1459
  · decide

theorem prime_26267 : Nat.Prime 26267 := by
  apply certify 15 26267 2 [2, 23, 571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_571
  · decide

theorem prime_26387 : Nat.Prime 26387 := by
  apply certify 15 26387 2 [2, 79, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_79
    · exact prime_167
  · decide

theorem prime_26393 : Nat.Prime 26393 := by
  apply certify 15 26393 3 [2, 2, 2, 3299]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3299
  · decide

theorem prime_26431 : Nat.Prime 26431 := by
  apply certify 15 26431 3 [2, 3, 5, 881]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_881
  · decide

theorem prime_26489 : Nat.Prime 26489 := by
  apply certify 15 26489 3 [2, 2, 2, 7, 11, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_43
  · decide

theorem prime_26557 : Nat.Prime 26557 := by
  apply certify 15 26557 2 [2, 2, 3, 2213]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2213
  · decide

theorem prime_26813 : Nat.Prime 26813 := by
  apply certify 15 26813 2 [2, 2, 6703]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_6703
  · decide

theorem prime_26893 : Nat.Prime 26893 := by
  apply certify 15 26893 5 [2, 2, 3, 3, 3, 3, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_83
  · decide

theorem prime_26903 : Nat.Prime 26903 := by
  apply certify 15 26903 5 [2, 13451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_13451
  · decide

theorem prime_26921 : Nat.Prime 26921 := by
  apply certify 15 26921 13 [2, 2, 2, 5, 673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_673
  · decide

theorem prime_26953 : Nat.Prime 26953 := by
  apply certify 15 26953 7 [2, 2, 2, 3, 1123]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1123
  · decide

theorem prime_27043 : Nat.Prime 27043 := by
  apply certify 15 27043 2 [2, 3, 4507]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4507
  · decide

theorem prime_27077 : Nat.Prime 27077 := by
  apply certify 15 27077 2 [2, 2, 7, 967]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_967
  · decide

theorem prime_27271 : Nat.Prime 27271 := by
  apply certify 15 27271 6 [2, 3, 3, 3, 5, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_101
  · decide

theorem prime_27299 : Nat.Prime 27299 := by
  apply certify 15 27299 2 [2, 13649]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_13649
  · decide

theorem prime_27431 : Nat.Prime 27431 := by
  apply certify 15 27431 17 [2, 5, 13, 211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_211
  · decide

theorem prime_27541 : Nat.Prime 27541 := by
  apply certify 15 27541 19 [2, 2, 3, 3, 3, 3, 5, 17]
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
    · exact prime_17
  · decide

theorem prime_27617 : Nat.Prime 27617 := by
  apply certify 15 27617 3 [2, 2, 2, 2, 2, 863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_863
  · decide

theorem prime_27647 : Nat.Prime 27647 := by
  apply certify 15 27647 5 [2, 23, 601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_601
  · decide

theorem prime_27653 : Nat.Prime 27653 := by
  apply certify 15 27653 2 [2, 2, 31, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_223
  · decide

theorem prime_27673 : Nat.Prime 27673 := by
  apply certify 15 27673 11 [2, 2, 2, 3, 1153]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1153
  · decide

theorem prime_27697 : Nat.Prime 27697 := by
  apply certify 15 27697 5 [2, 2, 2, 2, 3, 577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_577
  · decide

theorem prime_27763 : Nat.Prime 27763 := by
  apply certify 15 27763 3 [2, 3, 7, 661]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_661
  · decide

theorem prime_27799 : Nat.Prime 27799 := by
  apply certify 15 27799 7 [2, 3, 41, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_113
  · decide

theorem prime_27827 : Nat.Prime 27827 := by
  apply certify 15 27827 2 [2, 13913]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_13913
  · decide

theorem prime_27847 : Nat.Prime 27847 := by
  apply certify 15 27847 6 [2, 3, 3, 7, 13, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_17
  · decide

theorem prime_27983 : Nat.Prime 27983 := by
  apply certify 15 27983 5 [2, 17, 823]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_823
  · decide

theorem prime_28057 : Nat.Prime 28057 := by
  apply certify 15 28057 5 [2, 2, 2, 3, 7, 167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_167
  · decide

theorem prime_28069 : Nat.Prime 28069 := by
  apply certify 15 28069 7 [2, 2, 3, 2339]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2339
  · decide

theorem prime_28099 : Nat.Prime 28099 := by
  apply certify 15 28099 2 [2, 3, 3, 7, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_223
  · decide

theorem prime_28163 : Nat.Prime 28163 := by
  apply certify 15 28163 2 [2, 14081]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_14081
  · decide

theorem prime_28181 : Nat.Prime 28181 := by
  apply certify 15 28181 2 [2, 2, 5, 1409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_1409
  · decide

theorem prime_28183 : Nat.Prime 28183 := by
  apply certify 15 28183 3 [2, 3, 7, 11, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_61
  · decide

theorem prime_28297 : Nat.Prime 28297 := by
  apply certify 15 28297 5 [2, 2, 2, 3, 3, 3, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_131
  · decide

theorem prime_28309 : Nat.Prime 28309 := by
  apply certify 15 28309 2 [2, 2, 3, 7, 337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_337
  · decide

theorem prime_28619 : Nat.Prime 28619 := by
  apply certify 15 28619 2 [2, 41, 349]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_349
  · decide

theorem prime_28657 : Nat.Prime 28657 := by
  apply certify 15 28657 5 [2, 2, 2, 2, 3, 3, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_199
  · decide

theorem prime_28669 : Nat.Prime 28669 := by
  apply certify 15 28669 6 [2, 2, 3, 2389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2389
  · decide

theorem prime_28687 : Nat.Prime 28687 := by
  apply certify 15 28687 6 [2, 3, 7, 683]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_683
  · decide

theorem prime_28697 : Nat.Prime 28697 := by
  apply certify 15 28697 3 [2, 2, 2, 17, 211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_211
  · decide

theorem prime_28723 : Nat.Prime 28723 := by
  apply certify 15 28723 2 [2, 3, 4787]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4787
  · decide

theorem prime_28751 : Nat.Prime 28751 := by
  apply certify 15 28751 14 [2, 5, 5, 5, 5, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_23
  · decide

theorem prime_28789 : Nat.Prime 28789 := by
  apply certify 15 28789 7 [2, 2, 3, 2399]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2399
  · decide

theorem prime_28793 : Nat.Prime 28793 := by
  apply certify 15 28793 3 [2, 2, 2, 59, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_59
    · exact prime_61
  · decide

theorem prime_28837 : Nat.Prime 28837 := by
  apply certify 15 28837 2 [2, 2, 3, 3, 3, 3, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_89
  · decide

theorem prime_28867 : Nat.Prime 28867 := by
  apply certify 15 28867 3 [2, 3, 17, 283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_283
  · decide

theorem prime_28961 : Nat.Prime 28961 := by
  apply certify 15 28961 3 [2, 2, 2, 2, 2, 5, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_181
  · decide

theorem prime_29027 : Nat.Prime 29027 := by
  apply certify 15 29027 2 [2, 23, 631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_631
  · decide

end OrdowskiPrimes.Supplement
