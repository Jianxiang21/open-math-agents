import PrimeBlock09

namespace OrdowskiPrimes.Supplement
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_36173831 : Nat.Prime 36173831 := by
  apply certify 26 36173831 7 [2, 5, 7, 11, 109, 431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_109
    · exact prime_431
  · decide

theorem prime_36420149 : Nat.Prime 36420149 := by
  apply certify 26 36420149 2 [2, 2, 2153, 4229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2153
    · exact prime_4229
  · decide

theorem prime_36426011 : Nat.Prime 36426011 := by
  apply certify 26 36426011 2 [2, 5, 59, 107, 577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_59
    · exact prime_107
    · exact prime_577
  · decide

theorem prime_36474071 : Nat.Prime 36474071 := by
  apply certify 26 36474071 14 [2, 5, 53, 68819]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_53
    · exact prime_68819
  · decide

theorem prime_36680327 : Nat.Prime 36680327 := by
  apply certify 26 36680327 5 [2, 18340163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_18340163
  · decide

theorem prime_36866933 : Nat.Prime 36866933 := by
  apply certify 26 36866933 2 [2, 2, 9216733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_9216733
  · decide

theorem prime_36984169 : Nat.Prime 36984169 := by
  apply certify 26 36984169 7 [2, 2, 2, 3, 3, 3, 13, 13171]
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
    · exact prime_13171
  · decide

theorem prime_37024223 : Nat.Prime 37024223 := by
  apply certify 26 37024223 5 [2, 18512111]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_18512111
  · decide

theorem prime_37240129 : Nat.Prime 37240129 := by
  apply certify 26 37240129 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 23, 937]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_23
    · exact prime_937
  · decide

theorem prime_37284487 : Nat.Prime 37284487 := by
  apply certify 26 37284487 5 [2, 3, 929, 6689]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_929
    · exact prime_6689
  · decide

theorem prime_37474711 : Nat.Prime 37474711 := by
  apply certify 26 37474711 3 [2, 3, 5, 7, 7, 13, 37, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_37
    · exact prime_53
  · decide

theorem prime_37557431 : Nat.Prime 37557431 := by
  apply certify 26 37557431 7 [2, 5, 31, 97, 1249]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_97
    · exact prime_1249
  · decide

theorem prime_37824463 : Nat.Prime 37824463 := by
  apply certify 26 37824463 5 [2, 3, 3, 3, 13, 53881]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_53881
  · decide

theorem prime_37838797 : Nat.Prime 37838797 := by
  apply certify 26 37838797 2 [2, 2, 3, 43, 73331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_73331
  · decide

theorem prime_37995577 : Nat.Prime 37995577 := by
  apply certify 26 37995577 10 [2, 2, 2, 3, 1583149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1583149
  · decide

theorem prime_38186191 : Nat.Prime 38186191 := by
  apply certify 26 38186191 3 [2, 3, 3, 5, 7, 7, 7, 1237]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_1237
  · decide

theorem prime_38605451 : Nat.Prime 38605451 := by
  apply certify 26 38605451 2 [2, 5, 5, 13, 59393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_59393
  · decide

theorem prime_38822569 : Nat.Prime 38822569 := by
  apply certify 26 38822569 13 [2, 2, 2, 3, 73, 22159]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_73
    · exact prime_22159
  · decide

theorem prime_38859991 : Nat.Prime 38859991 := by
  apply certify 26 38859991 6 [2, 3, 5, 13, 37, 2693]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_37
    · exact prime_2693
  · decide

theorem prime_38953009 : Nat.Prime 38953009 := by
  apply certify 26 38953009 22 [2, 2, 2, 2, 3, 3, 3, 37, 2437]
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
    · exact prime_37
    · exact prime_2437
  · decide

theorem prime_39145649 : Nat.Prime 39145649 := by
  apply certify 26 39145649 3 [2, 2, 2, 2, 2446603]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2446603
  · decide

theorem prime_39814283 : Nat.Prime 39814283 := by
  apply certify 26 39814283 2 [2, 19907141]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_19907141
  · decide

theorem prime_39886433 : Nat.Prime 39886433 := by
  apply certify 26 39886433 3 [2, 2, 2, 2, 2, 1246451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1246451
  · decide

theorem prime_39891149 : Nat.Prime 39891149 := by
  apply certify 26 39891149 3 [2, 2, 11, 906617]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_906617
  · decide

theorem prime_40041311 : Nat.Prime 40041311 := by
  apply certify 26 40041311 7 [2, 5, 421, 9511]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_421
    · exact prime_9511
  · decide

theorem prime_40170359 : Nat.Prime 40170359 := by
  apply certify 26 40170359 11 [2, 31, 647909]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_647909
  · decide

theorem prime_40355659 : Nat.Prime 40355659 := by
  apply certify 26 40355659 3 [2, 3, 3, 3, 3, 7, 19, 1873]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_1873
  · decide

theorem prime_40407001 : Nat.Prime 40407001 := by
  apply certify 26 40407001 34 [2, 2, 2, 3, 5, 5, 5, 13469]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_13469
  · decide

theorem prime_40447013 : Nat.Prime 40447013 := by
  apply certify 26 40447013 2 [2, 2, 17, 211, 2819]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_211
    · exact prime_2819
  · decide

theorem prime_40489217 : Nat.Prime 40489217 := by
  apply certify 26 40489217 3 [2, 2, 2, 2, 2, 2, 2, 2, 158161]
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
    · exact prime_158161
  · decide

theorem prime_40833193 : Nat.Prime 40833193 := by
  apply certify 26 40833193 5 [2, 2, 2, 3, 59, 28837]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_59
    · exact prime_28837
  · decide

theorem prime_41096641 : Nat.Prime 41096641 := by
  apply certify 26 41096641 19 [2, 2, 2, 2, 2, 2, 3, 5, 13, 37, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_37
    · exact prime_89
  · decide

theorem prime_41265349 : Nat.Prime 41265349 := by
  apply certify 26 41265349 2 [2, 2, 3, 127, 27077]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_127
    · exact prime_27077
  · decide

theorem prime_41479363 : Nat.Prime 41479363 := by
  apply certify 26 41479363 2 [2, 3, 3, 113, 20393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_113
    · exact prime_20393
  · decide

theorem prime_41799029 : Nat.Prime 41799029 := by
  apply certify 26 41799029 2 [2, 2, 89, 117413]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_89
    · exact prime_117413
  · decide

theorem prime_41887667 : Nat.Prime 41887667 := by
  apply certify 26 41887667 2 [2, 19, 1102307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_1102307
  · decide

theorem prime_42934679 : Nat.Prime 42934679 := by
  apply certify 26 42934679 7 [2, 349, 61511]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_349
    · exact prime_61511
  · decide

theorem prime_42973817 : Nat.Prime 42973817 := by
  apply certify 26 42973817 3 [2, 2, 2, 5371727]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5371727
  · decide

theorem prime_43267247 : Nat.Prime 43267247 := by
  apply certify 26 43267247 5 [2, 11, 29, 73, 929]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_29
    · exact prime_73
    · exact prime_929
  · decide

theorem prime_43965959 : Nat.Prime 43965959 := by
  apply certify 26 43965959 7 [2, 131, 167809]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_131
    · exact prime_167809
  · decide

theorem prime_44251717 : Nat.Prime 44251717 := by
  apply certify 26 44251717 2 [2, 2, 3, 197, 18719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_197
    · exact prime_18719
  · decide

theorem prime_44502361 : Nat.Prime 44502361 := by
  apply certify 26 44502361 13 [2, 2, 2, 3, 5, 7, 31, 1709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_31
    · exact prime_1709
  · decide

theorem prime_44617247 : Nat.Prime 44617247 := by
  apply certify 26 44617247 5 [2, 31, 719633]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_719633
  · decide

theorem prime_44639591 : Nat.Prime 44639591 := by
  apply certify 26 44639591 17 [2, 5, 43, 103813]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_43
    · exact prime_103813
  · decide

theorem prime_44658359 : Nat.Prime 44658359 := by
  apply certify 26 44658359 7 [2, 22329179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_22329179
  · decide

theorem prime_45031891 : Nat.Prime 45031891 := by
  apply certify 26 45031891 3 [2, 3, 5, 277, 5419]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_277
    · exact prime_5419
  · decide

theorem prime_45048539 : Nat.Prime 45048539 := by
  apply certify 26 45048539 2 [2, 17, 1324957]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_1324957
  · decide

theorem prime_45433961 : Nat.Prime 45433961 := by
  apply certify 26 45433961 3 [2, 2, 2, 5, 11, 13, 13, 13, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_13
    · exact prime_13
    · exact prime_47
  · decide

theorem prime_45643261 : Nat.Prime 45643261 := by
  apply certify 26 45643261 2 [2, 2, 3, 5, 13, 163, 359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_163
    · exact prime_359
  · decide

theorem prime_45892897 : Nat.Prime 45892897 := by
  apply certify 26 45892897 5 [2, 2, 2, 2, 2, 3, 7, 31, 2203]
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
    · exact prime_31
    · exact prime_2203
  · decide

theorem prime_46440287 : Nat.Prime 46440287 := by
  apply certify 26 46440287 5 [2, 131, 157, 1129]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_131
    · exact prime_157
    · exact prime_1129
  · decide

theorem prime_46809019 : Nat.Prime 46809019 := by
  apply certify 26 46809019 2 [2, 3, 3, 461, 5641]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_461
    · exact prime_5641
  · decide

theorem prime_47104991 : Nat.Prime 47104991 := by
  apply certify 26 47104991 17 [2, 5, 19, 29, 83, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_29
    · exact prime_83
    · exact prime_103
  · decide

theorem prime_47575403 : Nat.Prime 47575403 := by
  apply certify 26 47575403 2 [2, 7, 149, 22807]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_149
    · exact prime_22807
  · decide

theorem prime_48348877 : Nat.Prime 48348877 := by
  apply certify 26 48348877 2 [2, 2, 3, 929, 4337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_929
    · exact prime_4337
  · decide

theorem prime_48401803 : Nat.Prime 48401803 := by
  apply certify 26 48401803 2 [2, 3, 3, 239, 11251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_239
    · exact prime_11251
  · decide

theorem prime_48675227 : Nat.Prime 48675227 := by
  apply certify 26 48675227 2 [2, 19, 43, 29789]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_43
    · exact prime_29789
  · decide

theorem prime_48729953 : Nat.Prime 48729953 := by
  apply certify 26 48729953 3 [2, 2, 2, 2, 2, 1522811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1522811
  · decide

theorem prime_48828679 : Nat.Prime 48828679 := by
  apply certify 26 48828679 3 [2, 3, 23, 37, 73, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_37
    · exact prime_73
    · exact prime_131
  · decide

theorem prime_48952807 : Nat.Prime 48952807 := by
  apply certify 26 48952807 3 [2, 3, 7, 199, 5857]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_199
    · exact prime_5857
  · decide

theorem prime_49260269 : Nat.Prime 49260269 := by
  apply certify 26 49260269 2 [2, 2, 137, 89891]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_137
    · exact prime_89891
  · decide

theorem prime_49562519 : Nat.Prime 49562519 := by
  apply certify 26 49562519 13 [2, 101, 109, 2251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_101
    · exact prime_109
    · exact prime_2251
  · decide

theorem prime_50837569 : Nat.Prime 50837569 := by
  apply certify 26 50837569 11 [2, 2, 2, 2, 2, 2, 3, 264779]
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
    · exact prime_264779
  · decide

theorem prime_51234121 : Nat.Prime 51234121 := by
  apply certify 26 51234121 34 [2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 7, 251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_251
  · decide

theorem prime_51541991 : Nat.Prime 51541991 := by
  apply certify 26 51541991 7 [2, 5, 29, 223, 797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_223
    · exact prime_797
  · decide

theorem prime_51598367 : Nat.Prime 51598367 := by
  apply certify 26 51598367 5 [2, 17, 29, 43, 1217]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_29
    · exact prime_43
    · exact prime_1217
  · decide

theorem prime_51832747 : Nat.Prime 51832747 := by
  apply certify 26 51832747 2 [2, 3, 3, 7, 411371]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_411371
  · decide

theorem prime_51901687 : Nat.Prime 51901687 := by
  apply certify 26 51901687 3 [2, 3, 3, 73, 39499]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_73
    · exact prime_39499
  · decide

theorem prime_52445993 : Nat.Prime 52445993 := by
  apply certify 26 52445993 3 [2, 2, 2, 67, 97847]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_67
    · exact prime_97847
  · decide

theorem prime_52500611 : Nat.Prime 52500611 := by
  apply certify 26 52500611 11 [2, 5, 19, 276319]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_276319
  · decide

theorem prime_52740673 : Nat.Prime 52740673 := by
  apply certify 26 52740673 5 [2, 2, 2, 2, 2, 2, 3, 31, 8861]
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
    · exact prime_31
    · exact prime_8861
  · decide

theorem prime_52905373 : Nat.Prime 52905373 := by
  apply certify 26 52905373 5 [2, 2, 3, 13, 339137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_339137
  · decide

theorem prime_53120503 : Nat.Prime 53120503 := by
  apply certify 26 53120503 5 [2, 3, 3, 3, 41, 23993]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_41
    · exact prime_23993
  · decide

theorem prime_54007091 : Nat.Prime 54007091 := by
  apply certify 26 54007091 2 [2, 5, 5400709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5400709
  · decide

theorem prime_54214441 : Nat.Prime 54214441 := by
  apply certify 26 54214441 26 [2, 2, 2, 3, 5, 7, 233, 277]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_233
    · exact prime_277
  · decide

theorem prime_54390527 : Nat.Prime 54390527 := by
  apply certify 26 54390527 5 [2, 811, 33533]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_811
    · exact prime_33533
  · decide

theorem prime_54925697 : Nat.Prime 54925697 := by
  apply certify 26 54925697 3 [2, 2, 2, 2, 2, 2, 2, 7, 59, 1039]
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
    · exact prime_7
    · exact prime_59
    · exact prime_1039
  · decide

theorem prime_54971101 : Nat.Prime 54971101 := by
  apply certify 26 54971101 6 [2, 2, 3, 3, 5, 5, 103, 593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_103
    · exact prime_593
  · decide

theorem prime_55740133 : Nat.Prime 55740133 := by
  apply certify 26 55740133 2 [2, 2, 3, 3, 7, 23, 59, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_23
    · exact prime_59
    · exact prime_163
  · decide

theorem prime_55872287 : Nat.Prime 55872287 := by
  apply certify 26 55872287 5 [2, 131, 213253]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_131
    · exact prime_213253
  · decide

theorem prime_56417003 : Nat.Prime 56417003 := by
  apply certify 26 56417003 2 [2, 487, 57923]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_487
    · exact prime_57923
  · decide

theorem prime_56906279 : Nat.Prime 56906279 := by
  apply certify 26 56906279 17 [2, 11, 13, 23, 41, 211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_13
    · exact prime_23
    · exact prime_41
    · exact prime_211
  · decide

theorem prime_57017687 : Nat.Prime 57017687 := by
  apply certify 26 57017687 5 [2, 11, 71, 173, 211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_71
    · exact prime_173
    · exact prime_211
  · decide

theorem prime_57255377 : Nat.Prime 57255377 := by
  apply certify 26 57255377 3 [2, 2, 2, 2, 3578461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3578461
  · decide

theorem prime_57659761 : Nat.Prime 57659761 := by
  apply certify 26 57659761 7 [2, 2, 2, 2, 3, 3, 5, 53, 1511]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_53
    · exact prime_1511
  · decide

theorem prime_57831707 : Nat.Prime 57831707 := by
  apply certify 26 57831707 5 [2, 19, 23, 66169]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_23
    · exact prime_66169
  · decide

theorem prime_59003327 : Nat.Prime 59003327 := by
  apply certify 26 59003327 5 [2, 23, 1282681]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_1282681
  · decide

theorem prime_59363573 : Nat.Prime 59363573 := by
  apply certify 26 59363573 2 [2, 2, 41, 361973]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_41
    · exact prime_361973
  · decide

theorem prime_59545097 : Nat.Prime 59545097 := by
  apply certify 26 59545097 3 [2, 2, 2, 13, 572549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_572549
  · decide

theorem prime_59575031 : Nat.Prime 59575031 := by
  apply certify 26 59575031 29 [2, 5, 461, 12923]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_461
    · exact prime_12923
  · decide

theorem prime_59843947 : Nat.Prime 59843947 := by
  apply certify 26 59843947 3 [2, 3, 2213, 4507]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2213
    · exact prime_4507
  · decide

theorem prime_60499799 : Nat.Prime 60499799 := by
  apply certify 26 60499799 17 [2, 23, 1315213]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_1315213
  · decide

theorem prime_60838649 : Nat.Prime 60838649 := by
  apply certify 26 60838649 6 [2, 2, 2, 13, 13, 17, 2647]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_13
    · exact prime_17
    · exact prime_2647
  · decide

theorem prime_61022627 : Nat.Prime 61022627 := by
  apply certify 26 61022627 2 [2, 7, 4358759]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_4358759
  · decide

theorem prime_61181927 : Nat.Prime 61181927 := by
  apply certify 26 61181927 5 [2, 13, 881, 2671]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_881
    · exact prime_2671
  · decide

theorem prime_61485239 : Nat.Prime 61485239 := by
  apply certify 26 61485239 7 [2, 83, 173, 2141]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_83
    · exact prime_173
    · exact prime_2141
  · decide

theorem prime_61894061 : Nat.Prime 61894061 := by
  apply certify 26 61894061 2 [2, 2, 5, 1019, 3037]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_1019
    · exact prime_3037
  · decide

theorem prime_62856119 : Nat.Prime 62856119 := by
  apply certify 26 62856119 7 [2, 13, 37, 223, 293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_37
    · exact prime_223
    · exact prime_293
  · decide

theorem prime_63084613 : Nat.Prime 63084613 := by
  apply certify 26 63084613 5 [2, 2, 3, 43, 179, 683]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_179
    · exact prime_683
  · decide

theorem prime_63095467 : Nat.Prime 63095467 := by
  apply certify 26 63095467 7 [2, 3, 7, 17, 19, 4651]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_19
    · exact prime_4651
  · decide

theorem prime_63420961 : Nat.Prime 63420961 := by
  apply certify 26 63420961 13 [2, 2, 2, 2, 2, 3, 5, 37, 3571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_37
    · exact prime_3571
  · decide

theorem prime_63728339 : Nat.Prime 63728339 := by
  apply certify 26 63728339 2 [2, 31864169]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_31864169
  · decide

theorem prime_63851321 : Nat.Prime 63851321 := by
  apply certify 26 63851321 6 [2, 2, 2, 5, 13, 17, 31, 233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_17
    · exact prime_31
    · exact prime_233
  · decide

theorem prime_65393737 : Nat.Prime 65393737 := by
  apply certify 26 65393737 10 [2, 2, 2, 3, 2724739]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2724739
  · decide

theorem prime_65507609 : Nat.Prime 65507609 := by
  apply certify 26 65507609 3 [2, 2, 2, 8188451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_8188451
  · decide

theorem prime_65709667 : Nat.Prime 65709667 := by
  apply certify 26 65709667 2 [2, 3, 3, 11, 23, 47, 307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_23
    · exact prime_47
    · exact prime_307
  · decide

theorem prime_66330629 : Nat.Prime 66330629 := by
  apply certify 26 66330629 2 [2, 2, 7, 13, 149, 1223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_149
    · exact prime_1223
  · decide

theorem prime_66374393 : Nat.Prime 66374393 := by
  apply certify 26 66374393 5 [2, 2, 2, 7, 17, 113, 617]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_113
    · exact prime_617
  · decide

theorem prime_66469409 : Nat.Prime 66469409 := by
  apply certify 26 66469409 3 [2, 2, 2, 2, 2, 311, 6679]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_311
    · exact prime_6679
  · decide

theorem prime_67118539 : Nat.Prime 67118539 := by
  apply certify 27 67118539 2 [2, 3, 47, 238009]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_238009
  · decide

theorem prime_67419379 : Nat.Prime 67419379 := by
  apply certify 27 67419379 2 [2, 3, 3, 3, 3, 3, 3, 13, 3557]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_3557
  · decide

theorem prime_68586797 : Nat.Prime 68586797 := by
  apply certify 27 68586797 2 [2, 2, 193, 88843]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_193
    · exact prime_88843
  · decide

theorem prime_68809099 : Nat.Prime 68809099 := by
  apply certify 27 68809099 3 [2, 3, 17, 61, 11059]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_61
    · exact prime_11059
  · decide

theorem prime_68913491 : Nat.Prime 68913491 := by
  apply certify 27 68913491 2 [2, 5, 421, 16369]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_421
    · exact prime_16369
  · decide

theorem prime_69588709 : Nat.Prime 69588709 := by
  apply certify 27 69588709 2 [2, 2, 3, 7, 23, 181, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_23
    · exact prime_181
    · exact prime_199
  · decide

theorem prime_70073849 : Nat.Prime 70073849 := by
  apply certify 27 70073849 3 [2, 2, 2, 13, 673787]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_673787
  · decide

theorem prime_70371403 : Nat.Prime 70371403 := by
  apply certify 27 70371403 2 [2, 3, 19, 617293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_617293
  · decide

theorem prime_73414301 : Nat.Prime 73414301 := by
  apply certify 27 73414301 2 [2, 2, 5, 5, 734143]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_734143
  · decide

theorem prime_73509431 : Nat.Prime 73509431 := by
  apply certify 27 73509431 14 [2, 5, 173, 42491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_173
    · exact prime_42491
  · decide

theorem prime_73599037 : Nat.Prime 73599037 := by
  apply certify 27 73599037 2 [2, 2, 3, 7, 397, 2207]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_397
    · exact prime_2207
  · decide

theorem prime_74695837 : Nat.Prime 74695837 := by
  apply certify 27 74695837 2 [2, 2, 3, 6224653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_6224653
  · decide

theorem prime_75114863 : Nat.Prime 75114863 := by
  apply certify 27 75114863 5 [2, 37557431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_37557431
  · decide

theorem prime_75693329 : Nat.Prime 75693329 := by
  apply certify 27 75693329 3 [2, 2, 2, 2, 53, 89261]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_53
    · exact prime_89261
  · decide

theorem prime_75782921 : Nat.Prime 75782921 := by
  apply certify 27 75782921 3 [2, 2, 2, 5, 137, 13829]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_137
    · exact prime_13829
  · decide

theorem prime_76841629 : Nat.Prime 76841629 := by
  apply certify 27 76841629 2 [2, 2, 3, 6403469]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_6403469
  · decide

theorem prime_76988537 : Nat.Prime 76988537 := by
  apply certify 27 76988537 3 [2, 2, 2, 9623567]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_9623567
  · decide

theorem prime_77011931 : Nat.Prime 77011931 := by
  apply certify 27 77011931 2 [2, 5, 953, 8081]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_953
    · exact prime_8081
  · decide

theorem prime_78291299 : Nat.Prime 78291299 := by
  apply certify 27 78291299 2 [2, 39145649]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_39145649
  · decide

theorem prime_78293419 : Nat.Prime 78293419 := by
  apply certify 27 78293419 2 [2, 3, 7, 139, 13411]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_139
    · exact prime_13411
  · decide

theorem prime_78833731 : Nat.Prime 78833731 := by
  apply certify 27 78833731 2 [2, 3, 5, 2627791]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_2627791
  · decide

theorem prime_79896137 : Nat.Prime 79896137 := by
  apply certify 27 79896137 3 [2, 2, 2, 307, 32531]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_307
    · exact prime_32531
  · decide

theorem prime_80334013 : Nat.Prime 80334013 := by
  apply certify 27 80334013 2 [2, 2, 3, 11, 608591]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_608591
  · decide

theorem prime_80851229 : Nat.Prime 80851229 := by
  apply certify 27 80851229 2 [2, 2, 20212807]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_20212807
  · decide

theorem prime_81309593 : Nat.Prime 81309593 := by
  apply certify 27 81309593 3 [2, 2, 2, 7, 13, 67, 1667]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_67
    · exact prime_1667
  · decide

theorem prime_82072603 : Nat.Prime 82072603 := by
  apply certify 27 82072603 2 [2, 3, 3, 3, 3, 23, 22027]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_23
    · exact prime_22027
  · decide

theorem prime_82648873 : Nat.Prime 82648873 := by
  apply certify 27 82648873 5 [2, 2, 2, 3, 3, 311, 3691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_311
    · exact prime_3691
  · decide

theorem prime_82791389 : Nat.Prime 82791389 := by
  apply certify 27 82791389 2 [2, 2, 20697847]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_20697847
  · decide

theorem prime_82857403 : Nat.Prime 82857403 := by
  apply certify 27 82857403 2 [2, 3, 3, 4603189]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_4603189
  · decide

theorem prime_83138017 : Nat.Prime 83138017 := by
  apply certify 27 83138017 5 [2, 2, 2, 2, 2, 3, 13, 66617]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_66617
  · decide

theorem prime_83748053 : Nat.Prime 83748053 := by
  apply certify 27 83748053 2 [2, 2, 17, 1231589]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_1231589
  · decide

theorem prime_84308429 : Nat.Prime 84308429 := by
  apply certify 27 84308429 2 [2, 2, 313, 67339]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_313
    · exact prime_67339
  · decide

theorem prime_84699971 : Nat.Prime 84699971 := by
  apply certify 27 84699971 2 [2, 5, 8469997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_8469997
  · decide

theorem prime_84780721 : Nat.Prime 84780721 := by
  apply certify 27 84780721 31 [2, 2, 2, 2, 3, 3, 5, 117751]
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
    · exact prime_117751
  · decide

theorem prime_84841769 : Nat.Prime 84841769 := by
  apply certify 27 84841769 3 [2, 2, 2, 11, 47, 73, 281]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_47
    · exact prime_73
    · exact prime_281
  · decide

theorem prime_85602457 : Nat.Prime 85602457 := by
  apply certify 27 85602457 10 [2, 2, 2, 3, 3, 379, 3137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_379
    · exact prime_3137
  · decide

theorem prime_85871801 : Nat.Prime 85871801 := by
  apply certify 27 85871801 3 [2, 2, 2, 5, 5, 7, 83, 739]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_83
    · exact prime_739
  · decide

theorem prime_86415727 : Nat.Prime 86415727 := by
  apply certify 27 86415727 3 [2, 3, 17, 847213]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_847213
  · decide

theorem prime_87670001 : Nat.Prime 87670001 := by
  apply certify 27 87670001 3 [2, 2, 2, 2, 5, 5, 5, 5, 11, 797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_797
  · decide

theorem prime_88297901 : Nat.Prime 88297901 := by
  apply certify 27 88297901 2 [2, 2, 5, 5, 882979]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_882979
  · decide

theorem prime_89320333 : Nat.Prime 89320333 := by
  apply certify 27 89320333 2 [2, 2, 3, 2543, 2927]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2543
    · exact prime_2927
  · decide

theorem prime_89980339 : Nat.Prime 89980339 := by
  apply certify 27 89980339 2 [2, 3, 7, 43, 49823]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_43
    · exact prime_49823
  · decide

theorem prime_90943117 : Nat.Prime 90943117 := by
  apply certify 27 90943117 6 [2, 2, 3, 11, 11, 62633]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_62633
  · decide

theorem prime_91324111 : Nat.Prime 91324111 := by
  apply certify 27 91324111 12 [2, 3, 5, 3044137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_3044137
  · decide

theorem prime_92295743 : Nat.Prime 92295743 := by
  apply certify 27 92295743 7 [2, 7, 11, 31, 19333]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_31
    · exact prime_19333
  · decide

theorem prime_92382019 : Nat.Prime 92382019 := by
  apply certify 27 92382019 7 [2, 3, 15397003]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_15397003
  · decide

theorem prime_92769517 : Nat.Prime 92769517 := by
  apply certify 27 92769517 5 [2, 2, 3, 3, 3, 7, 277, 443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_277
    · exact prime_443
  · decide

theorem prime_93568781 : Nat.Prime 93568781 := by
  apply certify 27 93568781 2 [2, 2, 5, 173, 27043]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_173
    · exact prime_27043
  · decide

theorem prime_93806431 : Nat.Prime 93806431 := by
  apply certify 27 93806431 3 [2, 3, 5, 3126881]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_3126881
  · decide

theorem prime_94747469 : Nat.Prime 94747469 := by
  apply certify 27 94747469 2 [2, 2, 23686867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23686867
  · decide

theorem prime_95110747 : Nat.Prime 95110747 := by
  apply certify 27 95110747 2 [2, 3, 15851791]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_15851791
  · decide

theorem prime_96024479 : Nat.Prime 96024479 := by
  apply certify 27 96024479 11 [2, 11, 47, 92867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_47
    · exact prime_92867
  · decide

theorem prime_96113749 : Nat.Prime 96113749 := by
  apply certify 27 96113749 2 [2, 2, 3, 337, 23767]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_337
    · exact prime_23767
  · decide

theorem prime_96260677 : Nat.Prime 96260677 := by
  apply certify 27 96260677 5 [2, 2, 3, 101, 79423]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_101
    · exact prime_79423
  · decide

theorem prime_96615851 : Nat.Prime 96615851 := by
  apply certify 27 96615851 2 [2, 5, 5, 1932317]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_1932317
  · decide

theorem prime_96900043 : Nat.Prime 96900043 := by
  apply certify 27 96900043 2 [2, 3, 16150007]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_16150007
  · decide

theorem prime_97045633 : Nat.Prime 97045633 := by
  apply certify 27 97045633 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 61, 1381]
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
    · exact prime_3
    · exact prime_61
    · exact prime_1381
  · decide

theorem prime_97255271 : Nat.Prime 97255271 := by
  apply certify 27 97255271 7 [2, 5, 7, 23, 29, 2083]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_29
    · exact prime_2083
  · decide

theorem prime_97459907 : Nat.Prime 97459907 := by
  apply certify 27 97459907 2 [2, 48729953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_48729953
  · decide

theorem prime_97609661 : Nat.Prime 97609661 := by
  apply certify 27 97609661 2 [2, 2, 5, 83, 127, 463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_83
    · exact prime_127
    · exact prime_463
  · decide

theorem prime_98370421 : Nat.Prime 98370421 := by
  apply certify 27 98370421 2 [2, 2, 3, 5, 37, 73, 607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_37
    · exact prime_73
    · exact prime_607
  · decide

theorem prime_98784251 : Nat.Prime 98784251 := by
  apply certify 27 98784251 2 [2, 5, 5, 5, 395137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_395137
  · decide

theorem prime_98889257 : Nat.Prime 98889257 := by
  apply certify 27 98889257 3 [2, 2, 2, 31, 283, 1409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_283
    · exact prime_1409
  · decide

theorem prime_99573673 : Nat.Prime 99573673 := by
  apply certify 27 99573673 7 [2, 2, 2, 3, 11, 377173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_377173
  · decide

theorem prime_99765899 : Nat.Prime 99765899 := by
  apply certify 27 99765899 2 [2, 1291, 38639]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_1291
    · exact prime_38639
  · decide

theorem prime_100339061 : Nat.Prime 100339061 := by
  apply certify 27 100339061 2 [2, 2, 5, 5016953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5016953
  · decide

theorem prime_101142583 : Nat.Prime 101142583 := by
  apply certify 27 101142583 3 [2, 3, 16857097]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_16857097
  · decide

theorem prime_101314457 : Nat.Prime 101314457 := by
  apply certify 27 101314457 3 [2, 2, 2, 12664307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_12664307
  · decide

theorem prime_103406573 : Nat.Prime 103406573 := by
  apply certify 27 103406573 2 [2, 2, 43, 601201]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_43
    · exact prime_601201
  · decide

theorem prime_104445917 : Nat.Prime 104445917 := by
  apply certify 27 104445917 2 [2, 2, 487, 53617]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_487
    · exact prime_53617
  · decide

theorem prime_104891987 : Nat.Prime 104891987 := by
  apply certify 27 104891987 2 [2, 52445993]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_52445993
  · decide

theorem prime_105001223 : Nat.Prime 105001223 := by
  apply certify 27 105001223 5 [2, 52500611]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_52500611
  · decide

theorem prime_105922961 : Nat.Prime 105922961 := by
  apply certify 27 105922961 3 [2, 2, 2, 2, 5, 11, 13, 47, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_47
    · exact prime_197
  · decide

theorem prime_108719053 : Nat.Prime 108719053 := by
  apply certify 27 108719053 2 [2, 2, 3, 13, 13, 53609]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_13
    · exact prime_53609
  · decide

theorem prime_108974197 : Nat.Prime 108974197 := by
  apply certify 27 108974197 5 [2, 2, 3, 3, 19, 159319]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_19
    · exact prime_159319
  · decide

theorem prime_109277689 : Nat.Prime 109277689 := by
  apply certify 27 109277689 7 [2, 2, 2, 3, 13, 350249]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_350249
  · decide

theorem prime_109819999 : Nat.Prime 109819999 := by
  apply certify 27 109819999 3 [2, 3, 3, 6101111]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_6101111
  · decide

theorem prime_109821947 : Nat.Prime 109821947 := by
  apply certify 27 109821947 2 [2, 13, 13, 101, 3217]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_13
    · exact prime_101
    · exact prime_3217
  · decide

theorem prime_110292827 : Nat.Prime 110292827 := by
  apply certify 27 110292827 2 [2, 7, 7, 563, 1999]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_563
    · exact prime_1999
  · decide

theorem prime_111233989 : Nat.Prime 111233989 := by
  apply certify 27 111233989 2 [2, 2, 3, 3, 37, 37, 37, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_37
    · exact prime_37
    · exact prime_37
    · exact prime_61
  · decide

theorem prime_111437173 : Nat.Prime 111437173 := by
  apply certify 27 111437173 2 [2, 2, 3, 3, 7, 7, 11, 5743]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_5743
  · decide

theorem prime_112369289 : Nat.Prime 112369289 := by
  apply certify 27 112369289 3 [2, 2, 2, 14046161]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_14046161
  · decide

theorem prime_112503917 : Nat.Prime 112503917 := by
  apply certify 27 112503917 2 [2, 2, 7, 4017997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_4017997
  · decide

theorem prime_113644441 : Nat.Prime 113644441 := by
  apply certify 27 113644441 23 [2, 2, 2, 3, 3, 5, 7, 13, 3469]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_3469
  · decide

theorem prime_114867959 : Nat.Prime 114867959 := by
  apply certify 27 114867959 13 [2, 19, 31, 97511]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_31
    · exact prime_97511
  · decide

theorem prime_115374229 : Nat.Prime 115374229 := by
  apply certify 27 115374229 2 [2, 2, 3, 9614519]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_9614519
  · decide

theorem prime_115501591 : Nat.Prime 115501591 := by
  apply certify 27 115501591 3 [2, 3, 3, 5, 199, 6449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_199
    · exact prime_6449
  · decide

theorem prime_115616393 : Nat.Prime 115616393 := by
  apply certify 27 115616393 3 [2, 2, 2, 41, 352489]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_41
    · exact prime_352489
  · decide

theorem prime_116234869 : Nat.Prime 116234869 := by
  apply certify 27 116234869 2 [2, 2, 3, 9686239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_9686239
  · decide

theorem prime_117186833 : Nat.Prime 117186833 := by
  apply certify 27 117186833 3 [2, 2, 2, 2, 7, 7, 19, 7867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_7867
  · decide

theorem prime_118038391 : Nat.Prime 118038391 := by
  apply certify 27 118038391 6 [2, 3, 5, 31, 126923]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_31
    · exact prime_126923
  · decide

theorem prime_118166231 : Nat.Prime 118166231 := by
  apply certify 27 118166231 7 [2, 5, 7, 13, 129853]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_129853
  · decide

theorem prime_118576043 : Nat.Prime 118576043 := by
  apply certify 27 118576043 2 [2, 13, 719, 6343]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_719
    · exact prime_6343
  · decide

theorem prime_119580203 : Nat.Prime 119580203 := by
  apply certify 27 119580203 2 [2, 7, 503, 16981]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_503
    · exact prime_16981
  · decide

theorem prime_119719603 : Nat.Prime 119719603 := by
  apply certify 27 119719603 2 [2, 3, 3, 79, 84191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_79
    · exact prime_84191
  · decide

theorem prime_120543383 : Nat.Prime 120543383 := by
  apply certify 27 120543383 5 [2, 10273, 5867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_10273
    · exact prime_5867
  · decide

theorem prime_120778121 : Nat.Prime 120778121 := by
  apply certify 27 120778121 3 [2, 2, 2, 5, 3019453]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_3019453
  · decide

theorem prime_121775393 : Nat.Prime 121775393 := by
  apply certify 27 121775393 3 [2, 2, 2, 2, 2, 173, 21997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_173
    · exact prime_21997
  · decide

theorem prime_122470609 : Nat.Prime 122470609 := by
  apply certify 27 122470609 11 [2, 2, 2, 2, 3, 13, 41, 4787]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_41
    · exact prime_4787
  · decide

theorem prime_122599661 : Nat.Prime 122599661 := by
  apply certify 27 122599661 2 [2, 2, 5, 23, 266521]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_23
    · exact prime_266521
  · decide

theorem prime_123763823 : Nat.Prime 123763823 := by
  apply certify 27 123763823 5 [2, 7, 13, 29, 131, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_29
    · exact prime_131
    · exact prime_179
  · decide

theorem prime_123788123 : Nat.Prime 123788123 := by
  apply certify 27 123788123 2 [2, 61894061]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_61894061
  · decide

theorem prime_124081493 : Nat.Prime 124081493 := by
  apply certify 27 124081493 2 [2, 2, 31020373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_31020373
  · decide

theorem prime_126142561 : Nat.Prime 126142561 := by
  apply certify 27 126142561 14 [2, 2, 2, 2, 2, 3, 3, 5, 251, 349]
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
    · exact prime_5
    · exact prime_251
    · exact prime_349
  · decide

theorem prime_126330227 : Nat.Prime 126330227 := by
  apply certify 27 126330227 2 [2, 11, 5742283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_5742283
  · decide

theorem prime_127702643 : Nat.Prime 127702643 := by
  apply certify 27 127702643 2 [2, 63851321]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_63851321
  · decide

theorem prime_128781881 : Nat.Prime 128781881 := by
  apply certify 27 128781881 3 [2, 2, 2, 5, 47, 68501]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_47
    · exact prime_68501
  · decide

theorem prime_129037639 : Nat.Prime 129037639 := by
  apply certify 27 129037639 6 [2, 3, 113, 190321]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_113
    · exact prime_190321
  · decide

theorem prime_130581307 : Nat.Prime 130581307 := by
  apply certify 27 130581307 2 [2, 3, 3, 7254517]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7254517
  · decide

theorem prime_130813139 : Nat.Prime 130813139 := by
  apply certify 27 130813139 2 [2, 19, 43, 223, 359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_43
    · exact prime_223
    · exact prime_359
  · decide

theorem prime_132116681 : Nat.Prime 132116681 := by
  apply certify 27 132116681 3 [2, 2, 2, 5, 3302917]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_3302917
  · decide

theorem prime_133161979 : Nat.Prime 133161979 := by
  apply certify 27 133161979 10 [2, 3, 89, 249367]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_89
    · exact prime_249367
  · decide

theorem prime_134421701 : Nat.Prime 134421701 := by
  apply certify 28 134421701 3 [2, 2, 5, 5, 7, 7, 7, 3919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_3919
  · decide

theorem prime_134569991 : Nat.Prime 134569991 := by
  apply certify 28 134569991 17 [2, 5, 13456999]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13456999
  · decide

theorem prime_136068571 : Nat.Prime 136068571 := by
  apply certify 28 136068571 2 [2, 3, 3, 5, 11, 137443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_137443
  · decide

theorem prime_136933339 : Nat.Prime 136933339 := by
  apply certify 28 136933339 2 [2, 3, 22822223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_22822223
  · decide

theorem prime_137203151 : Nat.Prime 137203151 := by
  apply certify 28 137203151 7 [2, 5, 5, 7, 83, 4723]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_83
    · exact prime_4723
  · decide

theorem prime_139382143 : Nat.Prime 139382143 := by
  apply certify 28 139382143 3 [2, 3, 23230357]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23230357
  · decide

theorem prime_140117071 : Nat.Prime 140117071 := by
  apply certify 28 140117071 3 [2, 3, 5, 1811, 2579]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1811
    · exact prime_2579
  · decide

theorem prime_140147699 : Nat.Prime 140147699 := by
  apply certify 28 140147699 2 [2, 70073849]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_70073849
  · decide

theorem prime_140184547 : Nat.Prime 140184547 := by
  apply certify 28 140184547 3 [2, 3, 19, 1229689]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_1229689
  · decide

theorem prime_140414831 : Nat.Prime 140414831 := by
  apply certify 28 140414831 7 [2, 5, 14041483]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_14041483
  · decide

theorem prime_141202121 : Nat.Prime 141202121 := by
  apply certify 28 141202121 6 [2, 2, 2, 5, 467, 7559]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_467
    · exact prime_7559
  · decide

theorem prime_145234337 : Nat.Prime 145234337 := by
  apply certify 28 145234337 3 [2, 2, 2, 2, 2, 13, 349121]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_349121
  · decide

theorem prime_145986959 : Nat.Prime 145986959 := by
  apply certify 28 145986959 17 [2, 13, 5614883]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_5614883
  · decide

theorem prime_147143963 : Nat.Prime 147143963 := by
  apply certify 28 147143963 2 [2, 7, 7, 347, 4327]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_347
    · exact prime_4327
  · decide

theorem prime_148226597 : Nat.Prime 148226597 := by
  apply certify 28 148226597 3 [2, 2, 7, 5293807]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_5293807
  · decide

theorem prime_148266467 : Nat.Prime 148266467 := by
  apply certify 28 148266467 2 [2, 277, 267629]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_277
    · exact prime_267629
  · decide

theorem prime_148988947 : Nat.Prime 148988947 := by
  apply certify 28 148988947 3 [2, 3, 24831491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_24831491
  · decide

theorem prime_149168417 : Nat.Prime 149168417 := by
  apply certify 28 149168417 3 [2, 2, 2, 2, 2, 4661513]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_4661513
  · decide

theorem prime_150229727 : Nat.Prime 150229727 := by
  apply certify 28 150229727 5 [2, 75114863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_75114863
  · decide

theorem prime_150436697 : Nat.Prime 150436697 := by
  apply certify 28 150436697 3 [2, 2, 2, 743, 25309]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_743
    · exact prime_25309
  · decide

theorem prime_150649153 : Nat.Prime 150649153 := by
  apply certify 28 150649153 10 [2, 2, 2, 2, 2, 2, 3, 107, 7333]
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
    · exact prime_107
    · exact prime_7333
  · decide

theorem prime_151386659 : Nat.Prime 151386659 := by
  apply certify 28 151386659 2 [2, 75693329]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_75693329
  · decide

theorem prime_151492777 : Nat.Prime 151492777 := by
  apply certify 28 151492777 5 [2, 2, 2, 3, 19, 332221]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_332221
  · decide

theorem prime_154242611 : Nat.Prime 154242611 := by
  apply certify 28 154242611 2 [2, 5, 97, 159013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_97
    · exact prime_159013
  · decide

theorem prime_154280359 : Nat.Prime 154280359 := by
  apply certify 28 154280359 7 [2, 3, 3, 137, 62563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_137
    · exact prime_62563
  · decide

theorem prime_157268459 : Nat.Prime 157268459 := by
  apply certify 28 157268459 2 [2, 43, 1828703]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_1828703
  · decide

theorem prime_158325919 : Nat.Prime 158325919 := by
  apply certify 28 158325919 6 [2, 3, 26387653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_26387653
  · decide

theorem prime_160630243 : Nat.Prime 160630243 := by
  apply certify 28 160630243 3 [2, 3, 359, 74573]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_359
    · exact prime_74573
  · decide

theorem prime_161842897 : Nat.Prime 161842897 := by
  apply certify 28 161842897 7 [2, 2, 2, 2, 3, 3, 1123909]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1123909
  · decide

theorem prime_164089621 : Nat.Prime 164089621 := by
  apply certify 28 164089621 2 [2, 2, 3, 3, 5, 59, 15451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_59
    · exact prime_15451
  · decide

theorem prime_167496107 : Nat.Prime 167496107 := by
  apply certify 28 167496107 2 [2, 83748053]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_83748053
  · decide

theorem prime_167656327 : Nat.Prime 167656327 := by
  apply certify 28 167656327 6 [2, 3, 73, 382777]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_73
    · exact prime_382777
  · decide

theorem prime_168141791 : Nat.Prime 168141791 := by
  apply certify 28 168141791 11 [2, 5, 3511, 4789]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_3511
    · exact prime_4789
  · decide

theorem prime_168616859 : Nat.Prime 168616859 := by
  apply certify 28 168616859 2 [2, 84308429]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_84308429
  · decide

theorem prime_171125869 : Nat.Prime 171125869 := by
  apply certify 28 171125869 6 [2, 2, 3, 29, 349, 1409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_349
    · exact prime_1409
  · decide

theorem prime_171870499 : Nat.Prime 171870499 := by
  apply certify 28 171870499 3 [2, 3, 3, 3, 3, 3, 3, 117881]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_117881
  · decide

theorem prime_174566101 : Nat.Prime 174566101 := by
  apply certify 28 174566101 2 [2, 2, 3, 5, 5, 53, 10979]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_53
    · exact prime_10979
  · decide

theorem prime_175053323 : Nat.Prime 175053323 := by
  apply certify 28 175053323 5 [2, 23, 331, 11497]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_331
    · exact prime_11497
  · decide

theorem prime_175129687 : Nat.Prime 175129687 := by
  apply certify 28 175129687 3 [2, 3, 3, 9729427]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_9729427
  · decide

theorem prime_176714509 : Nat.Prime 176714509 := by
  apply certify 28 176714509 6 [2, 2, 3, 31, 53, 8963]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_53
    · exact prime_8963
  · decide

theorem prime_176724323 : Nat.Prime 176724323 := by
  apply certify 28 176724323 2 [2, 139, 463, 1373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_139
    · exact prime_463
    · exact prime_1373
  · decide

theorem prime_177818503 : Nat.Prime 177818503 := by
  apply certify 28 177818503 3 [2, 3, 43, 689219]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_689219
  · decide

theorem prime_179789707 : Nat.Prime 179789707 := by
  apply certify 28 179789707 3 [2, 3, 3, 3, 3, 1109813]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_1109813
  · decide

theorem prime_182779687 : Nat.Prime 182779687 := by
  apply certify 28 182779687 3 [2, 3, 3, 3, 3384809]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3384809
  · decide

theorem prime_183504227 : Nat.Prime 183504227 := by
  apply certify 28 183504227 2 [2, 61, 353, 4261]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_61
    · exact prime_353
    · exact prime_4261
  · decide

theorem prime_184241327 : Nat.Prime 184241327 := by
  apply certify 28 184241327 5 [2, 43, 2142341]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_2142341
  · decide

theorem prime_186485953 : Nat.Prime 186485953 := by
  apply certify 28 186485953 7 [2, 2, 2, 2, 2, 2, 3, 971281]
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
    · exact prime_971281
  · decide

theorem prime_191432063 : Nat.Prime 191432063 := by
  apply certify 28 191432063 5 [2, 151, 491, 1291]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_151
    · exact prime_491
    · exact prime_1291
  · decide

theorem prime_193101913 : Nat.Prime 193101913 := by
  apply certify 28 193101913 5 [2, 2, 2, 3, 3, 17, 79, 1997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_79
    · exact prime_1997
  · decide

theorem prime_194943247 : Nat.Prime 194943247 := by
  apply certify 28 194943247 3 [2, 3, 32490541]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_32490541
  · decide

theorem prime_195102877 : Nat.Prime 195102877 := by
  apply certify 28 195102877 5 [2, 2, 3, 16258573]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_16258573
  · decide

theorem prime_198338993 : Nat.Prime 198338993 := by
  apply certify 28 198338993 3 [2, 2, 2, 2, 31, 89, 4493]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_89
    · exact prime_4493
  · decide

theorem prime_199574959 : Nat.Prime 199574959 := by
  apply certify 28 199574959 6 [2, 3, 11, 317, 9539]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_317
    · exact prime_9539
  · decide

theorem prime_201061433 : Nat.Prime 201061433 := by
  apply certify 28 201061433 3 [2, 2, 2, 11, 13, 175753]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_13
    · exact prime_175753
  · decide

theorem prime_201699871 : Nat.Prime 201699871 := by
  apply certify 28 201699871 12 [2, 3, 5, 6723329]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_6723329
  · decide

theorem prime_201762829 : Nat.Prime 201762829 := by
  apply certify 28 201762829 2 [2, 2, 3, 3, 5604523]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5604523
  · decide

theorem prime_203118239 : Nat.Prime 203118239 := by
  apply certify 28 203118239 7 [2, 59, 227, 7583]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_227
    · exact prime_7583
  · decide

theorem prime_203577181 : Nat.Prime 203577181 := by
  apply certify 28 203577181 6 [2, 2, 3, 5, 3392953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_3392953
  · decide

theorem prime_204390253 : Nat.Prime 204390253 := by
  apply certify 28 204390253 2 [2, 2, 3, 3, 11, 17, 97, 313]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_17
    · exact prime_97
    · exact prime_313
  · decide

theorem prime_205753441 : Nat.Prime 205753441 := by
  apply certify 28 205753441 14 [2, 2, 2, 2, 2, 3, 5, 193, 2221]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_193
    · exact prime_2221
  · decide

theorem prime_208513859 : Nat.Prime 208513859 := by
  apply certify 28 208513859 2 [2, 7, 907, 16421]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_907
    · exact prime_16421
  · decide

theorem prime_212133953 : Nat.Prime 212133953 := by
  apply certify 28 212133953 3 [2, 2, 2, 2, 2, 2, 3314593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3314593
  · decide

theorem prime_213896171 : Nat.Prime 213896171 := by
  apply certify 28 213896171 2 [2, 5, 29, 737573]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_737573
  · decide

theorem prime_216532697 : Nat.Prime 216532697 := by
  apply certify 28 216532697 3 [2, 2, 2, 199, 136013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_199
    · exact prime_136013
  · decide

theorem prime_216703153 : Nat.Prime 216703153 := by
  apply certify 28 216703153 5 [2, 2, 2, 2, 3, 3, 197, 7639]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_197
    · exact prime_7639
  · decide

theorem prime_218804527 : Nat.Prime 218804527 := by
  apply certify 28 218804527 5 [2, 3, 3, 12155807]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_12155807
  · decide

theorem prime_218887499 : Nat.Prime 218887499 := by
  apply certify 28 218887499 2 [2, 1283, 85303]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_1283
    · exact prime_85303
  · decide

theorem prime_219225889 : Nat.Prime 219225889 := by
  apply certify 28 219225889 19 [2, 2, 2, 2, 2, 3, 3, 7, 37, 2939]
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
    · exact prime_7
    · exact prime_37
    · exact prime_2939
  · decide

theorem prime_219270973 : Nat.Prime 219270973 := by
  apply certify 28 219270973 2 [2, 2, 3, 29, 751, 839]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_751
    · exact prime_839
  · decide

theorem prime_219315469 : Nat.Prime 219315469 := by
  apply certify 28 219315469 2 [2, 2, 3, 18276289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_18276289
  · decide

theorem prime_219490279 : Nat.Prime 219490279 := by
  apply certify 28 219490279 3 [2, 3, 7, 53, 151, 653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_53
    · exact prime_151
    · exact prime_653
  · decide

theorem prime_219566689 : Nat.Prime 219566689 := by
  apply certify 28 219566689 7 [2, 2, 2, 2, 2, 3, 11, 207923]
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
    · exact prime_207923
  · decide

theorem prime_219703873 : Nat.Prime 219703873 := by
  apply certify 28 219703873 5 [2, 2, 2, 2, 2, 2, 3, 1144291]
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
    · exact prime_1144291
  · decide

theorem prime_221672021 : Nat.Prime 221672021 := by
  apply certify 28 221672021 2 [2, 2, 5, 277, 40013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_277
    · exact prime_40013
  · decide

theorem prime_222594881 : Nat.Prime 222594881 := by
  apply certify 28 222594881 3 [2, 2, 2, 2, 2, 2, 5, 19, 31, 1181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_31
    · exact prime_1181
  · decide

theorem prime_225045673 : Nat.Prime 225045673 := by
  apply certify 28 225045673 5 [2, 2, 2, 3, 2879, 3257]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2879
    · exact prime_3257
  · decide

theorem prime_229596391 : Nat.Prime 229596391 := by
  apply certify 28 229596391 3 [2, 3, 3, 3, 5, 17, 50021]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_50021
  · decide

theorem prime_231688199 : Nat.Prime 231688199 := by
  apply certify 28 231688199 7 [2, 7, 79, 271, 773]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_79
    · exact prime_271
    · exact prime_773
  · decide

theorem prime_231987953 : Nat.Prime 231987953 := by
  apply certify 28 231987953 3 [2, 2, 2, 2, 7, 7, 295903]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_295903
  · decide

theorem prime_232451003 : Nat.Prime 232451003 := by
  apply certify 28 232451003 5 [2, 7, 7, 47, 109, 463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_47
    · exact prime_109
    · exact prime_463
  · decide

theorem prime_235013041 : Nat.Prime 235013041 := by
  apply certify 28 235013041 11 [2, 2, 2, 2, 3, 3, 5, 103, 3169]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_103
    · exact prime_3169
  · decide

theorem prime_235067207 : Nat.Prime 235067207 := by
  apply certify 28 235067207 7 [2, 11, 10684873]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_10684873
  · decide

theorem prime_235173293 : Nat.Prime 235173293 := by
  apply certify 28 235173293 2 [2, 2, 59, 683, 1459]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_59
    · exact prime_683
    · exact prime_1459
  · decide

theorem prime_236794781 : Nat.Prime 236794781 := by
  apply certify 28 236794781 3 [2, 2, 5, 223, 53093]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_223
    · exact prime_53093
  · decide

theorem prime_236966671 : Nat.Prime 236966671 := by
  apply certify 28 236966671 3 [2, 3, 3, 5, 19, 138577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_138577
  · decide

theorem prime_237152087 : Nat.Prime 237152087 := by
  apply certify 28 237152087 5 [2, 118576043]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_118576043
  · decide

theorem prime_240481691 : Nat.Prime 240481691 := by
  apply certify 28 240481691 2 [2, 5, 24048169]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_24048169
  · decide

theorem prime_241157989 : Nat.Prime 241157989 := by
  apply certify 28 241157989 2 [2, 2, 3, 3, 17, 394049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_394049
  · decide

theorem prime_245828173 : Nat.Prime 245828173 := by
  apply certify 28 245828173 2 [2, 2, 3, 139, 293, 503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_139
    · exact prime_293
    · exact prime_503
  · decide

theorem prime_248876179 : Nat.Prime 248876179 := by
  apply certify 28 248876179 2 [2, 3, 41479363]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41479363
  · decide

theorem prime_253960033 : Nat.Prime 253960033 := by
  apply certify 28 253960033 7 [2, 2, 2, 2, 2, 3, 2645417]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2645417
  · decide

theorem prime_255640247 : Nat.Prime 255640247 := by
  apply certify 28 255640247 5 [2, 43, 313, 9497]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_313
    · exact prime_9497
  · decide

theorem prime_257997139 : Nat.Prime 257997139 := by
  apply certify 28 257997139 2 [2, 3, 7, 2333, 2633]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_2333
    · exact prime_2633
  · decide

theorem prime_259918517 : Nat.Prime 259918517 := by
  apply certify 28 259918517 3 [2, 2, 11, 13, 41, 11083]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_13
    · exact prime_41
    · exact prime_11083
  · decide

theorem prime_261626279 : Nat.Prime 261626279 := by
  apply certify 28 261626279 13 [2, 130813139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_130813139
  · decide

theorem prime_262661183 : Nat.Prime 262661183 := by
  apply certify 28 262661183 5 [2, 7, 18761513]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_18761513
  · decide

theorem prime_262664561 : Nat.Prime 262664561 := by
  apply certify 28 262664561 6 [2, 2, 2, 2, 5, 3283307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_3283307
  · decide

theorem prime_265529857 : Nat.Prime 265529857 := by
  apply certify 28 265529857 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 172871]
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
    · exact prime_172871
  · decide

theorem prime_270481439 : Nat.Prime 270481439 := by
  apply certify 29 270481439 7 [2, 43, 3145133]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_3145133
  · decide

theorem prime_273720829 : Nat.Prime 273720829 := by
  apply certify 29 273720829 6 [2, 2, 3, 373, 61153]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_373
    · exact prime_61153
  · decide

theorem prime_275985847 : Nat.Prime 275985847 := by
  apply certify 29 275985847 3 [2, 3, 3, 3, 149, 34301]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_149
    · exact prime_34301
  · decide

theorem prime_278178091 : Nat.Prime 278178091 := by
  apply certify 29 278178091 2 [2, 3, 5, 9272603]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_9272603
  · decide

theorem prime_278957429 : Nat.Prime 278957429 := by
  apply certify 29 278957429 2 [2, 2, 59, 1182023]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_59
    · exact prime_1182023
  · decide

theorem prime_283896647 : Nat.Prime 283896647 := by
  apply certify 29 283896647 5 [2, 11, 1123, 11491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_1123
    · exact prime_11491
  · decide

theorem prime_284458777 : Nat.Prime 284458777 := by
  apply certify 29 284458777 5 [2, 2, 2, 3, 7, 79, 21433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_79
    · exact prime_21433
  · decide

theorem prime_287066071 : Nat.Prime 287066071 := by
  apply certify 29 287066071 12 [2, 3, 3, 5, 29, 109987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_29
    · exact prime_109987
  · decide

theorem prime_291792569 : Nat.Prime 291792569 := by
  apply certify 29 291792569 3 [2, 2, 2, 36474071]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_36474071
  · decide

theorem prime_292979077 : Nat.Prime 292979077 := by
  apply certify 29 292979077 5 [2, 2, 3, 13, 13, 73, 1979]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_13
    · exact prime_73
    · exact prime_1979
  · decide

theorem prime_293090341 : Nat.Prime 293090341 := by
  apply certify 29 293090341 2 [2, 2, 3, 5, 1249, 3911]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1249
    · exact prime_3911
  · decide

theorem prime_294287927 : Nat.Prime 294287927 := by
  apply certify 29 294287927 5 [2, 147143963]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_147143963
  · decide

theorem prime_295919291 : Nat.Prime 295919291 := by
  apply certify 29 295919291 2 [2, 5, 29591929]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_29591929
  · decide

theorem prime_296176523 : Nat.Prime 296176523 := by
  apply certify 29 296176523 2 [2, 19, 7794119]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_7794119
  · decide

theorem prime_298602487 : Nat.Prime 298602487 := by
  apply certify 29 298602487 3 [2, 3, 3, 7, 13, 182297]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_182297
  · decide

theorem prime_300129989 : Nat.Prime 300129989 := by
  apply certify 29 300129989 2 [2, 2, 1609, 46633]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1609
    · exact prime_46633
  · decide

theorem prime_300360803 : Nat.Prime 300360803 := by
  apply certify 29 300360803 5 [2, 7, 1741, 12323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1741
    · exact prime_12323
  · decide

theorem prime_301076843 : Nat.Prime 301076843 := by
  apply certify 29 301076843 2 [2, 11, 379, 36109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_379
    · exact prime_36109
  · decide

theorem prime_302773319 : Nat.Prime 302773319 := by
  apply certify 29 302773319 7 [2, 151386659]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_151386659
  · decide

theorem prime_304286887 : Nat.Prime 304286887 := by
  apply certify 29 304286887 3 [2, 3, 3, 31, 53, 10289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_31
    · exact prime_53
    · exact prime_10289
  · decide

theorem prime_304735423 : Nat.Prime 304735423 := by
  apply certify 29 304735423 3 [2, 3, 29, 1751353]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_1751353
  · decide

theorem prime_304981223 : Nat.Prime 304981223 := by
  apply certify 29 304981223 5 [2, 7, 13, 1675721]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_1675721
  · decide

theorem prime_305715929 : Nat.Prime 305715929 := by
  apply certify 29 305715929 3 [2, 2, 2, 7, 19, 287327]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_287327
  · decide

theorem prime_306556751 : Nat.Prime 306556751 := by
  apply certify 29 306556751 7 [2, 5, 5, 5, 17, 17, 4243]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_17
    · exact prime_17
    · exact prime_4243
  · decide

theorem prime_306606449 : Nat.Prime 306606449 := by
  apply certify 29 306606449 3 [2, 2, 2, 2, 127, 150889]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_127
    · exact prime_150889
  · decide

theorem prime_308388877 : Nat.Prime 308388877 := by
  apply certify 29 308388877 5 [2, 2, 3, 23, 149, 7499]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_149
    · exact prime_7499
  · decide

theorem prime_310661983 : Nat.Prime 310661983 := by
  apply certify 29 310661983 3 [2, 3, 3, 67, 173, 1489]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_67
    · exact prime_173
    · exact prime_1489
  · decide

theorem prime_310693781 : Nat.Prime 310693781 := by
  apply certify 29 310693781 2 [2, 2, 5, 31, 337, 1487]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_337
    · exact prime_1487
  · decide

theorem prime_316195463 : Nat.Prime 316195463 := by
  apply certify 29 316195463 5 [2, 11, 89, 167, 967]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_89
    · exact prime_167
    · exact prime_967
  · decide

theorem prime_318249133 : Nat.Prime 318249133 := by
  apply certify 29 318249133 2 [2, 2, 3, 29, 113, 8093]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_113
    · exact prime_8093
  · decide

theorem prime_320189983 : Nat.Prime 320189983 := by
  apply certify 29 320189983 3 [2, 3, 7, 449, 16979]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_449
    · exact prime_16979
  · decide

end OrdowskiPrimes.Supplement
