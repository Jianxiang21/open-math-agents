import PrimeBlock12

namespace OrdowskiPrimes.Supplement
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_502951071811 : Nat.Prime 502951071811 := by
  apply certify 39 502951071811 2 [2, 3, 5, 11, 229, 239, 27847]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_229
    · exact prime_239
    · exact prime_27847
  · decide

theorem prime_504236496539 : Nat.Prime 504236496539 := by
  apply certify 39 504236496539 2 [2, 5827, 43267247]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5827
    · exact prime_43267247
  · decide

theorem prime_508163251259 : Nat.Prime 508163251259 := by
  apply certify 39 508163251259 2 [2, 13, 59, 9829, 33703]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_59
    · exact prime_9829
    · exact prime_33703
  · decide

theorem prime_518013559859 : Nat.Prime 518013559859 := by
  apply certify 39 518013559859 2 [2, 17, 179, 1249, 68147]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_179
    · exact prime_1249
    · exact prime_68147
  · decide

theorem prime_542528256343 : Nat.Prime 542528256343 := by
  apply certify 39 542528256343 6 [2, 3, 43, 15817, 132947]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_15817
    · exact prime_132947
  · decide

theorem prime_546909232081 : Nat.Prime 546909232081 := by
  apply certify 39 546909232081 29 [2, 2, 2, 2, 3, 5, 47, 9181, 5281]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_47
    · exact prime_9181
    · exact prime_5281
  · decide

theorem prime_558178148789 : Nat.Prime 558178148789 := by
  apply certify 40 558178148789 2 [2, 2, 13, 29, 29, 1091, 11699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_29
    · exact prime_29
    · exact prime_1091
    · exact prime_11699
  · decide

theorem prime_564339951127 : Nat.Prime 564339951127 := by
  apply certify 40 564339951127 3 [2, 3, 3, 7, 73, 2141, 28657]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_73
    · exact prime_2141
    · exact prime_28657
  · decide

theorem prime_596229032953 : Nat.Prime 596229032953 := by
  apply certify 40 596229032953 13 [2, 2, 2, 3, 3, 3, 7, 7, 7, 17, 43, 101, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_43
    · exact prime_101
    · exact prime_109
  · decide

theorem prime_617593280831 : Nat.Prime 617593280831 := by
  apply certify 40 617593280831 7 [2, 5, 1171, 52740673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1171
    · exact prime_52740673
  · decide

theorem prime_624420613699 : Nat.Prime 624420613699 := by
  apply certify 40 624420613699 2 [2, 3, 7, 14867157469]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_14867157469
  · decide

theorem prime_631368762289 : Nat.Prime 631368762289 := by
  apply certify 40 631368762289 7 [2, 2, 2, 2, 3, 11, 1195774171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1195774171
  · decide

theorem prime_643364469023 : Nat.Prime 643364469023 := by
  apply certify 40 643364469023 5 [2, 11, 17, 877, 1961489]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_17
    · exact prime_877
    · exact prime_1961489
  · decide

theorem prime_649882767419 : Nat.Prime 649882767419 := by
  apply certify 40 649882767419 2 [2, 337759, 962051]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_337759
    · exact prime_962051
  · decide

theorem prime_654459030271 : Nat.Prime 654459030271 := by
  apply certify 40 654459030271 6 [2, 3, 3, 5, 53, 137203151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_53
    · exact prime_137203151
  · decide

theorem prime_660368509079 : Nat.Prime 660368509079 := by
  apply certify 40 660368509079 11 [2, 97, 3403961387]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_97
    · exact prime_3403961387
  · decide

theorem prime_665623648117 : Nat.Prime 665623648117 := by
  apply certify 40 665623648117 11 [2, 2, 3, 3, 3, 7, 7, 167, 421, 1789]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_167
    · exact prime_421
    · exact prime_1789
  · decide

theorem prime_681598656419 : Nat.Prime 681598656419 := by
  apply certify 40 681598656419 2 [2, 180779, 1885171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_180779
    · exact prime_1885171
  · decide

theorem prime_692183133359 : Nat.Prime 692183133359 := by
  apply certify 40 692183133359 7 [2, 449, 770805271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_449
    · exact prime_770805271
  · decide

theorem prime_697232281513 : Nat.Prime 697232281513 := by
  apply certify 40 697232281513 5 [2, 2, 2, 3, 13, 73, 643, 47609]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_73
    · exact prime_643
    · exact prime_47609
  · decide

theorem prime_697732948333 : Nat.Prime 697732948333 := by
  apply certify 40 697732948333 2 [2, 2, 3, 3, 7, 107, 25876463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_107
    · exact prime_25876463
  · decide

theorem prime_705606220373 : Nat.Prime 705606220373 := by
  apply certify 40 705606220373 2 [2, 2, 808651, 218143]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_808651
    · exact prime_218143
  · decide

theorem prime_713905700689 : Nat.Prime 713905700689 := by
  apply certify 40 713905700689 17 [2, 2, 2, 2, 3, 3, 4957678477]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_4957678477
  · decide

theorem prime_717856231717 : Nat.Prime 717856231717 := by
  apply certify 40 717856231717 2 [2, 2, 3, 3, 13, 31, 1471, 33637]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_31
    · exact prime_1471
    · exact prime_33637
  · decide

theorem prime_743097220421 : Nat.Prime 743097220421 := by
  apply certify 40 743097220421 2 [2, 2, 5, 37, 1004185433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_37
    · exact prime_1004185433
  · decide

theorem prime_757338849067 : Nat.Prime 757338849067 := by
  apply certify 40 757338849067 3 [2, 3, 126223141511]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_126223141511
  · decide

theorem prime_779278522229 : Nat.Prime 779278522229 := by
  apply certify 40 779278522229 2 [2, 2, 89, 1709, 1280857]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_89
    · exact prime_1709
    · exact prime_1280857
  · decide

theorem prime_785043262343 : Nat.Prime 785043262343 := by
  apply certify 40 785043262343 5 [2, 23, 17066157877]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_17066157877
  · decide

theorem prime_792145311077 : Nat.Prime 792145311077 := by
  apply certify 40 792145311077 2 [2, 2, 7, 1399, 20222233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_1399
    · exact prime_20222233
  · decide

theorem prime_793242962443 : Nat.Prime 793242962443 := by
  apply certify 40 793242962443 3 [2, 3, 3, 7, 23, 273720829]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_23
    · exact prime_273720829
  · decide

theorem prime_798155552347 : Nat.Prime 798155552347 := by
  apply certify 40 798155552347 2 [2, 3, 67, 89, 599, 37243]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_89
    · exact prime_599
    · exact prime_37243
  · decide

theorem prime_804590075299 : Nat.Prime 804590075299 := by
  apply certify 40 804590075299 2 [2, 3, 31, 41, 67, 107, 14717]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_41
    · exact prime_67
    · exact prime_107
    · exact prime_14717
  · decide

theorem prime_809299423703 : Nat.Prime 809299423703 := by
  apply certify 40 809299423703 7 [2, 7, 11, 5255191063]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_5255191063
  · decide

theorem prime_815098855913 : Nat.Prime 815098855913 := by
  apply certify 40 815098855913 3 [2, 2, 2, 11, 415787, 22277]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_415787
    · exact prime_22277
  · decide

theorem prime_825164817523 : Nat.Prime 825164817523 := by
  apply certify 40 825164817523 5 [2, 3, 19, 12007, 602839]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_12007
    · exact prime_602839
  · decide

theorem prime_868401883997 : Nat.Prime 868401883997 := by
  apply certify 40 868401883997 2 [2, 2, 23, 41, 223, 1032391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_41
    · exact prime_223
    · exact prime_1032391
  · decide

theorem prime_877377441659 : Nat.Prime 877377441659 := by
  apply certify 40 877377441659 2 [2, 31, 14151249059]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_14151249059
  · decide

theorem prime_879841003229 : Nat.Prime 879841003229 := by
  apply certify 40 879841003229 2 [2, 2, 11, 3259, 6135743]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_3259
    · exact prime_6135743
  · decide

theorem prime_889264867541 : Nat.Prime 889264867541 := by
  apply certify 40 889264867541 2 [2, 2, 5, 7, 6351891911]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_6351891911
  · decide

theorem prime_902428475449 : Nat.Prime 902428475449 := by
  apply certify 40 902428475449 11 [2, 2, 2, 3, 337, 577, 193373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_337
    · exact prime_577
    · exact prime_193373
  · decide

theorem prime_903472450871 : Nat.Prime 903472450871 := by
  apply certify 40 903472450871 14 [2, 5, 11, 11, 4327, 172561]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_4327
    · exact prime_172561
  · decide

theorem prime_911074207213 : Nat.Prime 911074207213 := by
  apply certify 40 911074207213 2 [2, 2, 3, 3, 3, 13, 293, 331, 6691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_293
    · exact prime_331
    · exact prime_6691
  · decide

theorem prime_920139684593 : Nat.Prime 920139684593 := by
  apply certify 40 920139684593 3 [2, 2, 2, 2, 853, 67419379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_853
    · exact prime_67419379
  · decide

theorem prime_985637240507 : Nat.Prime 985637240507 := by
  apply certify 40 985637240507 2 [2, 37, 6379, 2088011]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_6379
    · exact prime_2088011
  · decide

theorem prime_986802885283 : Nat.Prime 986802885283 := by
  apply certify 40 986802885283 3 [2, 3, 17, 521, 863, 21517]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_521
    · exact prime_863
    · exact prime_21517
  · decide

theorem prime_1016326502519 : Nat.Prime 1016326502519 := by
  apply certify 40 1016326502519 11 [2, 508163251259]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_508163251259
  · decide

theorem prime_1033591823983 : Nat.Prime 1033591823983 := by
  apply certify 40 1033591823983 5 [2, 3, 3, 3, 61, 109, 2878717]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_61
    · exact prime_109
    · exact prime_2878717
  · decide

theorem prime_1050004843453 : Nat.Prime 1050004843453 := by
  apply certify 40 1050004843453 2 [2, 2, 3, 3, 3, 71, 136933339]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_71
    · exact prime_136933339
  · decide

theorem prime_1072418648579 : Nat.Prime 1072418648579 := by
  apply certify 40 1072418648579 2 [2, 587, 913474147]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_587
    · exact prime_913474147
  · decide

theorem prime_1083246624701 : Nat.Prime 1083246624701 := by
  apply certify 40 1083246624701 2 [2, 2, 5, 5, 10832466247]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_10832466247
  · decide

theorem prime_1116696865633 : Nat.Prime 1116696865633 := by
  apply certify 41 1116696865633 5 [2, 2, 2, 2, 2, 3, 83, 140147699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_83
    · exact prime_140147699
  · decide

theorem prime_1116750083359 : Nat.Prime 1116750083359 := by
  apply certify 41 1116750083359 3 [2, 3, 7, 13, 17, 10037, 11987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_10037
    · exact prime_11987
  · decide

theorem prime_1199294862937 : Nat.Prime 1199294862937 := by
  apply certify 41 1199294862937 7 [2, 2, 2, 3, 191, 261626279]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_191
    · exact prime_261626279
  · decide

theorem prime_1242277137191 : Nat.Prime 1242277137191 := by
  apply certify 41 1242277137191 19 [2, 5, 73, 163, 443, 23567]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_73
    · exact prime_163
    · exact prime_443
    · exact prime_23567
  · decide

theorem prime_1281394363247 : Nat.Prime 1281394363247 := by
  apply certify 41 1281394363247 5 [2, 23, 27856399201]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_27856399201
  · decide

theorem prime_1329117781027 : Nat.Prime 1329117781027 := by
  apply certify 41 1329117781027 3 [2, 3, 7, 7, 4520808779]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_4520808779
  · decide

theorem prime_1331145240833 : Nat.Prime 1331145240833 := by
  apply certify 41 1331145240833 3 [2, 2, 2, 2, 2, 2, 2, 2, 11, 577, 819251]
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
    · exact prime_11
    · exact prime_577
    · exact prime_819251
  · decide

theorem prime_1336943834879 : Nat.Prime 1336943834879 := by
  apply certify 41 1336943834879 7 [2, 79, 1907, 4437163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_79
    · exact prime_1907
    · exact prime_4437163
  · decide

theorem prime_1340838418841 : Nat.Prime 1340838418841 := by
  apply certify 41 1340838418841 6 [2, 2, 2, 5, 139, 241157989]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_139
    · exact prime_241157989
  · decide

theorem prime_1397767379621 : Nat.Prime 1397767379621 := by
  apply certify 41 1397767379621 3 [2, 2, 5, 191, 365907691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_191
    · exact prime_365907691
  · decide

theorem prime_1449483965989 : Nat.Prime 1449483965989 := by
  apply certify 41 1449483965989 10 [2, 2, 3, 37, 383, 8523769]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_383
    · exact prime_8523769
  · decide

theorem prime_1489504827659 : Nat.Prime 1489504827659 := by
  apply certify 41 1489504827659 2 [2, 37, 223, 1301, 69379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_223
    · exact prime_1301
    · exact prime_69379
  · decide

theorem prime_1500716511449 : Nat.Prime 1500716511449 := by
  apply certify 41 1500716511449 3 [2, 2, 2, 7, 11, 23, 105922961]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_105922961
  · decide

theorem prime_1541025922049 : Nat.Prime 1541025922049 := by
  apply certify 41 1541025922049 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1504908127]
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
    · exact prime_1504908127
  · decide

theorem prime_1559123349989 : Nat.Prime 1559123349989 := by
  apply certify 41 1559123349989 2 [2, 2, 167, 2334016991]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_167
    · exact prime_2334016991
  · decide

theorem prime_1559204347087 : Nat.Prime 1559204347087 := by
  apply certify 41 1559204347087 5 [2, 3, 3, 86622463727]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_86622463727
  · decide

theorem prime_1572157683871 : Nat.Prime 1572157683871 := by
  apply certify 41 1572157683871 6 [2, 3, 5, 71, 1471, 501769]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_71
    · exact prime_1471
    · exact prime_501769
  · decide

theorem prime_1596876846241 : Nat.Prime 1596876846241 := by
  apply certify 41 1596876846241 7 [2, 2, 2, 2, 2, 3, 5, 13, 557, 459443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_557
    · exact prime_459443
  · decide

theorem prime_1622552152531 : Nat.Prime 1622552152531 := by
  apply certify 41 1622552152531 3 [2, 3, 5, 54085071751]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_54085071751
  · decide

theorem prime_1671867122281 : Nat.Prime 1671867122281 := by
  apply certify 41 1671867122281 7 [2, 2, 2, 3, 5, 17, 7459, 109873]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_7459
    · exact prime_109873
  · decide

theorem prime_1708544226071 : Nat.Prime 1708544226071 := by
  apply certify 41 1708544226071 11 [2, 5, 11, 47, 330472771]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_47
    · exact prime_330472771
  · decide

theorem prime_1812967941689 : Nat.Prime 1812967941689 := by
  apply certify 41 1812967941689 3 [2, 2, 2, 19, 53, 225045673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_53
    · exact prime_225045673
  · decide

theorem prime_1874660691227 : Nat.Prime 1874660691227 := by
  apply certify 41 1874660691227 2 [2, 6793, 14177, 9733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_6793
    · exact prime_14177
    · exact prime_9733
  · decide

theorem prime_1883542912057 : Nat.Prime 1883542912057 := by
  apply certify 41 1883542912057 10 [2, 2, 2, 3, 3, 13, 31, 3137, 20693]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_31
    · exact prime_3137
    · exact prime_20693
  · decide

theorem prime_1889130982273 : Nat.Prime 1889130982273 := by
  apply certify 41 1889130982273 5 [2, 2, 2, 2, 2, 2, 2, 3, 23, 213896171]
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
    · exact prime_23
    · exact prime_213896171
  · decide

theorem prime_1893624835847 : Nat.Prime 1893624835847 := by
  apply certify 41 1893624835847 5 [2, 23, 41, 1004042861]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_41
    · exact prime_1004042861
  · decide

theorem prime_1905887422939 : Nat.Prime 1905887422939 := by
  apply certify 41 1905887422939 3 [2, 3, 173, 797, 2303783]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_173
    · exact prime_797
    · exact prime_2303783
  · decide

theorem prime_1924082406053 : Nat.Prime 1924082406053 := by
  apply certify 41 1924082406053 2 [2, 2, 41, 101, 139, 835687]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_41
    · exact prime_101
    · exact prime_139
    · exact prime_835687
  · decide

theorem prime_1980441147733 : Nat.Prime 1980441147733 := by
  apply certify 41 1980441147733 2 [2, 2, 3, 71, 1619, 1435739]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_71
    · exact prime_1619
    · exact prime_1435739
  · decide

theorem prime_1986467574037 : Nat.Prime 1986467574037 := by
  apply certify 41 1986467574037 2 [2, 2, 3, 11, 937, 1277, 12577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_937
    · exact prime_1277
    · exact prime_12577
  · decide

theorem prime_2050898478989 : Nat.Prime 2050898478989 := by
  apply certify 41 2050898478989 2 [2, 2, 263, 1949523269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_263
    · exact prime_1949523269
  · decide

theorem prime_2062226132693 : Nat.Prime 2062226132693 := by
  apply certify 41 2062226132693 2 [2, 2, 11, 139, 337185437]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_139
    · exact prime_337185437
  · decide

theorem prime_2093180574313 : Nat.Prime 2093180574313 := by
  apply certify 41 2093180574313 5 [2, 2, 2, 3, 3, 3, 19, 83, 6144991]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_19
    · exact prime_83
    · exact prime_6144991
  · decide

theorem prime_2170113025373 : Nat.Prime 2170113025373 := by
  apply certify 41 2170113025373 2 [2, 2, 542528256343]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_542528256343
  · decide

theorem prime_2171407244891 : Nat.Prime 2171407244891 := by
  apply certify 41 2171407244891 2 [2, 5, 13, 16703132653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_16703132653
  · decide

theorem prime_2256936521407 : Nat.Prime 2256936521407 := by
  apply certify 42 2256936521407 3 [2, 3, 7, 83, 60923, 10627]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_83
    · exact prime_60923
    · exact prime_10627
  · decide

theorem prime_2296648430393 : Nat.Prime 2296648430393 := by
  apply certify 42 2296648430393 3 [2, 2, 2, 287081053799]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_287081053799
  · decide

theorem prime_2416495902151 : Nat.Prime 2416495902151 := by
  apply certify 42 2416495902151 6 [2, 3, 5, 5, 11, 19, 89, 866081]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_19
    · exact prime_89
    · exact prime_866081
  · decide

theorem prime_2427556566431 : Nat.Prime 2427556566431 := by
  apply certify 42 2427556566431 17 [2, 5, 233, 45863, 22717]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_233
    · exact prime_45863
    · exact prime_22717
  · decide

theorem prime_2436569718923 : Nat.Prime 2436569718923 := by
  apply certify 42 2436569718923 2 [2, 16553, 73599037]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_16553
    · exact prime_73599037
  · decide

theorem prime_2449147930699 : Nat.Prime 2449147930699 := by
  apply certify 42 2449147930699 7 [2, 3, 7, 31, 509, 3695611]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_31
    · exact prime_509
    · exact prime_3695611
  · decide

theorem prime_2511322993189 : Nat.Prime 2511322993189 := by
  apply certify 42 2511322993189 6 [2, 2, 3, 3, 69758972033]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_69758972033
  · decide

theorem prime_2542032104401 : Nat.Prime 2542032104401 := by
  apply certify 42 2542032104401 7 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 193, 406517]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_193
    · exact prime_406517
  · decide

theorem prime_2576897431769 : Nat.Prime 2576897431769 := by
  apply certify 42 2576897431769 3 [2, 2, 2, 11, 1321, 22167241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_1321
    · exact prime_22167241
  · decide

theorem prime_2636849569537 : Nat.Prime 2636849569537 := by
  apply certify 42 2636849569537 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 13, 17, 246599]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_246599
  · decide

theorem prime_2654402528233 : Nat.Prime 2654402528233 := by
  apply certify 42 2654402528233 17 [2, 2, 2, 3, 3, 7, 7, 13, 137, 383, 1103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_137
    · exact prime_383
    · exact prime_1103
  · decide

theorem prime_2666579293867 : Nat.Prime 2666579293867 := by
  apply certify 42 2666579293867 2 [2, 3, 129553, 3430487]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_129553
    · exact prime_3430487
  · decide

theorem prime_2668699568107 : Nat.Prime 2668699568107 := by
  apply certify 42 2668699568107 3 [2, 3, 3, 11, 13, 821, 1262839]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_821
    · exact prime_1262839
  · decide

theorem prime_2764949464631 : Nat.Prime 2764949464631 := by
  apply certify 42 2764949464631 7 [2, 5, 276494946463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_276494946463
  · decide

theorem prime_2853939379177 : Nat.Prime 2853939379177 := by
  apply certify 42 2853939379177 5 [2, 2, 2, 3, 3, 3, 3, 359, 1567, 7829]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_359
    · exact prime_1567
    · exact prime_7829
  · decide

theorem prime_2884146010481 : Nat.Prime 2884146010481 := by
  apply certify 42 2884146010481 3 [2, 2, 2, 2, 5, 7, 31, 953, 174331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_31
    · exact prime_953
    · exact prime_174331
  · decide

theorem prime_2925052667519 : Nat.Prime 2925052667519 := by
  apply certify 42 2925052667519 11 [2, 241, 1019, 5955421]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_241
    · exact prime_1019
    · exact prime_5955421
  · decide

theorem prime_2949927393059 : Nat.Prime 2949927393059 := by
  apply certify 42 2949927393059 2 [2, 131, 179, 263, 239167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_131
    · exact prime_179
    · exact prime_263
    · exact prime_239167
  · decide

theorem prime_3032090373997 : Nat.Prime 3032090373997 := by
  apply certify 42 3032090373997 2 [2, 2, 3, 3, 41, 2137, 961283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_41
    · exact prime_2137
    · exact prime_961283
  · decide

theorem prime_3038465120489 : Nat.Prime 3038465120489 := by
  apply certify 42 3038465120489 3 [2, 2, 2, 7, 54258305723]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_54258305723
  · decide

theorem prime_3078554993183 : Nat.Prime 3078554993183 := by
  apply certify 42 3078554993183 5 [2, 359, 449, 9549401]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_359
    · exact prime_449
    · exact prime_9549401
  · decide

theorem prime_3223193258627 : Nat.Prime 3223193258627 := by
  apply certify 42 3223193258627 2 [2, 11, 19, 59, 409, 319547]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_19
    · exact prime_59
    · exact prime_409
    · exact prime_319547
  · decide

theorem prime_3229875108541 : Nat.Prime 3229875108541 := by
  apply certify 42 3229875108541 18 [2, 2, 3, 3, 3, 3, 5, 3847, 518261]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_3847
    · exact prime_518261
  · decide

theorem prime_3290661614497 : Nat.Prime 3290661614497 := by
  apply certify 42 3290661614497 7 [2, 2, 2, 2, 2, 3, 34277725151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_34277725151
  · decide

theorem prime_3349894329151 : Nat.Prime 3349894329151 := by
  apply certify 42 3349894329151 3 [2, 3, 5, 5, 19, 1175401519]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_19
    · exact prime_1175401519
  · decide

theorem prime_3387304861513 : Nat.Prime 3387304861513 := by
  apply certify 42 3387304861513 5 [2, 2, 2, 3, 11, 13, 79, 12493379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_79
    · exact prime_12493379
  · decide

theorem prime_3404282552963 : Nat.Prime 3404282552963 := by
  apply certify 42 3404282552963 2 [2, 113, 15063197137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_113
    · exact prime_15063197137
  · decide

theorem prime_3493283132473 : Nat.Prime 3493283132473 := by
  apply certify 42 3493283132473 11 [2, 2, 2, 3, 7, 67, 83, 3739139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_67
    · exact prime_83
    · exact prime_3739139
  · decide

theorem prime_3551293895473 : Nat.Prime 3551293895473 := by
  apply certify 42 3551293895473 5 [2, 2, 2, 2, 3, 3, 3, 3, 8111, 337837]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_8111
    · exact prime_337837
  · decide

theorem prime_3598703073239 : Nat.Prime 3598703073239 := by
  apply certify 42 3598703073239 7 [2, 7, 7, 13, 29, 71, 1371893]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_29
    · exact prime_71
    · exact prime_1371893
  · decide

theorem prime_3613677740357 : Nat.Prime 3613677740357 := by
  apply certify 42 3613677740357 2 [2, 2, 1499, 3547, 169913]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1499
    · exact prime_3547
    · exact prime_169913
  · decide

theorem prime_3698029454347 : Nat.Prime 3698029454347 := by
  apply certify 42 3698029454347 5 [2, 3, 3, 1279, 160630243]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1279
    · exact prime_160630243
  · decide

theorem prime_3705559684987 : Nat.Prime 3705559684987 := by
  apply certify 42 3705559684987 2 [2, 3, 617593280831]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_617593280831
  · decide

theorem prime_3708661013149 : Nat.Prime 3708661013149 := by
  apply certify 42 3708661013149 6 [2, 2, 3, 7, 7, 13, 485172817]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_485172817
  · decide

theorem prime_3837582762547 : Nat.Prime 3837582762547 := by
  apply certify 42 3837582762547 3 [2, 3, 13, 19, 2589462053]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_19
    · exact prime_2589462053
  · decide

theorem prime_3937309370329 : Nat.Prime 3937309370329 := by
  apply certify 42 3937309370329 21 [2, 2, 2, 3, 29, 29, 31, 6292607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_29
    · exact prime_31
    · exact prime_6292607
  · decide

theorem prime_4140510107707 : Nat.Prime 4140510107707 := by
  apply certify 42 4140510107707 3 [2, 3, 3, 7, 241, 251, 543241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_241
    · exact prime_251
    · exact prime_543241
  · decide

theorem prime_4155344716619 : Nat.Prime 4155344716619 := by
  apply certify 42 4155344716619 2 [2, 17, 122216021077]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_122216021077
  · decide

theorem prime_4166060379323 : Nat.Prime 4166060379323 := by
  apply certify 42 4166060379323 2 [2, 142097, 14659213]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_142097
    · exact prime_14659213
  · decide

theorem prime_4206820796303 : Nat.Prime 4206820796303 := by
  apply certify 42 4206820796303 5 [2, 19, 359, 5693, 54167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_359
    · exact prime_5693
    · exact prime_54167
  · decide

theorem prime_4278469965817 : Nat.Prime 4278469965817 := by
  apply certify 42 4278469965817 5 [2, 2, 2, 3, 178269581909]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_178269581909
  · decide

theorem prime_4286876369173 : Nat.Prime 4286876369173 := by
  apply certify 42 4286876369173 6 [2, 2, 3, 103, 3468346577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_103
    · exact prime_3468346577
  · decide

theorem prime_4341614654131 : Nat.Prime 4341614654131 := by
  apply certify 42 4341614654131 14 [2, 3, 5, 13, 179, 263, 236471]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_179
    · exact prime_263
    · exact prime_236471
  · decide

theorem prime_4463627917817 : Nat.Prime 4463627917817 := by
  apply certify 43 4463627917817 3 [2, 2, 2, 5737, 97255271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5737
    · exact prime_97255271
  · decide

theorem prime_4565768858663 : Nat.Prime 4565768858663 := by
  apply certify 43 4565768858663 5 [2, 11, 229, 307, 2952007]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_229
    · exact prime_307
    · exact prime_2952007
  · decide

theorem prime_4579919176979 : Nat.Prime 4579919176979 := by
  apply certify 43 4579919176979 2 [2, 29, 1321, 5351, 11171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_1321
    · exact prime_5351
    · exact prime_11171
  · decide

theorem prime_4729467667571 : Nat.Prime 4729467667571 := by
  apply certify 43 4729467667571 2 [2, 5, 71, 6661222067]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_71
    · exact prime_6661222067
  · decide

theorem prime_4942304775769 : Nat.Prime 4942304775769 := by
  apply certify 43 4942304775769 17 [2, 2, 2, 3, 5779, 35634083]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5779
    · exact prime_35634083
  · decide

theorem prime_5059753781311 : Nat.Prime 5059753781311 := by
  apply certify 43 5059753781311 6 [2, 3, 3, 5, 4327, 12992717]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_4327
    · exact prime_12992717
  · decide

theorem prime_5503854532837 : Nat.Prime 5503854532837 := by
  apply certify 43 5503854532837 2 [2, 2, 3, 11, 101, 977, 422549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_101
    · exact prime_977
    · exact prime_422549
  · decide

theorem prime_5557216988441 : Nat.Prime 5557216988441 := by
  apply certify 43 5557216988441 6 [2, 2, 2, 5, 13, 13, 822073519]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_822073519
  · decide

theorem prime_5663299030031 : Nat.Prime 5663299030031 := by
  apply certify 43 5663299030031 11 [2, 5, 23, 24623039261]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_23
    · exact prime_24623039261
  · decide

theorem prime_5808630543613 : Nat.Prime 5808630543613 := by
  apply certify 43 5808630543613 6 [2, 2, 3, 13, 277, 134421701]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_277
    · exact prime_134421701
  · decide

theorem prime_6546246074393 : Nat.Prime 6546246074393 := by
  apply certify 43 6546246074393 3 [2, 2, 2, 499, 1639841201]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_499
    · exact prime_1639841201
  · decide

theorem prime_6568944549383 : Nat.Prime 6568944549383 := by
  apply certify 43 6568944549383 5 [2, 1321, 2486352971]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_1321
    · exact prime_2486352971
  · decide

theorem prime_6625614316361 : Nat.Prime 6625614316361 := by
  apply certify 43 6625614316361 3 [2, 2, 2, 5, 13, 13, 2423, 404507]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_2423
    · exact prime_404507
  · decide

theorem prime_6717822682279 : Nat.Prime 6717822682279 := by
  apply certify 43 6717822682279 3 [2, 3, 17, 107, 615523427]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_107
    · exact prime_615523427
  · decide

theorem prime_6895012858219 : Nat.Prime 6895012858219 := by
  apply certify 43 6895012858219 2 [2, 3, 3, 71, 149, 2903, 12473]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_71
    · exact prime_149
    · exact prime_2903
    · exact prime_12473
  · decide

theorem prime_6960724389323 : Nat.Prime 6960724389323 := by
  apply certify 43 6960724389323 2 [2, 11, 919, 344283529]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_919
    · exact prime_344283529
  · decide

theorem prime_7100104701553 : Nat.Prime 7100104701553 := by
  apply certify 43 7100104701553 7 [2, 2, 2, 2, 3, 101, 1464543049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_101
    · exact prime_1464543049
  · decide

theorem prime_7153684244723 : Nat.Prime 7153684244723 := by
  apply certify 43 7153684244723 2 [2, 4219, 847793819]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_4219
    · exact prime_847793819
  · decide

theorem prime_7334531579057 : Nat.Prime 7334531579057 := by
  apply certify 43 7334531579057 3 [2, 2, 2, 2, 11, 41673474881]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_41673474881
  · decide

theorem prime_7376823763801 : Nat.Prime 7376823763801 := by
  apply certify 43 7376823763801 11 [2, 2, 2, 3, 5, 5, 12294706273]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_12294706273
  · decide

theorem prime_7568874661177 : Nat.Prime 7568874661177 := by
  apply certify 43 7568874661177 15 [2, 2, 2, 3, 3, 47, 257, 379, 22963]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_47
    · exact prime_257
    · exact prime_379
    · exact prime_22963
  · decide

theorem prime_7655123166443 : Nat.Prime 7655123166443 := by
  apply certify 43 7655123166443 2 [2, 31, 5351, 23074141]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_5351
    · exact prime_23074141
  · decide

theorem prime_7852969534471 : Nat.Prime 7852969534471 := by
  apply certify 43 7852969534471 6 [2, 3, 5, 22717, 11522897]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_22717
    · exact prime_11522897
  · decide

theorem prime_7959858107441 : Nat.Prime 7959858107441 := by
  apply certify 43 7959858107441 3 [2, 2, 2, 2, 5, 23, 108877, 39733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_23
    · exact prime_108877
    · exact prime_39733
  · decide

theorem prime_7974949128037 : Nat.Prime 7974949128037 := by
  apply certify 43 7974949128037 2 [2, 2, 3, 11, 151, 400107823]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_151
    · exact prime_400107823
  · decide

theorem prime_8011589114047 : Nat.Prime 8011589114047 := by
  apply certify 43 8011589114047 3 [2, 3, 7, 7, 89, 491, 623591]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_89
    · exact prime_491
    · exact prime_623591
  · decide

theorem prime_8280010234579 : Nat.Prime 8280010234579 := by
  apply certify 43 8280010234579 2 [2, 3, 37, 61, 611431859]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_61
    · exact prime_611431859
  · decide

theorem prime_8310689433239 : Nat.Prime 8310689433239 := by
  apply certify 43 8310689433239 7 [2, 4155344716619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_4155344716619
  · decide

theorem prime_8374638074623 : Nat.Prime 8374638074623 := by
  apply certify 43 8374638074623 5 [2, 3, 191, 7307712107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_191
    · exact prime_7307712107
  · decide

theorem prime_8726453942603 : Nat.Prime 8726453942603 := by
  apply certify 43 8726453942603 5 [2, 11, 396656997391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_396656997391
  · decide

theorem prime_9242677296049 : Nat.Prime 9242677296049 := by
  apply certify 44 9242677296049 11 [2, 2, 2, 2, 3, 7, 19, 1447787797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_1447787797
  · decide

theorem prime_9259506704969 : Nat.Prime 9259506704969 := by
  apply certify 44 9259506704969 3 [2, 2, 2, 13, 119971, 742127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_119971
    · exact prime_742127
  · decide

theorem prime_9324256005593 : Nat.Prime 9324256005593 := by
  apply certify 44 9324256005593 3 [2, 2, 2, 11, 101, 1049083709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_101
    · exact prime_1049083709
  · decide

theorem prime_9603658179277 : Nat.Prime 9603658179277 := by
  apply certify 44 9603658179277 2 [2, 2, 3, 7, 114329264039]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_114329264039
  · decide

theorem prime_9669441288919 : Nat.Prime 9669441288919 := by
  apply certify 44 9669441288919 11 [2, 3, 17, 1455683, 65123]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_1455683
    · exact prime_65123
  · decide

theorem prime_9754572351647 : Nat.Prime 9754572351647 := by
  apply certify 44 9754572351647 5 [2, 1861, 2713, 966011]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_1861
    · exact prime_2713
    · exact prime_966011
  · decide

theorem prime_9841643527717 : Nat.Prime 9841643527717 := by
  apply certify 44 9841643527717 2 [2, 2, 3, 3, 7, 11, 13, 32563, 8387]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_32563
    · exact prime_8387
  · decide

theorem prime_9914080683893 : Nat.Prime 9914080683893 := by
  apply certify 44 9914080683893 2 [2, 2, 7, 11, 101, 277, 1150537]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_101
    · exact prime_277
    · exact prime_1150537
  · decide

theorem prime_9947670130141 : Nat.Prime 9947670130141 := by
  apply certify 44 9947670130141 2 [2, 2, 3, 5, 64013, 2590013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_64013
    · exact prime_2590013
  · decide

theorem prime_10199301260417 : Nat.Prime 10199301260417 := by
  apply certify 44 10199301260417 3 [2, 2, 2, 2, 2, 2, 2, 41, 233, 1187, 7027]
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
    · exact prime_41
    · exact prime_233
    · exact prime_1187
    · exact prime_7027
  · decide

theorem prime_10300639950719 : Nat.Prime 10300639950719 := by
  apply certify 44 10300639950719 29 [2, 13, 191, 4933, 420481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_191
    · exact prime_4933
    · exact prime_420481
  · decide

theorem prime_10379716872449 : Nat.Prime 10379716872449 := by
  apply certify 44 10379716872449 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 11, 281, 523, 3583]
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
    · exact prime_7
    · exact prime_11
    · exact prime_281
    · exact prime_523
    · exact prime_3583
  · decide

theorem prime_10800563679673 : Nat.Prime 10800563679673 := by
  apply certify 44 10800563679673 5 [2, 2, 2, 3, 13, 569, 60838649]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_569
    · exact prime_60838649
  · decide

theorem prime_11112169538273 : Nat.Prime 11112169538273 := by
  apply certify 44 11112169538273 3 [2, 2, 2, 2, 2, 11, 31568663461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_31568663461
  · decide

theorem prime_11166910963643 : Nat.Prime 11166910963643 := by
  apply certify 44 11166910963643 5 [2, 7, 29, 38393, 716399]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_29
    · exact prime_38393
    · exact prime_716399
  · decide

theorem prime_12022780266253 : Nat.Prime 12022780266253 := by
  apply certify 44 12022780266253 5 [2, 2, 3, 3, 7, 31, 37, 53, 647, 1213]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_31
    · exact prime_37
    · exact prime_53
    · exact prime_647
    · exact prime_1213
  · decide

theorem prime_12177729943697 : Nat.Prime 12177729943697 := by
  apply certify 44 12177729943697 3 [2, 2, 2, 2, 1709, 445352909]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1709
    · exact prime_445352909
  · decide

theorem prime_12486475766987 : Nat.Prime 12486475766987 := by
  apply certify 44 12486475766987 2 [2, 13, 13, 36942235997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_13
    · exact prime_36942235997
  · decide

theorem prime_13028443469347 : Nat.Prime 13028443469347 := by
  apply certify 44 13028443469347 2 [2, 3, 2171407244891]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2171407244891
  · decide

theorem prime_13065760992551 : Nat.Prime 13065760992551 := by
  apply certify 44 13065760992551 7 [2, 5, 5, 7, 31, 1204217603]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_31
    · exact prime_1204217603
  · decide

theorem prime_14394310720721 : Nat.Prime 14394310720721 := by
  apply certify 44 14394310720721 3 [2, 2, 2, 2, 5, 7, 7, 73, 523, 96179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_73
    · exact prime_523
    · exact prime_96179
  · decide

theorem prime_14849655309199 : Nat.Prime 14849655309199 := by
  apply certify 44 14849655309199 3 [2, 3, 3, 3, 274993616837]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_274993616837
  · decide

theorem prime_14886910659871 : Nat.Prime 14886910659871 := by
  apply certify 44 14886910659871 3 [2, 3, 3, 5, 53, 3120945631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_53
    · exact prime_3120945631
  · decide

theorem prime_15019233093419 : Nat.Prime 15019233093419 := by
  apply certify 44 15019233093419 2 [2, 367, 397, 51541991]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_367
    · exact prime_397
    · exact prime_51541991
  · decide

theorem prime_15033625676569 : Nat.Prime 15033625676569 := by
  apply certify 44 15033625676569 14 [2, 2, 2, 3, 3, 3, 97613, 713021]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_97613
    · exact prime_713021
  · decide

theorem prime_15085298221079 : Nat.Prime 15085298221079 := by
  apply certify 44 15085298221079 7 [2, 149, 50621806111]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_149
    · exact prime_50621806111
  · decide

theorem prime_15350331050189 : Nat.Prime 15350331050189 := by
  apply certify 44 15350331050189 2 [2, 2, 3837582762547]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3837582762547
  · decide

theorem prime_16025716737659 : Nat.Prime 16025716737659 := by
  apply certify 44 16025716737659 2 [2, 340111, 23559539]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_340111
    · exact prime_23559539
  · decide

theorem prime_16966092944357 : Nat.Prime 16966092944357 := by
  apply certify 44 16966092944357 3 [2, 2, 23, 184414053743]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_184414053743
  · decide

theorem prime_17009994567691 : Nat.Prime 17009994567691 := by
  apply certify 44 17009994567691 3 [2, 3, 3, 5, 53, 3566036597]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_53
    · exact prime_3566036597
  · decide

theorem prime_17307906622987 : Nat.Prime 17307906622987 := by
  apply certify 44 17307906622987 3 [2, 3, 7, 347, 1187587939]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_347
    · exact prime_1187587939
  · decide

theorem prime_17999212159319 : Nat.Prime 17999212159319 := by
  apply certify 45 17999212159319 17 [2, 13, 1453, 476446931]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_1453
    · exact prime_476446931
  · decide

theorem prime_18615417046999 : Nat.Prime 18615417046999 := by
  apply certify 45 18615417046999 3 [2, 3, 613, 5061287941]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_613
    · exact prime_5061287941
  · decide

theorem prime_18704233637809 : Nat.Prime 18704233637809 := by
  apply certify 45 18704233637809 13 [2, 2, 2, 2, 3, 389671534121]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_389671534121
  · decide

theorem prime_18738221218373 : Nat.Prime 18738221218373 := by
  apply certify 45 18738221218373 2 [2, 2, 19, 23, 4651, 2304839]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_23
    · exact prime_4651
    · exact prime_2304839
  · decide

theorem prime_19506662992273 : Nat.Prime 19506662992273 := by
  apply certify 45 19506662992273 10 [2, 2, 2, 2, 3, 406388812339]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_406388812339
  · decide

theorem prime_19812134671661 : Nat.Prime 19812134671661 := by
  apply certify 45 19812134671661 2 [2, 2, 5, 59, 14929, 1124653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_59
    · exact prime_14929
    · exact prime_1124653
  · decide

theorem prime_19944501354863 : Nat.Prime 19944501354863 := by
  apply certify 45 19944501354863 5 [2, 7, 139, 10248972947]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_139
    · exact prime_10248972947
  · decide

theorem prime_20075821124101 : Nat.Prime 20075821124101 := by
  apply certify 45 20075821124101 10 [2, 2, 3, 5, 5, 7, 47, 103, 1974781]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_47
    · exact prime_103
    · exact prime_1974781
  · decide

theorem prime_20310512796971 : Nat.Prime 20310512796971 := by
  apply certify 45 20310512796971 2 [2, 5, 11, 184641025427]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_184641025427
  · decide

theorem prime_20609068165981 : Nat.Prime 20609068165981 := by
  apply certify 45 20609068165981 17 [2, 2, 3, 5, 7, 49069209919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_49069209919
  · decide

theorem prime_21248191357303 : Nat.Prime 21248191357303 := by
  apply certify 45 21248191357303 3 [2, 3, 7, 13, 38916101387]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_38916101387
  · decide

theorem prime_21632917480523 : Nat.Prime 21632917480523 := by
  apply certify 45 21632917480523 2 [2, 19, 1951, 291792569]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_1951
    · exact prime_291792569
  · decide

theorem prime_21785827809881 : Nat.Prime 21785827809881 := by
  apply certify 45 21785827809881 3 [2, 2, 2, 5, 29, 743, 25277101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_743
    · exact prime_25277101
  · decide

theorem prime_21876997541573 : Nat.Prime 21876997541573 := by
  apply certify 45 21876997541573 2 [2, 2, 41, 163, 818382371]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_41
    · exact prime_163
    · exact prime_818382371
  · decide

theorem prime_22331759807939 : Nat.Prime 22331759807939 := by
  apply certify 45 22331759807939 2 [2, 7, 7, 23, 293, 33814379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_23
    · exact prime_293
    · exact prime_33814379
  · decide

theorem prime_22438631488193 : Nat.Prime 22438631488193 := by
  apply certify 45 22438631488193 3 [2, 2, 2, 2, 2, 2, 3296479, 106357]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3296479
    · exact prime_106357
  · decide

theorem prime_22479447627851 : Nat.Prime 22479447627851 := by
  apply certify 45 22479447627851 6 [2, 5, 5, 120293, 3737449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_120293
    · exact prime_3737449
  · decide

theorem prime_22532918942713 : Nat.Prime 22532918942713 := by
  apply certify 45 22532918942713 5 [2, 2, 2, 3, 19, 23, 52711, 40759]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_23
    · exact prime_52711
    · exact prime_40759
  · decide

theorem prime_22637526323831 : Nat.Prime 22637526323831 := by
  apply certify 45 22637526323831 22 [2, 5, 11, 83, 2479466191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_83
    · exact prime_2479466191
  · decide

theorem prime_22913170038427 : Nat.Prime 22913170038427 := by
  apply certify 45 22913170038427 2 [2, 3, 193, 19786848047]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_193
    · exact prime_19786848047
  · decide

theorem prime_23130579616843 : Nat.Prime 23130579616843 := by
  apply certify 45 23130579616843 2 [2, 3, 33377, 115501591]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_33377
    · exact prime_115501591
  · decide

theorem prime_24795616073729 : Nat.Prime 24795616073729 := by
  apply certify 45 24795616073729 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1621, 7468991]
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
    · exact prime_1621
    · exact prime_7468991
  · decide

theorem prime_26089573799633 : Nat.Prime 26089573799633 := by
  apply certify 45 26089573799633 5 [2, 2, 2, 2, 7, 1227157, 189823]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_1227157
    · exact prime_189823
  · decide

theorem prime_26781767506903 : Nat.Prime 26781767506903 := by
  apply certify 45 26781767506903 3 [2, 3, 4463627917817]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4463627917817
  · decide

theorem prime_27334444895201 : Nat.Prime 27334444895201 := by
  apply certify 45 27334444895201 3 [2, 2, 2, 2, 2, 5, 5, 491, 69588709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_491
    · exact prime_69588709
  · decide

theorem prime_27537623377513 : Nat.Prime 27537623377513 := by
  apply certify 45 27537623377513 5 [2, 2, 2, 3, 157, 683, 10700273]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_157
    · exact prime_683
    · exact prime_10700273
  · decide

theorem prime_27943619318779 : Nat.Prime 27943619318779 := by
  apply certify 45 27943619318779 2 [2, 3, 96221, 48401803]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_96221
    · exact prime_48401803
  · decide

theorem prime_28271778417247 : Nat.Prime 28271778417247 := by
  apply certify 45 28271778417247 3 [2, 3, 7, 13, 51779813951]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_51779813951
  · decide

theorem prime_28953227639461 : Nat.Prime 28953227639461 := by
  apply certify 45 28953227639461 10 [2, 2, 3, 5, 383, 3109, 405253]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_383
    · exact prime_3109
    · exact prime_405253
  · decide

theorem prime_28997950825813 : Nat.Prime 28997950825813 := by
  apply certify 45 28997950825813 2 [2, 2, 3, 2416495902151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2416495902151
  · decide

theorem prime_30700662100379 : Nat.Prime 30700662100379 := by
  apply certify 45 30700662100379 2 [2, 15350331050189]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_15350331050189
  · decide

theorem prime_30793825821817 : Nat.Prime 30793825821817 := by
  apply certify 45 30793825821817 5 [2, 2, 2, 3, 3, 276337, 1547719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_276337
    · exact prime_1547719
  · decide

theorem prime_31607041191007 : Nat.Prime 31607041191007 := by
  apply certify 45 31607041191007 3 [2, 3, 17, 61, 223, 331, 68821]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_61
    · exact prime_223
    · exact prime_331
    · exact prime_68821
  · decide

theorem prime_32044676972767 : Nat.Prime 32044676972767 := by
  apply certify 45 32044676972767 5 [2, 3, 17, 31, 257, 1087, 36277]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_31
    · exact prime_257
    · exact prime_1087
    · exact prime_36277
  · decide

theorem prime_32046356456189 : Nat.Prime 32046356456189 := by
  apply certify 45 32046356456189 2 [2, 2, 8011589114047]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_8011589114047
  · decide

theorem prime_32859953724539 : Nat.Prime 32859953724539 := by
  apply certify 45 32859953724539 2 [2, 163, 281, 571, 628213]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_163
    · exact prime_281
    · exact prime_571
    · exact prime_628213
  · decide

theorem prime_32893208665571 : Nat.Prime 32893208665571 := by
  apply certify 45 32893208665571 2 [2, 5, 11, 37, 6073, 1330787]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_37
    · exact prime_6073
    · exact prime_1330787
  · decide

theorem prime_33694388517941 : Nat.Prime 33694388517941 := by
  apply certify 45 33694388517941 2 [2, 2, 5, 3229, 10331, 50503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_3229
    · exact prime_10331
    · exact prime_50503
  · decide

theorem prime_34792995365573 : Nat.Prime 34792995365573 := by
  apply certify 45 34792995365573 2 [2, 2, 31, 263, 23957, 44533]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_263
    · exact prime_23957
    · exact prime_44533
  · decide

theorem prime_35672967106193 : Nat.Prime 35672967106193 := by
  apply certify 46 35672967106193 3 [2, 2, 2, 2, 13, 17, 79, 127702643]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_17
    · exact prime_79
    · exact prime_127702643
  · decide

theorem prime_35838093777643 : Nat.Prime 35838093777643 := by
  apply certify 46 35838093777643 2 [2, 3, 3, 13, 389, 5791, 67987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_389
    · exact prime_5791
    · exact prime_67987
  · decide

theorem prime_35994589122799 : Nat.Prime 35994589122799 := by
  apply certify 46 35994589122799 6 [2, 3, 3, 3, 73, 9131047469]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_73
    · exact prime_9131047469
  · decide

theorem prime_36970709184197 : Nat.Prime 36970709184197 := by
  apply certify 46 36970709184197 2 [2, 2, 9242677296049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_9242677296049
  · decide

theorem prime_36983183168479 : Nat.Prime 36983183168479 := by
  apply certify 46 36983183168479 7 [2, 3, 23, 267994080931]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_267994080931
  · decide

theorem prime_39958923247223 : Nat.Prime 39958923247223 := by
  apply certify 46 39958923247223 10 [2, 7, 19, 10453, 14371139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_10453
    · exact prime_14371139
  · decide

theorem prime_40102210238593 : Nat.Prime 40102210238593 := by
  apply certify 46 40102210238593 5 [2, 2, 2, 2, 2, 2, 2, 3, 2957, 35317159]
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
    · exact prime_2957
    · exact prime_35317159
  · decide

theorem prime_40415962994801 : Nat.Prime 40415962994801 := by
  apply certify 46 40415962994801 3 [2, 2, 2, 2, 5, 5, 257, 79537, 4943]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_257
    · exact prime_79537
    · exact prime_4943
  · decide

theorem prime_40826184455659 : Nat.Prime 40826184455659 := by
  apply certify 46 40826184455659 10 [2, 3, 7, 31, 59, 531466381]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_31
    · exact prime_59
    · exact prime_531466381
  · decide

theorem prime_41299700661073 : Nat.Prime 41299700661073 := by
  apply certify 46 41299700661073 10 [2, 2, 2, 2, 3, 3, 7, 1117, 36680327]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_1117
    · exact prime_36680327
  · decide

theorem prime_42470440451729 : Nat.Prime 42470440451729 := by
  apply certify 46 42470440451729 3 [2, 2, 2, 2, 2654402528233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2654402528233
  · decide

theorem prime_43505753147273 : Nat.Prime 43505753147273 := by
  apply certify 46 43505753147273 3 [2, 2, 2, 13, 23, 89, 353, 578923]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_23
    · exact prime_89
    · exact prime_353
    · exact prime_578923
  · decide

theorem prime_43845888704603 : Nat.Prime 43845888704603 := by
  apply certify 46 43845888704603 2 [2, 22051, 994192751]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_22051
    · exact prime_994192751
  · decide

theorem prime_44085975650953 : Nat.Prime 44085975650953 := by
  apply certify 46 44085975650953 5 [2, 2, 2, 3, 83, 22131513881]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_83
    · exact prime_22131513881
  · decide

theorem prime_44663519615879 : Nat.Prime 44663519615879 := by
  apply certify 46 44663519615879 13 [2, 22331759807939]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_22331759807939
  · decide

theorem prime_46103250327259 : Nat.Prime 46103250327259 := by
  apply certify 46 46103250327259 10 [2, 3, 73, 1999, 2267, 23227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_73
    · exact prime_1999
    · exact prime_2267
    · exact prime_23227
  · decide

theorem prime_46275519606949 : Nat.Prime 46275519606949 := by
  apply certify 46 46275519606949 2 [2, 2, 3, 3, 17, 71, 151, 251, 28099]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_71
    · exact prime_151
    · exact prime_251
    · exact prime_28099
  · decide

theorem prime_47400062423891 : Nat.Prime 47400062423891 := by
  apply certify 46 47400062423891 2 [2, 5, 11, 11, 1460993, 26813]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_1460993
    · exact prime_26813
  · decide

theorem prime_47722597081307 : Nat.Prime 47722597081307 := by
  apply certify 46 47722597081307 2 [2, 7, 17, 31, 977, 6620501]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_31
    · exact prime_977
    · exact prime_6620501
  · decide

theorem prime_48590807101693 : Nat.Prime 48590807101693 := by
  apply certify 46 48590807101693 6 [2, 2, 3, 53, 1141279, 66943]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_53
    · exact prime_1141279
    · exact prime_66943
  · decide

theorem prime_48934132091381 : Nat.Prime 48934132091381 := by
  apply certify 46 48934132091381 3 [2, 2, 5, 29, 84369193261]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_84369193261
  · decide

theorem prime_48936153123371 : Nat.Prime 48936153123371 := by
  apply certify 46 48936153123371 2 [2, 5, 17047, 287066071]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17047
    · exact prime_287066071
  · decide

theorem prime_49045782229799 : Nat.Prime 49045782229799 := by
  apply certify 46 49045782229799 11 [2, 13753393, 1783043]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13753393
    · exact prime_1783043
  · decide

theorem prime_49551137039821 : Nat.Prime 49551137039821 := by
  apply certify 46 49551137039821 14 [2, 2, 3, 5, 13, 63527098769]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_63527098769
  · decide

theorem prime_49577891895029 : Nat.Prime 49577891895029 := by
  apply certify 46 49577891895029 2 [2, 2, 7, 47, 61, 617592953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_47
    · exact prime_61
    · exact prime_617592953
  · decide

theorem prime_50236333783513 : Nat.Prime 50236333783513 := by
  apply certify 46 50236333783513 7 [2, 2, 2, 3, 2093180574313]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_2093180574313
  · decide

theorem prime_50940581619077 : Nat.Prime 50940581619077 := by
  apply certify 46 50940581619077 2 [2, 2, 47, 173, 1566245899]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_47
    · exact prime_173
    · exact prime_1566245899
  · decide

theorem prime_50972654684911 : Nat.Prime 50972654684911 := by
  apply certify 46 50972654684911 3 [2, 3, 5, 7, 149, 6491, 250969]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_149
    · exact prime_6491
    · exact prime_250969
  · decide

theorem prime_51817253412773 : Nat.Prime 51817253412773 := by
  apply certify 46 51817253412773 2 [2, 2, 41, 149, 2089, 1015093]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_41
    · exact prime_149
    · exact prime_2089
    · exact prime_1015093
  · decide

theorem prime_51881809033807 : Nat.Prime 51881809033807 := by
  apply certify 46 51881809033807 3 [2, 3, 31, 912269, 305759]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_912269
    · exact prime_305759
  · decide

theorem prime_54092728292887 : Nat.Prime 54092728292887 := by
  apply certify 46 54092728292887 3 [2, 3, 3, 3, 3, 40939, 8156177]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_40939
    · exact prime_8156177
  · decide

theorem prime_54282221853319 : Nat.Prime 54282221853319 := by
  apply certify 46 54282221853319 3 [2, 3, 3, 3, 3, 3, 28181, 3963373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_28181
    · exact prime_3963373
  · decide

theorem prime_55985903251709 : Nat.Prime 55985903251709 := by
  apply certify 46 55985903251709 2 [2, 2, 19, 23, 2657, 12054403]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_23
    · exact prime_2657
    · exact prime_12054403
  · decide

theorem prime_56868161015399 : Nat.Prime 56868161015399 := by
  apply certify 46 56868161015399 13 [2, 120079, 236794781]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_120079
    · exact prime_236794781
  · decide

theorem prime_58312117917289 : Nat.Prime 58312117917289 := by
  apply certify 46 58312117917289 7 [2, 2, 2, 3, 3, 19, 31, 4889, 281249]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_19
    · exact prime_31
    · exact prime_4889
    · exact prime_281249
  · decide

theorem prime_58426578766921 : Nat.Prime 58426578766921 := by
  apply certify 46 58426578766921 11 [2, 2, 2, 3, 5, 7, 13, 31, 12577, 13723]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_31
    · exact prime_12577
    · exact prime_13723
  · decide

theorem prime_58739751295307 : Nat.Prime 58739751295307 := by
  apply certify 46 58739751295307 2 [2, 61, 481473371273]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_61
    · exact prime_481473371273
  · decide

theorem prime_59848071170429 : Nat.Prime 59848071170429 := by
  apply certify 46 59848071170429 2 [2, 2, 569, 311419, 84437]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_569
    · exact prime_311419
    · exact prime_84437
  · decide

theorem prime_60091962824893 : Nat.Prime 60091962824893 := by
  apply certify 46 60091962824893 6 [2, 2, 3, 863, 5802622907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_863
    · exact prime_5802622907
  · decide

theorem prime_60596987914387 : Nat.Prime 60596987914387 := by
  apply certify 46 60596987914387 2 [2, 3, 3, 3, 3, 7, 11, 4857863389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_4857863389
  · decide

theorem prime_61401324200759 : Nat.Prime 61401324200759 := by
  apply certify 46 61401324200759 7 [2, 30700662100379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_30700662100379
  · decide

theorem prime_62673147434461 : Nat.Prime 62673147434461 := by
  apply certify 46 62673147434461 10 [2, 2, 3, 5, 37, 41, 8933, 77081]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_37
    · exact prime_41
    · exact prime_8933
    · exact prime_77081
  · decide

theorem prime_63712123581961 : Nat.Prime 63712123581961 := by
  apply certify 46 63712123581961 11 [2, 2, 2, 3, 3, 5, 7, 7, 383, 9430283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_383
    · exact prime_9430283
  · decide

theorem prime_64085964147199 : Nat.Prime 64085964147199 := by
  apply certify 46 64085964147199 3 [2, 3, 3, 3, 3, 7, 17, 29, 29, 599, 6599]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_29
    · exact prime_29
    · exact prime_599
    · exact prime_6599
  · decide

theorem prime_65057379982981 : Nat.Prime 65057379982981 := by
  apply certify 46 65057379982981 6 [2, 2, 3, 5, 7, 11, 11, 181, 7072669]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_181
    · exact prime_7072669
  · decide

theorem prime_66537995558143 : Nat.Prime 66537995558143 := by
  apply certify 46 66537995558143 6 [2, 3, 19, 277, 1609, 1309571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_277
    · exact prime_1609
    · exact prime_1309571
  · decide

theorem prime_66804331603187 : Nat.Prime 66804331603187 := by
  apply certify 46 66804331603187 2 [2, 191, 1093, 4421, 36191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_191
    · exact prime_1093
    · exact prime_4421
    · exact prime_36191
  · decide

theorem prime_67388777035883 : Nat.Prime 67388777035883 := by
  apply certify 46 67388777035883 2 [2, 33694388517941]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_33694388517941
  · decide

theorem prime_67981151591053 : Nat.Prime 67981151591053 := by
  apply certify 46 67981151591053 2 [2, 2, 3, 7, 809299423703]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_809299423703
  · decide

theorem prime_70613067951329 : Nat.Prime 70613067951329 := by
  apply certify 47 70613067951329 6 [2, 2, 2, 2, 2, 7, 29, 59, 184241327]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_29
    · exact prime_59
    · exact prime_184241327
  · decide

theorem prime_73292121635017 : Nat.Prime 73292121635017 := by
  apply certify 47 73292121635017 7 [2, 2, 2, 3, 17, 229, 784443463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_229
    · exact prime_784443463
  · decide

theorem prime_74626098626173 : Nat.Prime 74626098626173 := by
  apply certify 47 74626098626173 11 [2, 2, 3, 113, 27541, 1998257]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_113
    · exact prime_27541
    · exact prime_1998257
  · decide

theorem prime_76832711829613 : Nat.Prime 76832711829613 := by
  apply certify 47 76832711829613 2 [2, 2, 3, 3, 23, 23, 4034483923]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_23
    · exact prime_23
    · exact prime_4034483923
  · decide

theorem prime_77783493607909 : Nat.Prime 77783493607909 := by
  apply certify 47 77783493607909 2 [2, 2, 3, 11, 11, 49081, 1091459]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_49081
    · exact prime_1091459
  · decide

theorem prime_78665312339069 : Nat.Prime 78665312339069 := by
  apply certify 47 78665312339069 2 [2, 2, 7, 7, 13, 1483, 2749, 7573]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_1483
    · exact prime_2749
    · exact prime_7573
  · decide

theorem prime_88189688356699 : Nat.Prime 88189688356699 := by
  apply certify 47 88189688356699 10 [2, 3, 59, 249123413437]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_59
    · exact prime_249123413437
  · decide

theorem prime_89861911581151 : Nat.Prime 89861911581151 := by
  apply certify 47 89861911581151 13 [2, 3, 3, 3, 5, 5, 163, 408370423]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_163
    · exact prime_408370423
  · decide

theorem prime_97700529118963 : Nat.Prime 97700529118963 := by
  apply certify 47 97700529118963 2 [2, 3, 7, 11, 16308553, 12967]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_16308553
    · exact prime_12967
  · decide

theorem prime_99832357747391 : Nat.Prime 99832357747391 := by
  apply certify 47 99832357747391 11 [2, 5, 911293, 10955023]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_911293
    · exact prime_10955023
  · decide

theorem prime_100974486086317 : Nat.Prime 100974486086317 := by
  apply certify 47 100974486086317 5 [2, 2, 3, 3, 103, 1423, 19136699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_103
    · exact prime_1423
    · exact prime_19136699
  · decide

theorem prime_101336440051493 : Nat.Prime 101336440051493 := by
  apply certify 47 101336440051493 2 [2, 2, 491, 105601, 488603]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_491
    · exact prime_105601
    · exact prime_488603
  · decide

theorem prime_103724226185663 : Nat.Prime 103724226185663 := by
  apply certify 47 103724226185663 5 [2, 23, 29, 2237, 2861, 12149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_29
    · exact prime_2237
    · exact prime_2861
    · exact prime_12149
  · decide

theorem prime_104019683164337 : Nat.Prime 104019683164337 := by
  apply certify 47 104019683164337 3 [2, 2, 2, 2, 19, 151, 6529, 347071]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_151
    · exact prime_6529
    · exact prime_347071
  · decide

theorem prime_104501465791001 : Nat.Prime 104501465791001 := by
  apply certify 47 104501465791001 3 [2, 2, 2, 5, 5, 5, 107, 6091, 160343]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_107
    · exact prime_6091
    · exact prime_160343
  · decide

theorem prime_107017469197799 : Nat.Prime 107017469197799 := by
  apply certify 47 107017469197799 17 [2, 2634427, 20311337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2634427
    · exact prime_20311337
  · decide

theorem prime_110430239359289 : Nat.Prime 110430239359289 := by
  apply certify 47 110430239359289 3 [2, 2, 2, 1643197, 8400563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1643197
    · exact prime_8400563
  · decide

theorem prime_113047092809461 : Nat.Prime 113047092809461 := by
  apply certify 47 113047092809461 6 [2, 2, 3, 3, 5, 359, 6067, 288349]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_359
    · exact prime_6067
    · exact prime_288349
  · decide

theorem prime_113629480464847 : Nat.Prime 113629480464847 := by
  apply certify 47 113629480464847 5 [2, 3, 19, 43, 4643, 4992511]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_43
    · exact prime_4643
    · exact prime_4992511
  · decide

theorem prime_114515442694493 : Nat.Prime 114515442694493 := by
  apply certify 47 114515442694493 2 [2, 2, 7, 7, 19, 31, 37, 26809639]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_31
    · exact prime_37
    · exact prime_26809639
  · decide

theorem prime_117248426226101 : Nat.Prime 117248426226101 := by
  apply certify 47 117248426226101 2 [2, 2, 5, 5, 13, 257, 2503, 140207]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_257
    · exact prime_2503
    · exact prime_140207
  · decide

theorem prime_123413981216167 : Nat.Prime 123413981216167 := by
  apply certify 47 123413981216167 3 [2, 3, 3, 47, 47, 523, 5934641]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_47
    · exact prime_47
    · exact prime_523
    · exact prime_5934641
  · decide

theorem prime_124021000781939 : Nat.Prime 124021000781939 := by
  apply certify 47 124021000781939 2 [2, 13, 907, 1621, 3244379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_907
    · exact prime_1621
    · exact prime_3244379
  · decide

theorem prime_127286277033161 : Nat.Prime 127286277033161 := by
  apply certify 47 127286277033161 12 [2, 2, 2, 5, 7, 47, 8329, 1161269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_47
    · exact prime_8329
    · exact prime_1161269
  · decide

theorem prime_128962666586557 : Nat.Prime 128962666586557 := by
  apply certify 47 128962666586557 2 [2, 2, 3, 3, 11, 325663299461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_325663299461
  · decide

theorem prime_132862916238583 : Nat.Prime 132862916238583 := by
  apply certify 47 132862916238583 3 [2, 3, 587, 691151, 54581]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_587
    · exact prime_691151
    · exact prime_54581
  · decide

theorem prime_134333305932149 : Nat.Prime 134333305932149 := by
  apply certify 47 134333305932149 2 [2, 2, 349, 46199, 2082887]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_349
    · exact prime_46199
    · exact prime_2082887
  · decide

theorem prime_137271716267519 : Nat.Prime 137271716267519 := by
  apply certify 47 137271716267519 7 [2, 7, 53, 3251, 56906279]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_53
    · exact prime_3251
    · exact prime_56906279
  · decide

theorem prime_137381958486013 : Nat.Prime 137381958486013 := by
  apply certify 47 137381958486013 2 [2, 2, 3, 113, 421, 2389, 100733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_113
    · exact prime_421
    · exact prime_2389
    · exact prime_100733
  · decide

theorem prime_141816327361903 : Nat.Prime 141816327361903 := by
  apply certify 48 141816327361903 3 [2, 3, 3, 131, 397, 151492777]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_131
    · exact prime_397
    · exact prime_151492777
  · decide

theorem prime_144273363195037 : Nat.Prime 144273363195037 := by
  apply certify 48 144273363195037 2 [2, 2, 3, 12022780266253]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_12022780266253
  · decide

theorem prime_146344100383249 : Nat.Prime 146344100383249 := by
  apply certify 48 146344100383249 7 [2, 2, 2, 2, 3, 37, 59, 691, 2021167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_59
    · exact prime_691
    · exact prime_2021167
  · decide

theorem prime_149509523604317 : Nat.Prime 149509523604317 := by
  apply certify 48 149509523604317 2 [2, 2, 19, 1949, 1009353809]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_1949
    · exact prime_1009353809
  · decide

theorem prime_152642192100929 : Nat.Prime 152642192100929 := by
  apply certify 48 152642192100929 3 [2, 2, 2, 2, 2, 2, 61, 61, 269, 379, 6287]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_61
    · exact prime_61
    · exact prime_269
    · exact prime_379
    · exact prime_6287
  · decide

theorem prime_154661599044287 : Nat.Prime 154661599044287 := by
  apply certify 48 154661599044287 5 [2, 29, 2666579293867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_2666579293867
  · decide

theorem prime_154961631854273 : Nat.Prime 154961631854273 := by
  apply certify 48 154961631854273 3 [2, 2, 2, 2, 2, 2, 137, 17673543779]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_137
    · exact prime_17673543779
  · decide

theorem prime_155077542601063 : Nat.Prime 155077542601063 := by
  apply certify 48 155077542601063 5 [2, 3, 1709, 15123614453]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1709
    · exact prime_15123614453
  · decide

theorem prime_155295006334529 : Nat.Prime 155295006334529 := by
  apply certify 48 155295006334529 3 [2, 2, 2, 2, 2, 2, 29, 113, 740459101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_29
    · exact prime_113
    · exact prime_740459101
  · decide

theorem prime_159377947511971 : Nat.Prime 159377947511971 := by
  apply certify 48 159377947511971 2 [2, 3, 5, 11, 293, 26177, 62969]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_293
    · exact prime_26177
    · exact prime_62969
  · decide

theorem prime_161823366505247 : Nat.Prime 161823366505247 := by
  apply certify 48 161823366505247 5 [2, 103, 1753, 448117697]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_1753
    · exact prime_448117697
  · decide

theorem prime_165063347281927 : Nat.Prime 165063347281927 := by
  apply certify 48 165063347281927 3 [2, 3, 3, 3, 3, 3, 3, 109, 1038643783]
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
    · exact prime_109
    · exact prime_1038643783
  · decide

theorem prime_170700079500679 : Nat.Prime 170700079500679 := by
  apply certify 48 170700079500679 3 [2, 3, 7, 13, 19, 23, 4261, 167899]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_23
    · exact prime_4261
    · exact prime_167899
  · decide

theorem prime_174897999166831 : Nat.Prime 174897999166831 := by
  apply certify 48 174897999166831 12 [2, 3, 5, 829, 13309, 528401]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_829
    · exact prime_13309
    · exact prime_528401
  · decide

theorem prime_177021971980979 : Nat.Prime 177021971980979 := by
  apply certify 48 177021971980979 2 [2, 1579, 12119, 4625389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_1579
    · exact prime_12119
    · exact prime_4625389
  · decide

theorem prime_184413001309037 : Nat.Prime 184413001309037 := by
  apply certify 48 184413001309037 2 [2, 2, 46103250327259]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_46103250327259
  · decide

theorem prime_185697939454219 : Nat.Prime 185697939454219 := by
  apply certify 48 185697939454219 2 [2, 3, 3, 353, 353, 82791389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_353
    · exact prime_353
    · exact prime_82791389
  · decide

theorem prime_187745297228903 : Nat.Prime 187745297228903 := by
  apply certify 48 187745297228903 7 [2, 7, 5867, 2285730079]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_5867
    · exact prime_2285730079
  · decide

theorem prime_198364928589833 : Nat.Prime 198364928589833 := by
  apply certify 48 198364928589833 3 [2, 2, 2, 24795616073729]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_24795616073729
  · decide

theorem prime_198730717927439 : Nat.Prime 198730717927439 := by
  apply certify 48 198730717927439 11 [2, 41023, 2422186553]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41023
    · exact prime_2422186553
  · decide

theorem prime_204742904656727 : Nat.Prime 204742904656727 := by
  apply certify 48 204742904656727 5 [2, 19, 103, 52310399759]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_103
    · exact prime_52310399759
  · decide

theorem prime_214090159700969 : Nat.Prime 214090159700969 := by
  apply certify 48 214090159700969 3 [2, 2, 2, 127, 115879, 1818437]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_127
    · exact prime_115879
    · exact prime_1818437
  · decide

theorem prime_214152422853953 : Nat.Prime 214152422853953 := by
  apply certify 48 214152422853953 3 [2, 2, 2, 2, 2, 2, 11, 19, 73291, 218447]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_19
    · exact prime_73291
    · exact prime_218447
  · decide

theorem prime_217610722448261 : Nat.Prime 217610722448261 := by
  apply certify 48 217610722448261 2 [2, 2, 5, 23, 37, 79, 161842897]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_23
    · exact prime_37
    · exact prime_79
    · exact prime_161842897
  · decide

theorem prime_217826994386263 : Nat.Prime 217826994386263 := by
  apply certify 48 217826994386263 5 [2, 3, 1373, 1889, 13997741]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1373
    · exact prime_1889
    · exact prime_13997741
  · decide

theorem prime_223078216461701 : Nat.Prime 223078216461701 := by
  apply certify 48 223078216461701 3 [2, 2, 5, 5, 47, 47463450311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_47
    · exact prime_47463450311
  · decide

theorem prime_223798507678573 : Nat.Prime 223798507678573 := by
  apply certify 48 223798507678573 2 [2, 2, 3, 19, 148961, 6589459]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_148961
    · exact prime_6589459
  · decide

theorem prime_224475471369001 : Nat.Prime 224475471369001 := by
  apply certify 48 224475471369001 7 [2, 2, 2, 3, 3, 3, 5, 5, 5, 23, 1831, 197419]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_23
    · exact prime_1831
    · exact prime_197419
  · decide

theorem prime_225527837841373 : Nat.Prime 225527837841373 := by
  apply certify 48 225527837841373 2 [2, 2, 3, 11, 1708544226071]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_1708544226071
  · decide

theorem prime_237750667312777 : Nat.Prime 237750667312777 := by
  apply certify 48 237750667312777 5 [2, 2, 2, 3, 14177, 698756987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_14177
    · exact prime_698756987
  · decide

theorem prime_245965803876613 : Nat.Prime 245965803876613 := by
  apply certify 48 245965803876613 2 [2, 2, 3, 3, 69997, 97609661]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_69997
    · exact prime_97609661
  · decide

theorem prime_246939589368617 : Nat.Prime 246939589368617 := by
  apply certify 48 246939589368617 3 [2, 2, 2, 23, 69109, 19419511]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_69109
    · exact prime_19419511
  · decide

theorem prime_249500941644869 : Nat.Prime 249500941644869 := by
  apply certify 48 249500941644869 2 [2, 2, 823, 240953, 314543]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_823
    · exact prime_240953
    · exact prime_314543
  · decide

theorem prime_256752822493163 : Nat.Prime 256752822493163 := by
  apply certify 48 256752822493163 2 [2, 43, 863, 3459441409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_863
    · exact prime_3459441409
  · decide

theorem prime_272479487802373 : Nat.Prime 272479487802373 := by
  apply certify 48 272479487802373 2 [2, 2, 3, 3, 7568874661177]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7568874661177
  · decide

theorem prime_274552426739531 : Nat.Prime 274552426739531 := by
  apply certify 48 274552426739531 2 [2, 5, 181, 151686423613]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_181
    · exact prime_151686423613
  · decide

theorem prime_276862537817513 : Nat.Prime 276862537817513 := by
  apply certify 48 276862537817513 3 [2, 2, 2, 19037, 1817923897]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19037
    · exact prime_1817923897
  · decide

theorem prime_278215921649339 : Nat.Prime 278215921649339 := by
  apply certify 48 278215921649339 2 [2, 19, 631, 11602966121]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_631
    · exact prime_11602966121
  · decide

theorem prime_281011211081357 : Nat.Prime 281011211081357 := by
  apply certify 48 281011211081357 2 [2, 2, 7, 19, 127, 39301, 105829]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_127
    · exact prime_39301
    · exact prime_105829
  · decide

theorem prime_283533296526407 : Nat.Prime 283533296526407 := by
  apply certify 49 283533296526407 5 [2, 151, 12569, 74695837]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_151
    · exact prime_12569
    · exact prime_74695837
  · decide

theorem prime_295763695035239 : Nat.Prime 295763695035239 := by
  apply certify 49 295763695035239 7 [2, 28687, 5155012637]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_28687
    · exact prime_5155012637
  · decide

theorem prime_306814259193227 : Nat.Prime 306814259193227 := by
  apply certify 49 306814259193227 2 [2, 47, 2011, 1623063889]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_47
    · exact prime_2011
    · exact prime_1623063889
  · decide

theorem prime_317510167431473 : Nat.Prime 317510167431473 := by
  apply certify 49 317510167431473 3 [2, 2, 2, 2, 113, 2389, 73509431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_113
    · exact prime_2389
    · exact prime_73509431
  · decide

theorem prime_321105628622203 : Nat.Prime 321105628622203 := by
  apply certify 49 321105628622203 2 [2, 3, 331, 3251, 3631, 13697]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_331
    · exact prime_3251
    · exact prime_3631
    · exact prime_13697
  · decide

end OrdowskiPrimes.Supplement
