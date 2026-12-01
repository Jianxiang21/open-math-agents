import PrimeBlock11

namespace OrdowskiPrimes.Supplement
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_6611230399 : Nat.Prime 6611230399 := by
  apply certify 33 6611230399 7 [2, 3, 29, 37995577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_37995577
  · decide

theorem prime_6661222067 : Nat.Prime 6661222067 := by
  apply certify 33 6661222067 2 [2, 3330611033]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_3330611033
  · decide

theorem prime_6672443489 : Nat.Prime 6672443489 := by
  apply certify 33 6672443489 3 [2, 2, 2, 2, 2, 208513859]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_208513859
  · decide

theorem prime_6792234497 : Nat.Prime 6792234497 := by
  apply certify 33 6792234497 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 41, 257, 1259]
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
    · exact prime_41
    · exact prime_257
    · exact prime_1259
  · decide

theorem prime_6827604323 : Nat.Prime 6827604323 := by
  apply certify 33 6827604323 2 [2, 7, 11, 11, 4030463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_4030463
  · decide

theorem prime_6863838841 : Nat.Prime 6863838841 := by
  apply certify 33 6863838841 14 [2, 2, 2, 3, 3, 5, 349, 54631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_349
    · exact prime_54631
  · decide

theorem prime_6958145813 : Nat.Prime 6958145813 := by
  apply certify 33 6958145813 2 [2, 2, 12893, 134921]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_12893
    · exact prime_134921
  · decide

theorem prime_7070665883 : Nat.Prime 7070665883 := by
  apply certify 33 7070665883 2 [2, 7, 743, 679741]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_743
    · exact prime_679741
  · decide

theorem prime_7087491781 : Nat.Prime 7087491781 := by
  apply certify 33 7087491781 2 [2, 2, 3, 5, 53, 2228771]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_53
    · exact prime_2228771
  · decide

theorem prime_7283207219 : Nat.Prime 7283207219 := by
  apply certify 33 7283207219 6 [2, 7, 7, 17, 4371673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_4371673
  · decide

theorem prime_7307712107 : Nat.Prime 7307712107 := by
  apply certify 33 7307712107 2 [2, 17, 421, 510529]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_421
    · exact prime_510529
  · decide

theorem prime_7427409203 : Nat.Prime 7427409203 := by
  apply certify 33 7427409203 2 [2, 41, 79, 1146559]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_79
    · exact prime_1146559
  · decide

theorem prime_7431637613 : Nat.Prime 7431637613 := by
  apply certify 33 7431637613 2 [2, 2, 7, 5413, 49033]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_5413
    · exact prime_49033
  · decide

theorem prime_7518482561 : Nat.Prime 7518482561 := by
  apply certify 33 7518482561 3 [2, 2, 2, 2, 2, 2, 2, 5, 17, 691037]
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
    · exact prime_5
    · exact prime_17
    · exact prime_691037
  · decide

theorem prime_7531576777 : Nat.Prime 7531576777 := by
  apply certify 33 7531576777 10 [2, 2, 2, 3, 3, 3, 17, 29, 107, 661]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_29
    · exact prime_107
    · exact prime_661
  · decide

theorem prime_7564133513 : Nat.Prime 7564133513 := by
  apply certify 33 7564133513 3 [2, 2, 2, 13, 11863, 6131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_11863
    · exact prime_6131
  · decide

theorem prime_7588137199 : Nat.Prime 7588137199 := by
  apply certify 33 7588137199 6 [2, 3, 19, 1093, 60899]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_1093
    · exact prime_60899
  · decide

theorem prime_7762873927 : Nat.Prime 7762873927 := by
  apply certify 33 7762873927 5 [2, 3, 12119, 106759]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_12119
    · exact prime_106759
  · decide

theorem prime_7798214629 : Nat.Prime 7798214629 := by
  apply certify 33 7798214629 6 [2, 2, 3, 3, 3, 9497, 7603]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_9497
    · exact prime_7603
  · decide

theorem prime_7809165059 : Nat.Prime 7809165059 := by
  apply certify 33 7809165059 2 [2, 83, 6131, 7673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_83
    · exact prime_6131
    · exact prime_7673
  · decide

theorem prime_8000717981 : Nat.Prime 8000717981 := by
  apply certify 33 8000717981 2 [2, 2, 5, 19, 21054521]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_21054521
  · decide

theorem prime_8077939577 : Nat.Prime 8077939577 := by
  apply certify 33 8077939577 3 [2, 2, 2, 7, 31, 4653191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_31
    · exact prime_4653191
  · decide

theorem prime_8121401741 : Nat.Prime 8121401741 := by
  apply certify 33 8121401741 3 [2, 2, 5, 71, 5719297]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_71
    · exact prime_5719297
  · decide

theorem prime_8291246207 : Nat.Prime 8291246207 := by
  apply certify 33 8291246207 5 [2, 191, 21704833]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_191
    · exact prime_21704833
  · decide

theorem prime_8377202947 : Nat.Prime 8377202947 := by
  apply certify 33 8377202947 2 [2, 3, 7, 7109, 28057]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7109
    · exact prime_28057
  · decide

theorem prime_8404403801 : Nat.Prime 8404403801 := by
  apply certify 33 8404403801 7 [2, 2, 2, 5, 5, 13, 13, 13, 31, 617]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_13
    · exact prime_31
    · exact prime_617
  · decide

theorem prime_8498412581 : Nat.Prime 8498412581 := by
  apply certify 33 8498412581 2 [2, 2, 5, 7, 103, 589349]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_103
    · exact prime_589349
  · decide

theorem prime_8734106971 : Nat.Prime 8734106971 := by
  apply certify 34 8734106971 2 [2, 3, 3, 5, 97045633]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_97045633
  · decide

theorem prime_8770381657 : Nat.Prime 8770381657 := by
  apply certify 34 8770381657 5 [2, 2, 2, 3, 193, 449, 4217]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_193
    · exact prime_449
    · exact prime_4217
  · decide

theorem prime_8881331713 : Nat.Prime 8881331713 := by
  apply certify 34 8881331713 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 577, 911]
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
    · exact prime_3
    · exact prime_11
    · exact prime_577
    · exact prime_911
  · decide

theorem prime_8933136031 : Nat.Prime 8933136031 := by
  apply certify 34 8933136031 6 [2, 3, 3, 3, 3, 5, 7, 13, 17, 7129]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_7129
  · decide

theorem prime_9131047469 : Nat.Prime 9131047469 := by
  apply certify 34 9131047469 2 [2, 2, 2282761867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2282761867
  · decide

theorem prime_9216091331 : Nat.Prime 9216091331 := by
  apply certify 34 9216091331 2 [2, 5, 953, 967061]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_953
    · exact prime_967061
  · decide

theorem prime_9309199987 : Nat.Prime 9309199987 := by
  apply certify 34 9309199987 2 [2, 3, 3, 19, 863, 31541]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_19
    · exact prime_863
    · exact prime_31541
  · decide

theorem prime_9335609027 : Nat.Prime 9335609027 := by
  apply certify 34 9335609027 2 [2, 853, 5472221]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_853
    · exact prime_5472221
  · decide

theorem prime_9534029677 : Nat.Prime 9534029677 := by
  apply certify 34 9534029677 2 [2, 2, 3, 29, 27396637]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_27396637
  · decide

theorem prime_9611374901 : Nat.Prime 9611374901 := by
  apply certify 34 9611374901 10 [2, 2, 5, 5, 96113749]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_96113749
  · decide

theorem prime_9680445139 : Nat.Prime 9680445139 := by
  apply certify 34 9680445139 2 [2, 3, 7, 13, 41, 432433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_41
    · exact prime_432433
  · decide

theorem prime_9736107649 : Nat.Prime 9736107649 := by
  apply certify 34 9736107649 17 [2, 2, 2, 2, 2, 2, 2, 3, 25354447]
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
    · exact prime_25354447
  · decide

theorem prime_9797278837 : Nat.Prime 9797278837 := by
  apply certify 34 9797278837 2 [2, 2, 3, 103, 7926601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_103
    · exact prime_7926601
  · decide

theorem prime_9874771559 : Nat.Prime 9874771559 := by
  apply certify 34 9874771559 7 [2, 31, 139, 1145831]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_139
    · exact prime_1145831
  · decide

theorem prime_10023481183 : Nat.Prime 10023481183 := by
  apply certify 34 10023481183 5 [2, 3, 11, 13, 11682379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_11682379
  · decide

theorem prime_10248972947 : Nat.Prime 10248972947 := by
  apply certify 34 10248972947 2 [2, 12601, 406673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_12601
    · exact prime_406673
  · decide

theorem prime_10282648087 : Nat.Prime 10282648087 := by
  apply certify 34 10282648087 3 [2, 3, 3, 3, 38711, 4919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_38711
    · exact prime_4919
  · decide

theorem prime_10511470733 : Nat.Prime 10511470733 := by
  apply certify 34 10511470733 3 [2, 2, 7, 29, 12945161]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_29
    · exact prime_12945161
  · decide

theorem prime_10647000787 : Nat.Prime 10647000787 := by
  apply certify 34 10647000787 2 [2, 3, 37, 41, 727, 1609]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_41
    · exact prime_727
    · exact prime_1609
  · decide

theorem prime_10670098559 : Nat.Prime 10670098559 := by
  apply certify 34 10670098559 7 [2, 7, 762149897]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_762149897
  · decide

theorem prime_10707151691 : Nat.Prime 10707151691 := by
  apply certify 34 10707151691 2 [2, 5, 31, 53, 651683]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_53
    · exact prime_651683
  · decide

theorem prime_10724179267 : Nat.Prime 10724179267 := by
  apply certify 34 10724179267 2 [2, 3, 3, 595787737]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_595787737
  · decide

theorem prime_10747281301 : Nat.Prime 10747281301 := by
  apply certify 34 10747281301 2 [2, 2, 3, 5, 5, 7, 23, 222511]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_222511
  · decide

theorem prime_10784438491 : Nat.Prime 10784438491 := by
  apply certify 34 10784438491 3 [2, 3, 5, 7, 23, 967, 2309]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_967
    · exact prime_2309
  · decide

theorem prime_10816656703 : Nat.Prime 10816656703 := by
  apply certify 34 10816656703 5 [2, 3, 733, 2459449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_733
    · exact prime_2459449
  · decide

theorem prime_10832466247 : Nat.Prime 10832466247 := by
  apply certify 34 10832466247 5 [2, 3, 7, 37, 1193, 5843]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_37
    · exact prime_1193
    · exact prime_5843
  · decide

theorem prime_11276922277 : Nat.Prime 11276922277 := by
  apply certify 34 11276922277 2 [2, 2, 3, 3, 3, 281, 371587]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_281
    · exact prime_371587
  · decide

theorem prime_11602966121 : Nat.Prime 11602966121 := by
  apply certify 34 11602966121 3 [2, 2, 2, 5, 29, 1571, 6367]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_1571
    · exact prime_6367
  · decide

theorem prime_11642156879 : Nat.Prime 11642156879 := by
  apply certify 34 11642156879 11 [2, 11, 17977, 29437]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_17977
    · exact prime_29437
  · decide

theorem prime_11771278787 : Nat.Prime 11771278787 := by
  apply certify 34 11771278787 2 [2, 157, 179, 209431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_157
    · exact prime_179
    · exact prime_209431
  · decide

theorem prime_11866120663 : Nat.Prime 11866120663 := by
  apply certify 34 11866120663 5 [2, 3, 11, 179789707]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_179789707
  · decide

theorem prime_12112329017 : Nat.Prime 12112329017 := by
  apply certify 34 12112329017 5 [2, 2, 2, 47, 1213, 26557]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_47
    · exact prime_1213
    · exact prime_26557
  · decide

theorem prime_12121766551 : Nat.Prime 12121766551 := by
  apply certify 34 12121766551 3 [2, 3, 3, 5, 5, 29, 928871]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_29
    · exact prime_928871
  · decide

theorem prime_12294706273 : Nat.Prime 12294706273 := by
  apply certify 34 12294706273 13 [2, 2, 2, 2, 2, 3, 17, 7533521]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_7533521
  · decide

theorem prime_12478276367 : Nat.Prime 12478276367 := by
  apply certify 34 12478276367 5 [2, 131797, 47339]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_131797
    · exact prime_47339
  · decide

theorem prime_12767561929 : Nat.Prime 12767561929 := by
  apply certify 34 12767561929 13 [2, 2, 2, 3, 3, 3, 11, 89, 173, 349]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_89
    · exact prime_173
    · exact prime_349
  · decide

theorem prime_12962359051 : Nat.Prime 12962359051 := by
  apply certify 34 12962359051 2 [2, 3, 5, 5, 86415727]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_86415727
  · decide

theorem prime_13071577751 : Nat.Prime 13071577751 := by
  apply certify 34 13071577751 13 [2, 5, 5, 5, 7, 11, 619, 1097]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_619
    · exact prime_1097
  · decide

theorem prime_13283394203 : Nat.Prime 13283394203 := by
  apply certify 34 13283394203 2 [2, 13, 83, 6155419]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_83
    · exact prime_6155419
  · decide

theorem prime_13511721463 : Nat.Prime 13511721463 := by
  apply certify 34 13511721463 5 [2, 3, 41, 54925697]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_54925697
  · decide

theorem prime_13513356679 : Nat.Prime 13513356679 := by
  apply certify 34 13513356679 3 [2, 3, 17, 8779, 15091]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_8779
    · exact prime_15091
  · decide

theorem prime_13655208647 : Nat.Prime 13655208647 := by
  apply certify 34 13655208647 5 [2, 6827604323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_6827604323
  · decide

theorem prime_13883351789 : Nat.Prime 13883351789 := by
  apply certify 34 13883351789 2 [2, 2, 37, 93806431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_37
    · exact prime_93806431
  · decide

theorem prime_14151249059 : Nat.Prime 14151249059 := by
  apply certify 34 14151249059 2 [2, 19, 372401291]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_372401291
  · decide

theorem prime_14229125221 : Nat.Prime 14229125221 := by
  apply certify 34 14229125221 2 [2, 2, 3, 5, 237152087]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_237152087
  · decide

theorem prime_14425296289 : Nat.Prime 14425296289 := by
  apply certify 34 14425296289 7 [2, 2, 2, 2, 2, 3, 13, 11558731]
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
    · exact prime_11558731
  · decide

theorem prime_14626693661 : Nat.Prime 14626693661 := by
  apply certify 34 14626693661 2 [2, 2, 5, 20101, 36383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_20101
    · exact prime_36383
  · decide

theorem prime_14863275227 : Nat.Prime 14863275227 := by
  apply certify 34 14863275227 2 [2, 7431637613]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_7431637613
  · decide

theorem prime_14867157469 : Nat.Prime 14867157469 := by
  apply certify 34 14867157469 2 [2, 2, 3, 19, 569, 114599]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_569
    · exact prime_114599
  · decide

theorem prime_15063197137 : Nat.Prime 15063197137 := by
  apply certify 34 15063197137 10 [2, 2, 2, 2, 3, 13, 13, 1856903]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_13
    · exact prime_1856903
  · decide

theorem prime_15123614453 : Nat.Prime 15123614453 := by
  apply certify 34 15123614453 2 [2, 2, 19, 43, 43, 281, 383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_43
    · exact prime_43
    · exact prime_281
    · exact prime_383
  · decide

theorem prime_15128267027 : Nat.Prime 15128267027 := by
  apply certify 34 15128267027 2 [2, 7564133513]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_7564133513
  · decide

theorem prime_15476618309 : Nat.Prime 15476618309 := by
  apply certify 34 15476618309 2 [2, 2, 43, 89980339]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_43
    · exact prime_89980339
  · decide

theorem prime_15539255899 : Nat.Prime 15539255899 := by
  apply certify 34 15539255899 3 [2, 3, 431, 6008993]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_431
    · exact prime_6008993
  · decide

theorem prime_15959800777 : Nat.Prime 15959800777 := by
  apply certify 34 15959800777 5 [2, 2, 2, 3, 664991699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_664991699
  · decide

theorem prime_16095412759 : Nat.Prime 16095412759 := by
  apply certify 34 16095412759 6 [2, 3, 79, 33956567]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_33956567
  · decide

theorem prime_16109029759 : Nat.Prime 16109029759 := by
  apply certify 34 16109029759 6 [2, 3, 47, 127, 449797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_127
    · exact prime_449797
  · decide

theorem prime_16150698169 : Nat.Prime 16150698169 := by
  apply certify 34 16150698169 13 [2, 2, 2, 3, 11, 2027, 30181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_2027
    · exact prime_30181
  · decide

theorem prime_16324703761 : Nat.Prime 16324703761 := by
  apply certify 34 16324703761 13 [2, 2, 2, 2, 3, 5, 241, 282239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_241
    · exact prime_282239
  · decide

theorem prime_16526811473 : Nat.Prime 16526811473 := by
  apply certify 34 16526811473 3 [2, 2, 2, 2, 1032925717]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1032925717
  · decide

theorem prime_16660178863 : Nat.Prime 16660178863 := by
  apply certify 34 16660178863 3 [2, 3, 67, 6997, 5923]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_6997
    · exact prime_5923
  · decide

theorem prime_16703132653 : Nat.Prime 16703132653 := by
  apply certify 34 16703132653 5 [2, 2, 3, 3, 463975907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_463975907
  · decide

theorem prime_17066157877 : Nat.Prime 17066157877 := by
  apply certify 34 17066157877 5 [2, 2, 3, 3, 474059941]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_474059941
  · decide

theorem prime_17388763681 : Nat.Prime 17388763681 := by
  apply certify 35 17388763681 17 [2, 2, 2, 2, 2, 3, 5, 467, 77573]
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
    · exact prime_467
    · exact prime_77573
  · decide

theorem prime_17673543779 : Nat.Prime 17673543779 := by
  apply certify 35 17673543779 6 [2, 11, 43, 18682393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_43
    · exact prime_18682393
  · decide

theorem prime_17759058547 : Nat.Prime 17759058547 := by
  apply certify 35 17759058547 2 [2, 3, 229, 12925079]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_229
    · exact prime_12925079
  · decide

theorem prime_18063481103 : Nat.Prime 18063481103 := by
  apply certify 35 18063481103 5 [2, 2687, 3361273]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2687
    · exact prime_3361273
  · decide

theorem prime_18208290733 : Nat.Prime 18208290733 := by
  apply certify 35 18208290733 2 [2, 2, 3, 41, 1619, 22859]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_1619
    · exact prime_22859
  · decide

theorem prime_18592889599 : Nat.Prime 18592889599 := by
  apply certify 35 18592889599 3 [2, 3, 3, 59, 113, 154933]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_59
    · exact prime_113
    · exact prime_154933
  · decide

theorem prime_19458050693 : Nat.Prime 19458050693 := by
  apply certify 35 19458050693 2 [2, 2, 23, 71, 281, 10601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_71
    · exact prime_281
    · exact prime_10601
  · decide

theorem prime_19603103651 : Nat.Prime 19603103651 := by
  apply certify 35 19603103651 2 [2, 5, 5, 13, 2971, 10151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_2971
    · exact prime_10151
  · decide

theorem prime_19786848047 : Nat.Prime 19786848047 := by
  apply certify 35 19786848047 7 [2, 7, 17, 83138017]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_83138017
  · decide

theorem prime_19801496159 : Nat.Prime 19801496159 := by
  apply certify 35 19801496159 7 [2, 313, 31631783]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_313
    · exact prime_31631783
  · decide

theorem prime_19911960967 : Nat.Prime 19911960967 := by
  apply certify 35 19911960967 3 [2, 3, 3318660161]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3318660161
  · decide

theorem prime_19947638521 : Nat.Prime 19947638521 := by
  apply certify 35 19947638521 7 [2, 2, 2, 3, 3, 5, 193, 287099]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_193
    · exact prime_287099
  · decide

theorem prime_20250878213 : Nat.Prime 20250878213 := by
  apply certify 35 20250878213 2 [2, 2, 239, 21182927]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_239
    · exact prime_21182927
  · decide

theorem prime_20574824573 : Nat.Prime 20574824573 := by
  apply certify 35 20574824573 2 [2, 2, 431, 11934353]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_431
    · exact prime_11934353
  · decide

theorem prime_20941294727 : Nat.Prime 20941294727 := by
  apply certify 35 20941294727 5 [2, 11, 41, 4457, 5209]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_41
    · exact prime_4457
    · exact prime_5209
  · decide

theorem prime_21372668389 : Nat.Prime 21372668389 := by
  apply certify 35 21372668389 2 [2, 2, 3, 3, 593685233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_593685233
  · decide

theorem prime_21376752379 : Nat.Prime 21376752379 := by
  apply certify 35 21376752379 2 [2, 3, 1069, 3332827]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1069
    · exact prime_3332827
  · decide

theorem prime_21808808603 : Nat.Prime 21808808603 := by
  apply certify 35 21808808603 2 [2, 7, 67, 23250329]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_67
    · exact prime_23250329
  · decide

theorem prime_21989436311 : Nat.Prime 21989436311 := by
  apply certify 35 21989436311 13 [2, 5, 2198943631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_2198943631
  · decide

theorem prime_22131513881 : Nat.Prime 22131513881 := by
  apply certify 35 22131513881 3 [2, 2, 2, 5, 7, 19, 257, 16187]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_257
    · exact prime_16187
  · decide

theorem prime_22576420429 : Nat.Prime 22576420429 := by
  apply certify 35 22576420429 2 [2, 2, 3, 773, 2433853]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_773
    · exact prime_2433853
  · decide

theorem prime_23131213069 : Nat.Prime 23131213069 := by
  apply certify 35 23131213069 6 [2, 2, 3, 23, 563, 148861]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_563
    · exact prime_148861
  · decide

theorem prime_23154933019 : Nat.Prime 23154933019 := by
  apply certify 35 23154933019 2 [2, 3, 7, 551307929]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_551307929
  · decide

theorem prime_23673543281 : Nat.Prime 23673543281 := by
  apply certify 35 23673543281 3 [2, 2, 2, 2, 5, 295919291]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_295919291
  · decide

theorem prime_23716392967 : Nat.Prime 23716392967 := by
  apply certify 35 23716392967 3 [2, 3, 3, 7, 29, 491, 13219]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_29
    · exact prime_491
    · exact prime_13219
  · decide

theorem prime_23755215361 : Nat.Prime 23755215361 := by
  apply certify 35 23755215361 21 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 61, 50707]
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
    · exact prime_3
    · exact prime_5
    · exact prime_61
    · exact prime_50707
  · decide

theorem prime_23862211057 : Nat.Prime 23862211057 := by
  apply certify 35 23862211057 5 [2, 2, 2, 2, 3, 3, 29, 29, 103, 1913]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_29
    · exact prime_29
    · exact prime_103
    · exact prime_1913
  · decide

theorem prime_24542982551 : Nat.Prime 24542982551 := by
  apply certify 35 24542982551 73 [2, 5, 5, 490859651]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_490859651
  · decide

theorem prime_24623039261 : Nat.Prime 24623039261 := by
  apply certify 35 24623039261 2 [2, 2, 5, 43, 727, 39383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_43
    · exact prime_727
    · exact prime_39383
  · decide

theorem prime_24727911781 : Nat.Prime 24727911781 := by
  apply certify 35 24727911781 2 [2, 2, 3, 5, 11, 13, 37, 77893]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_37
    · exact prime_77893
  · decide

theorem prime_25035042281 : Nat.Prime 25035042281 := by
  apply certify 35 25035042281 12 [2, 2, 2, 5, 29, 3919, 5507]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_3919
    · exact prime_5507
  · decide

theorem prime_26155199879 : Nat.Prime 26155199879 := by
  apply certify 35 26155199879 7 [2, 37, 353448647]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_353448647
  · decide

theorem prime_27013586683 : Nat.Prime 27013586683 := by
  apply certify 35 27013586683 13 [2, 3, 31, 145234337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_145234337
  · decide

theorem prime_27563445289 : Nat.Prime 27563445289 := by
  apply certify 35 27563445289 17 [2, 2, 2, 3, 3, 3, 3, 3, 1381, 10267]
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
    · exact prime_3
    · exact prime_1381
    · exact prime_10267
  · decide

theorem prime_27707512331 : Nat.Prime 27707512331 := by
  apply certify 35 27707512331 6 [2, 5, 2770751233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_2770751233
  · decide

theorem prime_27774969017 : Nat.Prime 27774969017 := by
  apply certify 35 27774969017 3 [2, 2, 2, 43, 1009, 80021]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_43
    · exact prime_1009
    · exact prime_80021
  · decide

theorem prime_27856399201 : Nat.Prime 27856399201 := by
  apply certify 35 27856399201 19 [2, 2, 2, 2, 2, 3, 5, 5, 7, 1658119]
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
    · exact prime_5
    · exact prime_7
    · exact prime_1658119
  · decide

theorem prime_28688901491 : Nat.Prime 28688901491 := by
  apply certify 35 28688901491 2 [2, 5, 379, 7569631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_379
    · exact prime_7569631
  · decide

theorem prime_29036754349 : Nat.Prime 29036754349 := by
  apply certify 35 29036754349 2 [2, 2, 3, 7, 47, 7354801]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_47
    · exact prime_7354801
  · decide

theorem prime_29103871411 : Nat.Prime 29103871411 := by
  apply certify 35 29103871411 2 [2, 3, 3, 5, 73, 4429813]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_73
    · exact prime_4429813
  · decide

theorem prime_29166955591 : Nat.Prime 29166955591 := by
  apply certify 35 29166955591 6 [2, 3, 5, 17, 107, 307, 1741]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_107
    · exact prime_307
    · exact prime_1741
  · decide

theorem prime_31568663461 : Nat.Prime 31568663461 := by
  apply certify 35 31568663461 2 [2, 2, 3, 5, 526144391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_526144391
  · decide

theorem prime_31801820441 : Nat.Prime 31801820441 := by
  apply certify 35 31801820441 3 [2, 2, 2, 5, 13, 17, 3597491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_17
    · exact prime_3597491
  · decide

theorem prime_32061584033 : Nat.Prime 32061584033 := by
  apply certify 35 32061584033 3 [2, 2, 2, 2, 2, 727, 1378163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_727
    · exact prime_1378163
  · decide

theorem prime_32266331429 : Nat.Prime 32266331429 := by
  apply certify 35 32266331429 2 [2, 2, 101, 113, 613, 1153]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_101
    · exact prime_113
    · exact prime_613
    · exact prime_1153
  · decide

theorem prime_32398590067 : Nat.Prime 32398590067 := by
  apply certify 35 32398590067 2 [2, 3, 191, 1453, 19457]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_191
    · exact prime_1453
    · exact prime_19457
  · decide

theorem prime_32551177619 : Nat.Prime 32551177619 := by
  apply certify 35 32551177619 2 [2, 17, 957387577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_957387577
  · decide

theorem prime_33632365901 : Nat.Prime 33632365901 := by
  apply certify 35 33632365901 2 [2, 2, 5, 5, 7, 59, 151, 5393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_59
    · exact prime_151
    · exact prime_5393
  · decide

theorem prime_33786421289 : Nat.Prime 33786421289 := by
  apply certify 35 33786421289 3 [2, 2, 2, 18583, 227267]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_18583
    · exact prime_227267
  · decide

theorem prime_34277725151 : Nat.Prime 34277725151 := by
  apply certify 35 34277725151 13 [2, 5, 5, 685554503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_685554503
  · decide

theorem prime_34785858097 : Nat.Prime 34785858097 := by
  apply certify 36 34785858097 10 [2, 2, 2, 2, 3, 3, 11, 21960769]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_21960769
  · decide

theorem prime_35052101267 : Nat.Prime 35052101267 := by
  apply certify 36 35052101267 2 [2, 7, 13, 1163, 165601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_1163
    · exact prime_165601
  · decide

theorem prime_35346615607 : Nat.Prime 35346615607 := by
  apply certify 36 35346615607 3 [2, 3, 3, 29, 79, 857137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_29
    · exact prime_79
    · exact prime_857137
  · decide

theorem prime_35577314261 : Nat.Prime 35577314261 := by
  apply certify 36 35577314261 2 [2, 2, 5, 29, 61, 829, 1213]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_61
    · exact prime_829
    · exact prime_1213
  · decide

theorem prime_36357863449 : Nat.Prime 36357863449 := by
  apply certify 36 36357863449 7 [2, 2, 2, 3, 1514910977]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1514910977
  · decide

theorem prime_36828154367 : Nat.Prime 36828154367 := by
  apply certify 36 36828154367 5 [2, 19, 1481, 654397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_1481
    · exact prime_654397
  · decide

theorem prime_36942235997 : Nat.Prime 36942235997 := by
  apply certify 36 36942235997 2 [2, 2, 127, 1459, 49843]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_127
    · exact prime_1459
    · exact prime_49843
  · decide

theorem prime_37399923623 : Nat.Prime 37399923623 := by
  apply certify 36 37399923623 5 [2, 61, 306556751]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_61
    · exact prime_306556751
  · decide

theorem prime_37517625007 : Nat.Prime 37517625007 := by
  apply certify 36 37517625007 3 [2, 3, 17, 367819853]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_367819853
  · decide

theorem prime_37682629489 : Nat.Prime 37682629489 := by
  apply certify 36 37682629489 11 [2, 2, 2, 2, 3, 3, 3, 3, 7, 17, 163, 1499]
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
    · exact prime_7
    · exact prime_17
    · exact prime_163
    · exact prime_1499
  · decide

theorem prime_38073495571 : Nat.Prime 38073495571 := by
  apply certify 36 38073495571 3 [2, 3, 5, 11, 115374229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_115374229
  · decide

theorem prime_38743758709 : Nat.Prime 38743758709 := by
  apply certify 36 38743758709 2 [2, 2, 3, 31, 877, 118757]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_877
    · exact prime_118757
  · decide

theorem prime_38916101387 : Nat.Prime 38916101387 := by
  apply certify 36 38916101387 2 [2, 19458050693]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_19458050693
  · decide

theorem prime_38970793781 : Nat.Prime 38970793781 := by
  apply certify 36 38970793781 2 [2, 2, 5, 31, 62856119]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_62856119
  · decide

theorem prime_39730884251 : Nat.Prime 39730884251 := by
  apply certify 36 39730884251 2 [2, 5, 5, 5, 23, 6909719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_23
    · exact prime_6909719
  · decide

theorem prime_40093924733 : Nat.Prime 40093924733 := by
  apply certify 36 40093924733 2 [2, 2, 10023481183]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_10023481183
  · decide

theorem prime_40536860017 : Nat.Prime 40536860017 := by
  apply certify 36 40536860017 5 [2, 2, 2, 2, 3, 59, 1109, 12907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_59
    · exact prime_1109
    · exact prime_12907
  · decide

theorem prime_40935856751 : Nat.Prime 40935856751 := by
  apply certify 36 40935856751 11 [2, 5, 5, 5, 2591, 63197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_2591
    · exact prime_63197
  · decide

theorem prime_41673474881 : Nat.Prime 41673474881 := by
  apply certify 36 41673474881 3 [2, 2, 2, 2, 2, 2, 5, 6563, 19843]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_6563
    · exact prime_19843
  · decide

theorem prime_43311231863 : Nat.Prime 43311231863 := by
  apply certify 36 43311231863 5 [2, 53, 617, 662231]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_53
    · exact prime_617
    · exact prime_662231
  · decide

theorem prime_46893634301 : Nat.Prime 46893634301 := by
  apply certify 36 46893634301 2 [2, 2, 5, 5, 47, 1301, 7669]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_47
    · exact prime_1301
    · exact prime_7669
  · decide

theorem prime_47463450311 : Nat.Prime 47463450311 := by
  apply certify 36 47463450311 14 [2, 5, 43, 8677, 12721]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_43
    · exact prime_8677
    · exact prime_12721
  · decide

theorem prime_48104520133 : Nat.Prime 48104520133 := by
  apply certify 36 48104520133 2 [2, 2, 3, 10781, 371831]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_10781
    · exact prime_371831
  · decide

theorem prime_48666127327 : Nat.Prime 48666127327 := by
  apply certify 36 48666127327 3 [2, 3, 61, 1669, 79669]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_61
    · exact prime_1669
    · exact prime_79669
  · decide

theorem prime_48884382013 : Nat.Prime 48884382013 := by
  apply certify 36 48884382013 5 [2, 2, 3, 4073698501]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_4073698501
  · decide

theorem prime_48997346939 : Nat.Prime 48997346939 := by
  apply certify 36 48997346939 2 [2, 71, 345051739]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_71
    · exact prime_345051739
  · decide

theorem prime_49069209919 : Nat.Prime 49069209919 := by
  apply certify 36 49069209919 3 [2, 3, 41, 1129, 176677]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_1129
    · exact prime_176677
  · decide

theorem prime_49459870651 : Nat.Prime 49459870651 := by
  apply certify 36 49459870651 2 [2, 3, 5, 5, 43, 7668197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_43
    · exact prime_7668197
  · decide

theorem prime_50621806111 : Nat.Prime 50621806111 := by
  apply certify 36 50621806111 6 [2, 3, 5, 2753, 612929]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_2753
    · exact prime_612929
  · decide

theorem prime_51198710177 : Nat.Prime 51198710177 := by
  apply certify 36 51198710177 3 [2, 2, 2, 2, 2, 31, 2663, 19381]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_2663
    · exact prime_19381
  · decide

theorem prime_51779813951 : Nat.Prime 51779813951 := by
  apply certify 36 51779813951 26 [2, 5, 5, 29027, 35677]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_29027
    · exact prime_35677
  · decide

theorem prime_51804549919 : Nat.Prime 51804549919 := by
  apply certify 36 51804549919 3 [2, 3, 3, 3, 11, 229, 380843]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_229
    · exact prime_380843
  · decide

theorem prime_52310399759 : Nat.Prime 52310399759 := by
  apply certify 36 52310399759 7 [2, 26155199879]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_26155199879
  · decide

theorem prime_52466456351 : Nat.Prime 52466456351 := by
  apply certify 36 52466456351 11 [2, 5, 5, 7, 11, 29, 469919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_29
    · exact prime_469919
  · decide

theorem prime_53065976267 : Nat.Prime 53065976267 := by
  apply certify 36 53065976267 2 [2, 31, 229, 733, 5099]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_229
    · exact prime_733
    · exact prime_5099
  · decide

theorem prime_54046885853 : Nat.Prime 54046885853 := by
  apply certify 36 54046885853 2 [2, 2, 13511721463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13511721463
  · decide

theorem prime_54085071751 : Nat.Prime 54085071751 := by
  apply certify 36 54085071751 7 [2, 3, 5, 5, 5, 257, 280597]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_257
    · exact prime_280597
  · decide

theorem prime_54258305723 : Nat.Prime 54258305723 := by
  apply certify 36 54258305723 2 [2, 457, 59363573]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_457
    · exact prime_59363573
  · decide

theorem prime_54812557519 : Nat.Prime 54812557519 := by
  apply certify 36 54812557519 3 [2, 3, 79, 241, 439, 1093]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_241
    · exact prime_439
    · exact prime_1093
  · decide

theorem prime_56161353817 : Nat.Prime 56161353817 := by
  apply certify 36 56161353817 10 [2, 2, 2, 3, 3, 17, 17, 23, 239, 491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_17
    · exact prime_23
    · exact prime_239
    · exact prime_491
  · decide

theorem prime_56239068299 : Nat.Prime 56239068299 := by
  apply certify 36 56239068299 2 [2, 7, 22349, 179743]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_22349
    · exact prime_179743
  · decide

theorem prime_57322110049 : Nat.Prime 57322110049 := by
  apply certify 36 57322110049 11 [2, 2, 2, 2, 2, 3, 7, 211, 404269]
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
    · exact prime_211
    · exact prime_404269
  · decide

theorem prime_57669382517 : Nat.Prime 57669382517 := by
  apply certify 36 57669382517 2 [2, 2, 139, 5483, 18917]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_139
    · exact prime_5483
    · exact prime_18917
  · decide

theorem prime_59925288457 : Nat.Prime 59925288457 := by
  apply certify 36 59925288457 7 [2, 2, 2, 3, 3, 3, 3, 11, 17, 149, 3319]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_17
    · exact prime_149
    · exact prime_3319
  · decide

theorem prime_59990609339 : Nat.Prime 59990609339 := by
  apply certify 36 59990609339 2 [2, 11, 499, 5464621]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_499
    · exact prime_5464621
  · decide

theorem prime_60147860489 : Nat.Prime 60147860489 := by
  apply certify 36 60147860489 3 [2, 2, 2, 7518482561]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7518482561
  · decide

theorem prime_61759025333 : Nat.Prime 61759025333 := by
  apply certify 36 61759025333 2 [2, 2, 401, 6053, 6361]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_401
    · exact prime_6053
    · exact prime_6361
  · decide

theorem prime_62376966793 : Nat.Prime 62376966793 := by
  apply certify 36 62376966793 5 [2, 2, 2, 3, 3, 7, 123763823]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_123763823
  · decide

theorem prime_63490866251 : Nat.Prime 63490866251 := by
  apply certify 36 63490866251 6 [2, 5, 5, 5, 5, 7, 7256099]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7256099
  · decide

theorem prime_63498407821 : Nat.Prime 63498407821 := by
  apply certify 36 63498407821 2 [2, 2, 3, 5, 17, 23, 2706667]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_23
    · exact prime_2706667
  · decide

theorem prime_63527098769 : Nat.Prime 63527098769 := by
  apply certify 36 63527098769 3 [2, 2, 2, 2, 7, 97, 5847487]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_97
    · exact prime_5847487
  · decide

theorem prime_64335609001 : Nat.Prime 64335609001 := by
  apply certify 36 64335609001 7 [2, 2, 2, 3, 3, 5, 5, 5, 13, 549877]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_549877
  · decide

theorem prime_64345075603 : Nat.Prime 64345075603 := by
  apply certify 36 64345075603 3 [2, 3, 10724179267]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_10724179267
  · decide

theorem prime_65102355239 : Nat.Prime 65102355239 := by
  apply certify 36 65102355239 11 [2, 32551177619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_32551177619
  · decide

theorem prime_65213231141 : Nat.Prime 65213231141 := by
  apply certify 36 65213231141 2 [2, 2, 5, 17, 83, 2310887]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_83
    · exact prime_2310887
  · decide

theorem prime_65797035833 : Nat.Prime 65797035833 := by
  apply certify 36 65797035833 3 [2, 2, 2, 11, 41, 43, 424103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_41
    · exact prime_43
    · exact prime_424103
  · decide

theorem prime_67907968627 : Nat.Prime 67907968627 := by
  apply certify 36 67907968627 2 [2, 3, 13339, 848489]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13339
    · exact prime_848489
  · decide

theorem prime_68544757217 : Nat.Prime 68544757217 := by
  apply certify 36 68544757217 3 [2, 2, 2, 2, 2, 13, 167, 463, 2131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_167
    · exact prime_463
    · exact prime_2131
  · decide

theorem prime_69175531319 : Nat.Prime 69175531319 := by
  apply certify 37 69175531319 11 [2, 71, 109, 1237, 3613]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_71
    · exact prime_109
    · exact prime_1237
    · exact prime_3613
  · decide

theorem prime_69758972033 : Nat.Prime 69758972033 := by
  apply certify 37 69758972033 3 [2, 2, 2, 2, 2, 2, 2, 23, 1153, 20551]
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
    · exact prime_23
    · exact prime_1153
    · exact prime_20551
  · decide

theorem prime_71029625857 : Nat.Prime 71029625857 := by
  apply certify 37 71029625857 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 61, 173, 313]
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
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_61
    · exact prime_173
    · exact prime_313
  · decide

theorem prime_72096903889 : Nat.Prime 72096903889 := by
  apply certify 37 72096903889 7 [2, 2, 2, 2, 3, 1502018831]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1502018831
  · decide

theorem prime_72455420017 : Nat.Prime 72455420017 := by
  apply certify 37 72455420017 10 [2, 2, 2, 2, 3, 3, 7, 109, 659453]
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
    · exact prime_109
    · exact prime_659453
  · decide

theorem prime_73138484609 : Nat.Prime 73138484609 := by
  apply certify 37 73138484609 3 [2, 2, 2, 2, 2, 2, 2, 7, 367, 222419]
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
    · exact prime_367
    · exact prime_222419
  · decide

theorem prime_73612491683 : Nat.Prime 73612491683 := by
  apply certify 37 73612491683 2 [2, 193, 2069, 92173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_193
    · exact prime_2069
    · exact prime_92173
  · decide

theorem prime_73926919813 : Nat.Prime 73926919813 := by
  apply certify 37 73926919813 2 [2, 2, 3, 6160576651]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_6160576651
  · decide

theorem prime_74615773451 : Nat.Prime 74615773451 := by
  apply certify 37 74615773451 2 [2, 5, 5, 1999, 746531]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_1999
    · exact prime_746531
  · decide

theorem prime_76556117563 : Nat.Prime 76556117563 := by
  apply certify 37 76556117563 5 [2, 3, 101, 126330227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_101
    · exact prime_126330227
  · decide

theorem prime_77096358067 : Nat.Prime 77096358067 := by
  apply certify 37 77096358067 5 [2, 3, 7, 13, 141202121]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_141202121
  · decide

theorem prime_77348474771 : Nat.Prime 77348474771 := by
  apply certify 37 77348474771 6 [2, 5, 7, 8999, 122789]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_8999
    · exact prime_122789
  · decide

theorem prime_78524052547 : Nat.Prime 78524052547 := by
  apply certify 37 78524052547 2 [2, 3, 263, 337, 147661]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_263
    · exact prime_337
    · exact prime_147661
  · decide

theorem prime_79202089243 : Nat.Prime 79202089243 := by
  apply certify 37 79202089243 2 [2, 3, 3, 17, 157, 1648601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_157
    · exact prime_1648601
  · decide

theorem prime_80156060011 : Nat.Prime 80156060011 := by
  apply certify 37 80156060011 3 [2, 3, 3, 5, 13, 137, 500069]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_137
    · exact prime_500069
  · decide

theorem prime_80319507361 : Nat.Prime 80319507361 := by
  apply certify 37 80319507361 13 [2, 2, 2, 2, 2, 3, 5, 43, 3891449]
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
    · exact prime_43
    · exact prime_3891449
  · decide

theorem prime_81184703513 : Nat.Prime 81184703513 := by
  apply certify 37 81184703513 3 [2, 2, 2, 11, 37, 24933877]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_37
    · exact prime_24933877
  · decide

theorem prime_82229968673 : Nat.Prime 82229968673 := by
  apply certify 37 82229968673 3 [2, 2, 2, 2, 2, 19, 41, 3298699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_41
    · exact prime_3298699
  · decide

theorem prime_82273522451 : Nat.Prime 82273522451 := by
  apply certify 37 82273522451 2 [2, 5, 5, 7, 235067207]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_235067207
  · decide

theorem prime_84083345989 : Nat.Prime 84083345989 := by
  apply certify 37 84083345989 2 [2, 2, 3, 61, 114867959]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_61
    · exact prime_114867959
  · decide

theorem prime_84369193261 : Nat.Prime 84369193261 := by
  apply certify 37 84369193261 2 [2, 2, 3, 5, 11, 11, 1511, 7691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_1511
    · exact prime_7691
  · decide

theorem prime_84541427323 : Nat.Prime 84541427323 := by
  apply certify 37 84541427323 2 [2, 3, 11, 11, 263, 442769]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_263
    · exact prime_442769
  · decide

theorem prime_85409016389 : Nat.Prime 85409016389 := by
  apply certify 37 85409016389 2 [2, 2, 6053, 3527549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_6053
    · exact prime_3527549
  · decide

theorem prime_85921176269 : Nat.Prime 85921176269 := by
  apply certify 37 85921176269 2 [2, 2, 19, 23, 2143, 22937]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_23
    · exact prime_2143
    · exact prime_22937
  · decide

theorem prime_86622463727 : Nat.Prime 86622463727 := by
  apply certify 37 86622463727 5 [2, 43311231863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_43311231863
  · decide

theorem prime_87496001443 : Nat.Prime 87496001443 := by
  apply certify 37 87496001443 2 [2, 3, 3, 3, 29, 55872287]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_29
    · exact prime_55872287
  · decide

theorem prime_88350906983 : Nat.Prime 88350906983 := by
  apply certify 37 88350906983 11 [2, 13, 3398111807]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_3398111807
  · decide

theorem prime_88521492463 : Nat.Prime 88521492463 := by
  apply certify 37 88521492463 29 [2, 3, 13, 1134890929]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_1134890929
  · decide

theorem prime_89425386901 : Nat.Prime 89425386901 := by
  apply certify 37 89425386901 14 [2, 2, 3, 3, 5, 5, 23, 23, 31, 73, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_23
    · exact prime_23
    · exact prime_31
    · exact prime_73
    · exact prime_83
  · decide

theorem prime_92818711171 : Nat.Prime 92818711171 := by
  apply certify 37 92818711171 2 [2, 3, 3, 5, 1031319013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_1031319013
  · decide

theorem prime_93259513339 : Nat.Prime 93259513339 := by
  apply certify 37 93259513339 13 [2, 3, 31, 487, 863, 1193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_487
    · exact prime_863
    · exact prime_1193
  · decide

theorem prime_96890231857 : Nat.Prime 96890231857 := by
  apply certify 37 96890231857 5 [2, 2, 2, 2, 3, 11, 183504227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_183504227
  · decide

theorem prime_100241239409 : Nat.Prime 100241239409 := by
  apply certify 37 100241239409 3 [2, 2, 2, 2, 31, 83, 2434931]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_83
    · exact prime_2434931
  · decide

theorem prime_100725442189 : Nat.Prime 100725442189 := by
  apply certify 37 100725442189 2 [2, 2, 3, 7, 353, 353, 9623]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_353
    · exact prime_353
    · exact prime_9623
  · decide

theorem prime_102417797101 : Nat.Prime 102417797101 := by
  apply certify 37 102417797101 6 [2, 2, 3, 5, 5, 17, 23, 727, 1201]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_17
    · exact prime_23
    · exact prime_727
    · exact prime_1201
  · decide

theorem prime_105568827347 : Nat.Prime 105568827347 := by
  apply certify 37 105568827347 2 [2, 191707, 275339]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_191707
    · exact prime_275339
  · decide

theorem prime_105864563687 : Nat.Prime 105864563687 := by
  apply certify 37 105864563687 5 [2, 7, 1609, 2099, 2239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_1609
    · exact prime_2099
    · exact prime_2239
  · decide

theorem prime_106554351283 : Nat.Prime 106554351283 := by
  apply certify 37 106554351283 2 [2, 3, 17759058547]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17759058547
  · decide

theorem prime_108384686461 : Nat.Prime 108384686461 := by
  apply certify 37 108384686461 2 [2, 2, 3, 3, 5, 3163, 190369]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_3163
    · exact prime_190369
  · decide

theorem prime_112853161087 : Nat.Prime 112853161087 := by
  apply certify 37 112853161087 6 [2, 3, 331, 1373, 41387]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_331
    · exact prime_1373
    · exact prime_41387
  · decide

theorem prime_113409207049 : Nat.Prime 113409207049 := by
  apply certify 37 113409207049 7 [2, 2, 2, 3, 29, 37, 229, 19231]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_37
    · exact prime_229
    · exact prime_19231
  · decide

theorem prime_113429652233 : Nat.Prime 113429652233 := by
  apply certify 37 113429652233 3 [2, 2, 2, 13, 47, 179, 129641]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_47
    · exact prime_179
    · exact prime_129641
  · decide

theorem prime_114180497957 : Nat.Prime 114180497957 := by
  apply certify 37 114180497957 2 [2, 2, 7, 7, 582553561]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_582553561
  · decide

theorem prime_114329264039 : Nat.Prime 114329264039 := by
  apply certify 37 114329264039 7 [2, 11, 5196784729]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_5196784729
  · decide

theorem prime_114497950577 : Nat.Prime 114497950577 := by
  apply certify 37 114497950577 3 [2, 2, 2, 2, 47, 3049, 49937]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_47
    · exact prime_3049
    · exact prime_49937
  · decide

theorem prime_115809748319 : Nat.Prime 115809748319 := by
  apply certify 37 115809748319 11 [2, 11, 11, 11, 277, 157057]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_11
    · exact prime_11
    · exact prime_277
    · exact prime_157057
  · decide

theorem prime_118602347341 : Nat.Prime 118602347341 := by
  apply certify 37 118602347341 2 [2, 2, 3, 5, 1976705789]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1976705789
  · decide

theorem prime_119685831127 : Nat.Prime 119685831127 := by
  apply certify 37 119685831127 5 [2, 3, 19947638521]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19947638521
  · decide

theorem prime_120983950741 : Nat.Prime 120983950741 := by
  apply certify 37 120983950741 2 [2, 2, 3, 5, 2016399179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_2016399179
  · decide

theorem prime_122216021077 : Nat.Prime 122216021077 := by
  apply certify 37 122216021077 5 [2, 2, 3, 50971, 199813]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_50971
    · exact prime_199813
  · decide

theorem prime_122681203361 : Nat.Prime 122681203361 := by
  apply certify 37 122681203361 3 [2, 2, 2, 2, 2, 5, 19, 40355659]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
    · exact prime_40355659
  · decide

theorem prime_126223141511 : Nat.Prime 126223141511 := by
  apply certify 37 126223141511 23 [2, 5, 461, 1153, 23747]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_461
    · exact prime_1153
    · exact prime_23747
  · decide

theorem prime_141238007569 : Nat.Prime 141238007569 := by
  apply certify 38 141238007569 11 [2, 2, 2, 2, 3, 3, 7, 140117071]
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
    · exact prime_140117071
  · decide

theorem prime_141716390041 : Nat.Prime 141716390041 := by
  apply certify 38 141716390041 11 [2, 2, 2, 3, 3, 5, 393656639]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_393656639
  · decide

theorem prime_145339686293 : Nat.Prime 145339686293 := by
  apply certify 38 145339686293 2 [2, 2, 38177, 951749]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_38177
    · exact prime_951749
  · decide

theorem prime_146787793349 : Nat.Prime 146787793349 := by
  apply certify 38 146787793349 2 [2, 2, 7, 7, 31, 61, 396043]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_31
    · exact prime_61
    · exact prime_396043
  · decide

theorem prime_147257895307 : Nat.Prime 147257895307 := by
  apply certify 38 147257895307 2 [2, 3, 24542982551]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_24542982551
  · decide

theorem prime_148546062383 : Nat.Prime 148546062383 := by
  apply certify 38 148546062383 5 [2, 53, 1401377947]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_53
    · exact prime_1401377947
  · decide

theorem prime_151686423613 : Nat.Prime 151686423613 := by
  apply certify 38 151686423613 5 [2, 2, 3, 3, 1039, 4055353]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1039
    · exact prime_4055353
  · decide

theorem prime_152281124909 : Nat.Prime 152281124909 := by
  apply certify 38 152281124909 3 [2, 2, 11, 1019, 3396403]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_1019
    · exact prime_3396403
  · decide

theorem prime_155655874097 : Nat.Prime 155655874097 := by
  apply certify 38 155655874097 3 [2, 2, 2, 2, 17, 1451, 394393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_1451
    · exact prime_394393
  · decide

theorem prime_158283543323 : Nat.Prime 158283543323 := by
  apply certify 38 158283543323 2 [2, 17, 29, 491, 326947]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_29
    · exact prime_491
    · exact prime_326947
  · decide

theorem prime_164459937347 : Nat.Prime 164459937347 := by
  apply certify 38 164459937347 2 [2, 82229968673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_82229968673
  · decide

theorem prime_164623050173 : Nat.Prime 164623050173 := by
  apply certify 38 164623050173 2 [2, 2, 7, 5879394649]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_5879394649
  · decide

theorem prime_165718387477 : Nat.Prime 165718387477 := by
  apply certify 38 165718387477 2 [2, 2, 3, 3, 4603288541]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_4603288541
  · decide

theorem prime_168796765919 : Nat.Prime 168796765919 := by
  apply certify 38 168796765919 11 [2, 11, 859, 1193, 7487]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_859
    · exact prime_1193
    · exact prime_7487
  · decide

theorem prime_175660398481 : Nat.Prime 175660398481 := by
  apply certify 38 175660398481 23 [2, 2, 2, 2, 3, 5, 7, 29, 1171, 3079]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_29
    · exact prime_1171
    · exact prime_3079
  · decide

theorem prime_176206091123 : Nat.Prime 176206091123 := by
  apply certify 38 176206091123 2 [2, 2351, 37474711]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2351
    · exact prime_37474711
  · decide

theorem prime_178269581909 : Nat.Prime 178269581909 := by
  apply certify 38 178269581909 2 [2, 2, 11, 157, 179, 144169]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_157
    · exact prime_179
    · exact prime_144169
  · decide

theorem prime_184414053743 : Nat.Prime 184414053743 := by
  apply certify 38 184414053743 5 [2, 691, 6673, 19997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_691
    · exact prime_6673
    · exact prime_19997
  · decide

theorem prime_184641025427 : Nat.Prime 184641025427 := by
  apply certify 38 184641025427 2 [2, 11, 13, 645597991]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_13
    · exact prime_645597991
  · decide

theorem prime_185073049121 : Nat.Prime 185073049121 := by
  apply certify 38 185073049121 3 [2, 2, 2, 2, 2, 5, 29, 39886433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_29
    · exact prime_39886433
  · decide

theorem prime_189486171437 : Nat.Prime 189486171437 := by
  apply certify 38 189486171437 2 [2, 2, 71, 191, 3493219]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_71
    · exact prime_191
    · exact prime_3493219
  · decide

theorem prime_193627077473 : Nat.Prime 193627077473 := by
  apply certify 38 193627077473 3 [2, 2, 2, 2, 2, 37, 9721, 16823]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_37
    · exact prime_9721
    · exact prime_16823
  · decide

theorem prime_193634386019 : Nat.Prime 193634386019 := by
  apply certify 38 193634386019 2 [2, 212851, 454859]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_212851
    · exact prime_454859
  · decide

theorem prime_198461936581 : Nat.Prime 198461936581 := by
  apply certify 38 198461936581 2 [2, 2, 3, 5, 3307698943]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_3307698943
  · decide

theorem prime_198731611471 : Nat.Prime 198731611471 := by
  apply certify 38 198731611471 14 [2, 3, 5, 7, 61, 15513787]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_61
    · exact prime_15513787
  · decide

theorem prime_199859912347 : Nat.Prime 199859912347 := by
  apply certify 38 199859912347 2 [2, 3, 28163, 1182757]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_28163
    · exact prime_1182757
  · decide

theorem prime_206710538509 : Nat.Prime 206710538509 := by
  apply certify 38 206710538509 2 [2, 2, 3, 3, 47, 8747, 13967]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_47
    · exact prime_8747
    · exact prime_13967
  · decide

theorem prime_208665164173 : Nat.Prime 208665164173 := by
  apply certify 38 208665164173 5 [2, 2, 3, 17388763681]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17388763681
  · decide

theorem prime_210026429003 : Nat.Prime 210026429003 := by
  apply certify 38 210026429003 2 [2, 13, 8077939577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_8077939577
  · decide

theorem prime_214378784047 : Nat.Prime 214378784047 := by
  apply certify 38 214378784047 5 [2, 3, 3, 7, 14369, 118409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_14369
    · exact prime_118409
  · decide

theorem prime_214570055551 : Nat.Prime 214570055551 := by
  apply certify 38 214570055551 3 [2, 3, 5, 5, 23, 719, 86501]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_23
    · exact prime_719
    · exact prime_86501
  · decide

theorem prime_217588544993 : Nat.Prime 217588544993 := by
  apply certify 38 217588544993 5 [2, 2, 2, 2, 2, 7, 13, 17, 1723, 2551]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_1723
    · exact prime_2551
  · decide

theorem prime_217716193441 : Nat.Prime 217716193441 := by
  apply certify 38 217716193441 11 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 2473, 6793]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_2473
    · exact prime_6793
  · decide

theorem prime_217975496351 : Nat.Prime 217975496351 := by
  apply certify 38 217975496351 13 [2, 5, 5, 8089, 538943]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_8089
    · exact prime_538943
  · decide

theorem prime_220968926203 : Nat.Prime 220968926203 := by
  apply certify 38 220968926203 5 [2, 3, 36828154367]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_36828154367
  · decide

theorem prime_222216281179 : Nat.Prime 222216281179 := by
  apply certify 38 222216281179 2 [2, 3, 241, 593, 259151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_241
    · exact prime_593
    · exact prime_259151
  · decide

theorem prime_224443212139 : Nat.Prime 224443212139 := by
  apply certify 38 224443212139 2 [2, 3, 3, 83, 150229727]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_83
    · exact prime_150229727
  · decide

theorem prime_225764204291 : Nat.Prime 225764204291 := by
  apply certify 38 225764204291 2 [2, 5, 22576420429]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_22576420429
  · decide

theorem prime_226848674693 : Nat.Prime 226848674693 := by
  apply certify 38 226848674693 2 [2, 2, 691, 82072603]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_691
    · exact prime_82072603
  · decide

theorem prime_228153059339 : Nat.Prime 228153059339 := by
  apply certify 38 228153059339 2 [2, 103, 1107539123]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_1107539123
  · decide

theorem prime_228934917073 : Nat.Prime 228934917073 := by
  apply certify 38 228934917073 13 [2, 2, 2, 2, 3, 3, 6329, 251197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_6329
    · exact prime_251197
  · decide

theorem prime_231619496639 : Nat.Prime 231619496639 := by
  apply certify 38 231619496639 11 [2, 115809748319]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_115809748319
  · decide

theorem prime_238140638137 : Nat.Prime 238140638137 := by
  apply certify 38 238140638137 5 [2, 2, 2, 3, 3, 47, 2141, 32869]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_47
    · exact prime_2141
    · exact prime_32869
  · decide

theorem prime_242764023211 : Nat.Prime 242764023211 := by
  apply certify 38 242764023211 2 [2, 3, 5, 67, 120778121]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_67
    · exact prime_120778121
  · decide

theorem prime_244955611097 : Nat.Prime 244955611097 := by
  apply certify 38 244955611097 3 [2, 2, 2, 7, 7, 19, 32888777]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_32888777
  · decide

theorem prime_249123413437 : Nat.Prime 249123413437 := by
  apply certify 38 249123413437 2 [2, 2, 3, 37, 3307, 169667]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_3307
    · exact prime_169667
  · decide

theorem prime_249720436673 : Nat.Prime 249720436673 := by
  apply certify 38 249720436673 5 [2, 2, 2, 2, 2, 2, 7, 383, 1455383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_383
    · exact prime_1455383
  · decide

theorem prime_251561824861 : Nat.Prime 251561824861 := by
  apply certify 38 251561824861 11 [2, 2, 3, 5, 4192697081]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_4192697081
  · decide

theorem prime_253570355341 : Nat.Prime 253570355341 := by
  apply certify 38 253570355341 17 [2, 2, 3, 5, 4226172589]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_4226172589
  · decide

theorem prime_256760213273 : Nat.Prime 256760213273 := by
  apply certify 38 256760213273 3 [2, 2, 2, 71, 199, 2271571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_71
    · exact prime_199
    · exact prime_2271571
  · decide

theorem prime_257762163053 : Nat.Prime 257762163053 := by
  apply certify 38 257762163053 2 [2, 2, 44537, 1446899]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_44537
    · exact prime_1446899
  · decide

theorem prime_262821363001 : Nat.Prime 262821363001 := by
  apply certify 38 262821363001 11 [2, 2, 2, 3, 5, 5, 5, 7, 163, 76781]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_163
    · exact prime_76781
  · decide

theorem prime_267994080931 : Nat.Prime 267994080931 := by
  apply certify 38 267994080931 3 [2, 3, 5, 8933136031]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_8933136031
  · decide

theorem prime_271557297703 : Nat.Prime 271557297703 := by
  apply certify 38 271557297703 3 [2, 3, 3, 28669, 526231]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_28669
    · exact prime_526231
  · decide

theorem prime_274993616837 : Nat.Prime 274993616837 := by
  apply certify 39 274993616837 2 [2, 2, 17, 47911, 84407]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_47911
    · exact prime_84407
  · decide

theorem prime_276494946463 : Nat.Prime 276494946463 := by
  apply certify 39 276494946463 3 [2, 3, 3, 7, 41, 43, 1244699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_41
    · exact prime_43
    · exact prime_1244699
  · decide

theorem prime_277945892813 : Nat.Prime 277945892813 := by
  apply certify 39 277945892813 2 [2, 2, 7, 283, 35076463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_283
    · exact prime_35076463
  · decide

theorem prime_287081053799 : Nat.Prime 287081053799 := by
  apply certify 39 287081053799 7 [2, 7, 11, 1864162687]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_1864162687
  · decide

theorem prime_296866269787 : Nat.Prime 296866269787 := by
  apply certify 39 296866269787 14 [2, 3, 877, 56417003]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_877
    · exact prime_56417003
  · decide

theorem prime_304562249819 : Nat.Prime 304562249819 := by
  apply certify 39 304562249819 2 [2, 152281124909]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_152281124909
  · decide

theorem prime_306321944221 : Nat.Prime 306321944221 := by
  apply certify 39 306321944221 6 [2, 2, 3, 3, 5, 311, 5471989]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_311
    · exact prime_5471989
  · decide

theorem prime_319786768999 : Nat.Prime 319786768999 := by
  apply certify 39 319786768999 3 [2, 3, 3, 367, 379, 127727]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_367
    · exact prime_379
    · exact prime_127727
  · decide

theorem prime_323515536299 : Nat.Prime 323515536299 := by
  apply certify 39 323515536299 2 [2, 67, 227, 10635661]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_67
    · exact prime_227
    · exact prime_10635661
  · decide

theorem prime_325663299461 : Nat.Prime 325663299461 := by
  apply certify 39 325663299461 2 [2, 2, 5, 59, 275985847]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_59
    · exact prime_275985847
  · decide

theorem prime_327664373551 : Nat.Prime 327664373551 := by
  apply certify 39 327664373551 3 [2, 3, 5, 5, 59, 37024223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_59
    · exact prime_37024223
  · decide

theorem prime_328355101187 : Nat.Prime 328355101187 := by
  apply certify 39 328355101187 2 [2, 7, 7, 7, 13381, 35771]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_13381
    · exact prime_35771
  · decide

theorem prime_344882486933 : Nat.Prime 344882486933 := by
  apply certify 39 344882486933 2 [2, 2, 97, 467, 601, 3167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_97
    · exact prime_467
    · exact prime_601
    · exact prime_3167
  · decide

theorem prime_355920274261 : Nat.Prime 355920274261 := by
  apply certify 39 355920274261 2 [2, 2, 3, 3, 3, 3, 5, 219703873]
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
    · exact prime_219703873
  · decide

theorem prime_360422060563 : Nat.Prime 360422060563 := by
  apply certify 39 360422060563 5 [2, 3, 3, 3, 97, 68809099]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_97
    · exact prime_68809099
  · decide

theorem prime_363145461253 : Nat.Prime 363145461253 := by
  apply certify 39 363145461253 2 [2, 2, 3, 7, 37, 41, 2849809]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_37
    · exact prime_41
    · exact prime_2849809
  · decide

theorem prime_377032257257 : Nat.Prime 377032257257 := by
  apply certify 39 377032257257 3 [2, 2, 2, 103, 1109, 412591]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_103
    · exact prime_1109
    · exact prime_412591
  · decide

theorem prime_381030885583 : Nat.Prime 381030885583 := by
  apply certify 39 381030885583 3 [2, 3, 109, 9871, 59023]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_109
    · exact prime_9871
    · exact prime_59023
  · decide

theorem prime_382188087913 : Nat.Prime 382188087913 := by
  apply certify 39 382188087913 10 [2, 2, 2, 3, 1877, 2251, 3769]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_1877
    · exact prime_2251
    · exact prime_3769
  · decide

theorem prime_383292387383 : Nat.Prime 383292387383 := by
  apply certify 39 383292387383 5 [2, 89, 2153328019]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_89
    · exact prime_2153328019
  · decide

theorem prime_389647278803 : Nat.Prime 389647278803 := by
  apply certify 39 389647278803 2 [2, 7829, 24884869]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7829
    · exact prime_24884869
  · decide

theorem prime_389671534121 : Nat.Prime 389671534121 := by
  apply certify 39 389671534121 3 [2, 2, 2, 5, 11, 885617123]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_885617123
  · decide

theorem prime_390384640091 : Nat.Prime 390384640091 := by
  apply certify 39 390384640091 2 [2, 5, 157, 673, 369469]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_157
    · exact prime_673
    · exact prime_369469
  · decide

theorem prime_396656997391 : Nat.Prime 396656997391 := by
  apply certify 39 396656997391 3 [2, 3, 3, 5, 223, 1123, 17599]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_223
    · exact prime_1123
    · exact prime_17599
  · decide

theorem prime_399583491793 : Nat.Prime 399583491793 := by
  apply certify 39 399583491793 5 [2, 2, 2, 2, 3, 43, 397, 487649]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_397
    · exact prime_487649
  · decide

theorem prime_406388812339 : Nat.Prime 406388812339 := by
  apply certify 39 406388812339 2 [2, 3, 3, 3, 29, 151, 1718593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_29
    · exact prime_151
    · exact prime_1718593
  · decide

theorem prime_409592688721 : Nat.Prime 409592688721 := by
  apply certify 39 409592688721 14 [2, 2, 2, 2, 3, 5, 1706636203]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_1706636203
  · decide

theorem prime_412451664007 : Nat.Prime 412451664007 := by
  apply certify 39 412451664007 11 [2, 3, 389, 176714509]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_389
    · exact prime_176714509
  · decide

theorem prime_434415297773 : Nat.Prime 434415297773 := by
  apply certify 39 434415297773 2 [2, 2, 47, 2310719669]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_47
    · exact prime_2310719669
  · decide

theorem prime_436229134529 : Nat.Prime 436229134529 := by
  apply certify 39 436229134529 3 [2, 2, 2, 2, 2, 2, 11, 587, 1055611]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_587
    · exact prime_1055611
  · decide

theorem prime_442529233057 : Nat.Prime 442529233057 := by
  apply certify 39 442529233057 11 [2, 2, 2, 2, 2, 3, 3, 39157, 39241]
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
    · exact prime_39157
    · exact prime_39241
  · decide

theorem prime_447694640707 : Nat.Prime 447694640707 := by
  apply certify 39 447694640707 2 [2, 3, 74615773451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_74615773451
  · decide

theorem prime_448337584483 : Nat.Prime 448337584483 := by
  apply certify 39 448337584483 2 [2, 3, 268123, 278689]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_268123
    · exact prime_278689
  · decide

theorem prime_450375443447 : Nat.Prime 450375443447 := by
  apply certify 39 450375443447 5 [2, 43, 83, 63095467]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_83
    · exact prime_63095467
  · decide

theorem prime_451412644349 : Nat.Prime 451412644349 := by
  apply certify 39 451412644349 2 [2, 2, 112853161087]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_112853161087
  · decide

theorem prime_455159754601 : Nat.Prime 455159754601 := by
  apply certify 39 455159754601 7 [2, 2, 2, 3, 5, 5, 19267, 39373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_19267
    · exact prime_39373
  · decide

theorem prime_456092431897 : Nat.Prime 456092431897 := by
  apply certify 39 456092431897 5 [2, 2, 2, 3, 41, 10987, 42187]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_10987
    · exact prime_42187
  · decide

theorem prime_456306118679 : Nat.Prime 456306118679 := by
  apply certify 39 456306118679 11 [2, 228153059339]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_228153059339
  · decide

theorem prime_461441317069 : Nat.Prime 461441317069 := by
  apply certify 39 461441317069 2 [2, 2, 3, 3, 887, 14450749]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_887
    · exact prime_14450749
  · decide

theorem prime_469484336597 : Nat.Prime 469484336597 := by
  apply certify 39 469484336597 2 [2, 2, 11, 10670098559]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_10670098559
  · decide

theorem prime_479245548527 : Nat.Prime 479245548527 := by
  apply certify 39 479245548527 5 [2, 97, 547, 4516157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_97
    · exact prime_547
    · exact prime_4516157
  · decide

theorem prime_480882887909 : Nat.Prime 480882887909 := by
  apply certify 39 480882887909 2 [2, 2, 53, 311, 7293619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_53
    · exact prime_311
    · exact prime_7293619
  · decide

theorem prime_481473371273 : Nat.Prime 481473371273 := by
  apply certify 39 481473371273 3 [2, 2, 2, 17, 653, 1699, 3191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_653
    · exact prime_1699
    · exact prime_3191
  · decide

theorem prime_499824849593 : Nat.Prime 499824849593 := by
  apply certify 39 499824849593 3 [2, 2, 2, 3559, 17554961]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3559
    · exact prime_17554961
  · decide

theorem prime_500258653703 : Nat.Prime 500258653703 := by
  apply certify 39 500258653703 5 [2, 35521, 7041731]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_35521
    · exact prime_7041731
  · decide

theorem prime_501883578137 : Nat.Prime 501883578137 := by
  apply certify 39 501883578137 3 [2, 2, 2, 139, 39511, 11423]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_139
    · exact prime_39511
    · exact prime_11423
  · decide

end OrdowskiPrimes.Supplement
