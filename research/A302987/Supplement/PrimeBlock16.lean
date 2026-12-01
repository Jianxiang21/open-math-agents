import PrimeBlock15

namespace OrdowskiPrimes.Supplement
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_40153629883277189272163 : Nat.Prime 40153629883277189272163 := by
  apply certify 76 40153629883277189272163 2 [2, 13, 17, 2732297, 416149, 79896137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_17
    · exact prime_2732297
    · exact prime_416149
    · exact prime_79896137
  · decide

theorem prime_40952612855123379104311 : Nat.Prime 40952612855123379104311 := by
  apply certify 76 40952612855123379104311 6 [2, 3, 3, 3, 5, 7, 11, 11, 19, 79, 5581, 21376752379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_19
    · exact prime_79
    · exact prime_5581
    · exact prime_21376752379
  · decide

theorem prime_41153188734232690469413 : Nat.Prime 41153188734232690469413 := by
  apply certify 76 41153188734232690469413 2 [2, 2, 3, 43, 1367713, 58312117917289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_1367713
    · exact prime_58312117917289
  · decide

theorem prime_42044787797431183165129 : Nat.Prime 42044787797431183165129 := by
  apply certify 76 42044787797431183165129 23 [2, 2, 2, 3, 7, 13, 599, 32139025816402783]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_599
    · exact prime_32139025816402783
  · decide

theorem prime_42388127166240623628631 : Nat.Prime 42388127166240623628631 := by
  apply certify 76 42388127166240623628631 3 [2, 3, 3, 5, 7, 11, 23, 4003, 9679, 6863838841]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_4003
    · exact prime_9679
    · exact prime_6863838841
  · decide

theorem prime_48512510060609154696109 : Nat.Prime 48512510060609154696109 := by
  apply certify 76 48512510060609154696109 6 [2, 2, 3, 7, 10457, 50837569, 1086382039]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_10457
    · exact prime_50837569
    · exact prime_1086382039
  · decide

theorem prime_49014924322634391276691 : Nat.Prime 49014924322634391276691 := by
  apply certify 76 49014924322634391276691 3 [2, 3, 5, 19, 103, 150407, 2177363, 2549279]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_103
    · exact prime_150407
    · exact prime_2177363
    · exact prime_2549279
  · decide

theorem prime_49383925008066074992259 : Nat.Prime 49383925008066074992259 := by
  apply certify 76 49383925008066074992259 2 [2, 7, 11, 19, 14519, 1162450791212657]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_14519
    · exact prime_1162450791212657
  · decide

theorem prime_50565024266417905866007 : Nat.Prime 50565024266417905866007 := by
  apply certify 76 50565024266417905866007 5 [2, 3, 7, 7, 11, 23, 148891, 4565768858663]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_148891
    · exact prime_4565768858663
  · decide

theorem prime_54887870591402342275433 : Nat.Prime 54887870591402342275433 := by
  apply certify 76 54887870591402342275433 3 [2, 2, 2, 7, 206710538509, 4741608983]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_206710538509
    · exact prime_4741608983
  · decide

theorem prime_58776929913800764275751 : Nat.Prime 58776929913800764275751 := by
  apply certify 76 58776929913800764275751 3 [2, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 937, 24239, 869381203]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_937
    · exact prime_24239
    · exact prime_869381203
  · decide

theorem prime_59833548111234085096897 : Nat.Prime 59833548111234085096897 := by
  apply certify 76 59833548111234085096897 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 13, 281, 15809, 199859912347]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact prime_13
    · exact prime_281
    · exact prime_15809
    · exact prime_199859912347
  · decide

theorem prime_61231897929595806272267 : Nat.Prime 61231897929595806272267 := by
  apply certify 76 61231897929595806272267 2 [2, 11, 409, 6805056449166015367]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_409
    · exact prime_6805056449166015367
  · decide

theorem prime_62699930739059967744059 : Nat.Prime 62699930739059967744059 := by
  apply certify 76 62699930739059967744059 2 [2, 89, 1021, 2797, 60631, 2034389563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_89
    · exact prime_1021
    · exact prime_2797
    · exact prime_60631
    · exact prime_2034389563
  · decide

theorem prime_63542853433961944374151 : Nat.Prime 63542853433961944374151 := by
  apply certify 76 63542853433961944374151 6 [2, 3, 3, 3, 5, 5, 7, 13, 13, 17, 877, 2668699568107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_17
    · exact prime_877
    · exact prime_2668699568107
  · decide

theorem prime_64391000674784628217207 : Nat.Prime 64391000674784628217207 := by
  apply certify 76 64391000674784628217207 3 [2, 3, 189613, 56598616370172077]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_189613
    · exact prime_56598616370172077
  · decide

theorem prime_64906075386996421342201 : Nat.Prime 64906075386996421342201 := by
  apply certify 76 64906075386996421342201 11 [2, 2, 2, 3, 5, 5, 53, 523, 3902622472371323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_53
    · exact prime_523
    · exact prime_3902622472371323
  · decide

theorem prime_66539823693947486273701 : Nat.Prime 66539823693947486273701 := by
  apply certify 76 66539823693947486273701 11 [2, 2, 3, 3, 5, 5, 17, 43, 146117, 692183133359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_17
    · exact prime_43
    · exact prime_146117
    · exact prime_692183133359
  · decide

theorem prime_69783254377685210178073 : Nat.Prime 69783254377685210178073 := by
  apply certify 76 69783254377685210178073 5 [2, 2, 2, 3, 3, 19559831, 49551137039821]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_19559831
    · exact prime_49551137039821
  · decide

theorem prime_70602790580265365925751 : Nat.Prime 70602790580265365925751 := by
  apply certify 76 70602790580265365925751 6 [2, 3, 3, 3, 5, 5, 5, 13, 219409, 1886347, 1944011]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_219409
    · exact prime_1886347
    · exact prime_1944011
  · decide

theorem prime_71143855871602430402653 : Nat.Prime 71143855871602430402653 := by
  apply certify 76 71143855871602430402653 2 [2, 2, 3, 23, 24113, 3385633, 3157455163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_24113
    · exact prime_3385633
    · exact prime_3157455163
  · decide

theorem prime_79422288445199643606631 : Nat.Prime 79422288445199643606631 := by
  apply certify 77 79422288445199643606631 3 [2, 3, 3, 5, 11, 19, 71, 2663, 6871, 3250155481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_19
    · exact prime_71
    · exact prime_2663
    · exact prime_6871
    · exact prime_3250155481
  · decide

theorem prime_82309483546055362893577 : Nat.Prime 82309483546055362893577 := by
  apply certify 77 82309483546055362893577 10 [2, 2, 2, 3, 7, 5897, 83082482967585781]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_5897
    · exact prime_83082482967585781
  · decide

theorem prime_83106424054567389985973 : Nat.Prime 83106424054567389985973 := by
  apply certify 77 83106424054567389985973 2 [2, 2, 83, 1607, 155768857735673353]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_83
    · exact prime_1607
    · exact prime_155768857735673353
  · decide

theorem prime_83472038299177306000951 : Nat.Prime 83472038299177306000951 := by
  apply certify 77 83472038299177306000951 6 [2, 3, 5, 5, 7, 13, 13, 17, 527393, 52466456351]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_17
    · exact prime_527393
    · exact prime_52466456351
  · decide

theorem prime_90164922135456674512711 : Nat.Prime 90164922135456674512711 := by
  apply certify 77 90164922135456674512711 3 [2, 3, 3, 5, 11, 37, 139, 300129989, 59003327]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_37
    · exact prime_139
    · exact prime_300129989
    · exact prime_59003327
  · decide

theorem prime_97917656173188777388669 : Nat.Prime 97917656173188777388669 := by
  apply certify 77 97917656173188777388669 2 [2, 2, 3, 557, 71551, 204742904656727]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_557
    · exact prime_71551
    · exact prime_204742904656727
  · decide

theorem prime_98504514947902553127751 : Nat.Prime 98504514947902553127751 := by
  apply certify 77 98504514947902553127751 3 [2, 3, 5, 5, 5, 7, 23, 43, 787, 298153, 80851229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_43
    · exact prime_787
    · exact prime_298153
    · exact prime_80851229
  · decide

theorem prime_103102399877902167018151 : Nat.Prime 103102399877902167018151 := by
  apply certify 77 103102399877902167018151 12 [2, 3, 3, 5, 5, 7, 7, 19, 978277, 251561824861]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_978277
    · exact prime_251561824861
  · decide

theorem prime_103390648344683768844007 : Nat.Prime 103390648344683768844007 := by
  apply certify 77 103390648344683768844007 6 [2, 3, 7, 11, 59, 3793038680192375407]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_59
    · exact prime_3793038680192375407
  · decide

theorem prime_105850632934392019563751 : Nat.Prime 105850632934392019563751 := by
  apply certify 77 105850632934392019563751 6 [2, 3, 5, 5, 5, 5, 7, 7, 53, 3931, 2764949464631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_53
    · exact prime_3931
    · exact prime_2764949464631
  · decide

theorem prime_114491633641986715063099 : Nat.Prime 114491633641986715063099 := by
  apply certify 77 114491633641986715063099 3 [2, 3, 68586797, 278215921649339]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_68586797
    · exact prime_278215921649339
  · decide

theorem prime_114835809079484521549351 : Nat.Prime 114835809079484521549351 := by
  apply certify 77 114835809079484521549351 6 [2, 3, 5, 5, 19, 109, 313, 92769517, 12730819]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_19
    · exact prime_109
    · exact prime_313
    · exact prime_92769517
    · exact prime_12730819
  · decide

theorem prime_122088050523778955832533 : Nat.Prime 122088050523778955832533 := by
  apply certify 77 122088050523778955832533 2 [2, 2, 97, 314659924030358133589]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_97
    · exact prime_314659924030358133589
  · decide

theorem prime_123236964368390780331271 : Nat.Prime 123236964368390780331271 := by
  apply certify 77 123236964368390780331271 6 [2, 3, 5, 7, 11, 23, 79, 75211, 390384640091]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_79
    · exact prime_75211
    · exact prime_390384640091
  · decide

theorem prime_134825789767662744940571 : Nat.Prime 134825789767662744940571 := by
  apply certify 77 134825789767662744940571 6 [2, 5, 13482578976766274494057]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13482578976766274494057
  · decide

theorem prime_137984366260758046225351 : Nat.Prime 137984366260758046225351 := by
  apply certify 77 137984366260758046225351 6 [2, 3, 5, 5, 7, 7, 11, 10298623, 165718387477]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_10298623
    · exact prime_165718387477
  · decide

theorem prime_141394685228226042949351 : Nat.Prime 141394685228226042949351 := by
  apply certify 77 141394685228226042949351 3 [2, 3, 3, 5, 5, 7, 7, 7, 317621, 2884146010481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_317621
    · exact prime_2884146010481
  · decide

theorem prime_147628462903808056948471 : Nat.Prime 147628462903808056948471 := by
  apply certify 77 147628462903808056948471 3 [2, 3, 5, 7, 7, 11, 59, 154741950361946749]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_59
    · exact prime_154741950361946749
  · decide

theorem prime_148701034320511308508559 : Nat.Prime 148701034320511308508559 := by
  apply certify 77 148701034320511308508559 7 [2, 7, 13691, 93568781, 8291246207]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13691
    · exact prime_93568781
    · exact prime_8291246207
  · decide

theorem prime_153440966527875925246099 : Nat.Prime 153440966527875925246099 := by
  apply certify 78 153440966527875925246099 2 [2, 3, 3, 42973817, 198364928589833]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_42973817
    · exact prime_198364928589833
  · decide

theorem prime_157245893734345063687891 : Nat.Prime 157245893734345063687891 := by
  apply certify 78 157245893734345063687891 3 [2, 3, 3, 5, 31, 31, 10349981, 175660398481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_31
    · exact prime_31
    · exact prime_10349981
    · exact prime_175660398481
  · decide

theorem prime_161673249823389815430151 : Nat.Prime 161673249823389815430151 := by
  apply certify 78 161673249823389815430151 6 [2, 3, 3, 5, 5, 7, 11, 11, 19, 19, 1583, 3499, 212133953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_19
    · exact prime_19
    · exact prime_1583
    · exact prime_3499
    · exact prime_212133953
  · decide

theorem prime_168528214962758087383591 : Nat.Prime 168528214962758087383591 := by
  apply certify 78 168528214962758087383591 6 [2, 3, 3, 5, 7, 7, 47, 813085419803918017]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_47
    · exact prime_813085419803918017
  · decide

theorem prime_169976147264382703714471 : Nat.Prime 169976147264382703714471 := by
  apply certify 78 169976147264382703714471 3 [2, 3, 3, 5, 7, 11, 13, 23, 82032048755294321]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_23
    · exact prime_82032048755294321
  · decide

theorem prime_171819024163969493854687 : Nat.Prime 171819024163969493854687 := by
  apply certify 78 171819024163969493854687 6 [2, 3, 11, 13, 431, 1889, 245965803876613]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_431
    · exact prime_1889
    · exact prime_245965803876613
  · decide

theorem prime_172316557996807699857493 : Nat.Prime 172316557996807699857493 := by
  apply certify 78 172316557996807699857493 5 [2, 2, 3, 3, 11, 1789, 40407001, 6019561643]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_1789
    · exact prime_40407001
    · exact prime_6019561643
  · decide

theorem prime_172564161030937816424551 : Nat.Prime 172564161030937816424551 := by
  apply certify 78 172564161030937816424551 7 [2, 3, 3, 5, 5, 7, 19, 269, 46819, 228934917073]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_269
    · exact prime_46819
    · exact prime_228934917073
  · decide

theorem prime_174588030634111672419991 : Nat.Prime 174588030634111672419991 := by
  apply certify 78 174588030634111672419991 6 [2, 3, 3, 3, 5, 17, 19, 109, 18366300328965691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_19
    · exact prime_109
    · exact prime_18366300328965691
  · decide

theorem prime_175231039654191217514437 : Nat.Prime 175231039654191217514437 := by
  apply certify 78 175231039654191217514437 5 [2, 2, 3, 3, 3, 773, 2098977524486023879]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_773
    · exact prime_2098977524486023879
  · decide

theorem prime_198717515955281566858231 : Nat.Prime 198717515955281566858231 := by
  apply certify 78 198717515955281566858231 15 [2, 3, 3, 3, 5, 7, 11, 41, 917978329, 253960033]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_41
    · exact prime_917978329
    · exact prime_253960033
  · decide

theorem prime_203616438722110836527933 : Nat.Prime 203616438722110836527933 := by
  apply certify 78 203616438722110836527933 2 [2, 2, 4337, 44658359, 262821363001]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_4337
    · exact prime_44658359
    · exact prime_262821363001
  · decide

theorem prime_205505877151657489535543 : Nat.Prime 205505877151657489535543 := by
  apply certify 78 205505877151657489535543 5 [2, 643, 1163, 137405324856786619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_643
    · exact prime_1163
    · exact prime_137405324856786619
  · decide

theorem prime_208738114580703917124731 : Nat.Prime 208738114580703917124731 := by
  apply certify 78 208738114580703917124731 6 [2, 5, 20873811458070391712473]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_20873811458070391712473
  · decide

theorem prime_210213484940080592891477 : Nat.Prime 210213484940080592891477 := by
  apply certify 78 210213484940080592891477 2 [2, 2, 43, 73, 1114709, 15019233093419]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_43
    · exact prime_73
    · exact prime_1114709
    · exact prime_15019233093419
  · decide

theorem prime_244075044648820302045119 : Nat.Prime 244075044648820302045119 := by
  apply certify 78 244075044648820302045119 29 [2, 65393737, 1866195876287207]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_65393737
    · exact prime_1866195876287207
  · decide

theorem prime_259422526745713351874963 : Nat.Prime 259422526745713351874963 := by
  apply certify 78 259422526745713351874963 2 [2, 31121, 4167965790715487161]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31121
    · exact prime_4167965790715487161
  · decide

theorem prime_260624993428628820541897 : Nat.Prime 260624993428628820541897 := by
  apply certify 78 260624993428628820541897 11 [2, 2, 2, 3, 193, 56266190291154754003]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_193
    · exact prime_56266190291154754003
  · decide

theorem prime_313455908422287893768941 : Nat.Prime 313455908422287893768941 := by
  apply certify 79 313455908422287893768941 2 [2, 2, 3, 3, 5, 7, 47, 61, 86771723227722107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_47
    · exact prime_61
    · exact prime_86771723227722107
  · decide

theorem prime_321356315748918869827591 : Nat.Prime 321356315748918869827591 := by
  apply certify 79 321356315748918869827591 12 [2, 3, 5, 7, 13, 43, 6829, 400865447873689]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_43
    · exact prime_6829
    · exact prime_400865447873689
  · decide

theorem prime_323246518451167242331877 : Nat.Prime 323246518451167242331877 := by
  apply certify 79 323246518451167242331877 2 [2, 2, 7, 79, 2477, 58996021709157749]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_79
    · exact prime_2477
    · exact prime_58996021709157749
  · decide

theorem prime_327125060306620841553751 : Nat.Prime 327125060306620841553751 := by
  apply certify 79 327125060306620841553751 3 [2, 3, 3, 5, 5, 5, 5, 7, 11, 173, 2713, 804590075299]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_173
    · exact prime_2713
    · exact prime_804590075299
  · decide

theorem prime_342910981589672242053511 : Nat.Prime 342910981589672242053511 := by
  apply certify 79 342910981589672242053511 3 [2, 3, 5, 7, 17, 19, 103307, 48936153123371]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_19
    · exact prime_103307
    · exact prime_48936153123371
  · decide

theorem prime_364051938050083034661649 : Nat.Prime 364051938050083034661649 := by
  apply certify 79 364051938050083034661649 7 [2, 2, 2, 2, 3, 3229, 2348843411595972919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3229
    · exact prime_2348843411595972919
  · decide

theorem prime_380555181556606344191441 : Nat.Prime 380555181556606344191441 := by
  apply certify 79 380555181556606344191441 3 [2, 2, 2, 2, 5, 139, 91141, 375490594457807]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_139
    · exact prime_91141
    · exact prime_375490594457807
  · decide

theorem prime_396349460637004640765873 : Nat.Prime 396349460637004640765873 := by
  apply certify 79 396349460637004640765873 5 [2, 2, 2, 2, 59, 233, 373430977, 4825474393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_59
    · exact prime_233
    · exact prime_373430977
    · exact prime_4825474393
  · decide

theorem prime_417002794592732067789733 : Nat.Prime 417002794592732067789733 := by
  apply certify 79 417002794592732067789733 2 [2, 2, 3, 13, 19, 859, 3347, 48934132091381]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_19
    · exact prime_859
    · exact prime_3347
    · exact prime_48934132091381
  · decide

theorem prime_428827437840248970266591 : Nat.Prime 428827437840248970266591 := by
  apply certify 79 428827437840248970266591 21 [2, 5, 7, 7, 7, 7, 11, 11, 17, 8682726344177387]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_17
    · exact prime_8682726344177387
  · decide

theorem prime_446060039546603812141351 : Nat.Prime 446060039546603812141351 := by
  apply certify 79 446060039546603812141351 6 [2, 3, 3, 3, 3, 5, 5, 7, 7, 11, 37, 83, 66537995558143]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_37
    · exact prime_83
    · exact prime_66537995558143
  · decide

theorem prime_479156361955602647809351 : Nat.Prime 479156361955602647809351 := by
  apply certify 79 479156361955602647809351 3 [2, 3, 5, 5, 11, 13, 1504297, 14849655309199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_1504297
    · exact prime_14849655309199
  · decide

theorem prime_497532604914797156334631 : Nat.Prime 497532604914797156334631 := by
  apply certify 79 497532604914797156334631 6 [2, 3, 3, 5, 7, 11, 13, 17, 1546757, 210026429003]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_17
    · exact prime_1546757
    · exact prime_210026429003
  · decide

theorem prime_501599445912479741952473 : Nat.Prime 501599445912479741952473 := by
  apply certify 79 501599445912479741952473 3 [2, 2, 2, 62699930739059967744059]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_62699930739059967744059
  · decide

theorem prime_513496126089028368175657 : Nat.Prime 513496126089028368175657 := by
  apply certify 79 513496126089028368175657 5 [2, 2, 2, 3, 13, 2239, 16823, 56531, 772926809]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_2239
    · exact prime_16823
    · exact prime_56531
    · exact prime_772926809
  · decide

theorem prime_535996320855369513294871 : Nat.Prime 535996320855369513294871 := by
  apply certify 79 535996320855369513294871 6 [2, 3, 3, 3, 5, 11, 13, 173, 80244616141460479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_173
    · exact prime_80244616141460479
  · decide

theorem prime_561118712864914006297111 : Nat.Prime 561118712864914006297111 := by
  apply certify 79 561118712864914006297111 6 [2, 3, 3, 5, 7, 11, 17, 1279, 4112431, 905531219]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_1279
    · exact prime_4112431
    · exact prime_905531219
  · decide

theorem prime_562150818365880649810283 : Nat.Prime 562150818365880649810283 := by
  apply certify 79 562150818365880649810283 5 [2, 7, 40153629883277189272163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_40153629883277189272163
  · decide

theorem prime_567085936653680845728391 : Nat.Prime 567085936653680845728391 := by
  apply certify 79 567085936653680845728391 6 [2, 3, 5, 7, 17, 19, 37, 373, 605782194667633]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_19
    · exact prime_37
    · exact prime_373
    · exact prime_605782194667633
  · decide

theorem prime_606973520958284851096951 : Nat.Prime 606973520958284851096951 := by
  apply certify 80 606973520958284851096951 3 [2, 3, 3, 3, 3, 5, 5, 7, 47, 721499, 631368762289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_47
    · exact prime_721499
    · exact prime_631368762289
  · decide

theorem prime_628766672397578627573431 : Nat.Prime 628766672397578627573431 := by
  apply certify 80 628766672397578627573431 7 [2, 3, 3, 3, 5, 7, 11, 11, 226817, 146297, 82857403]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_226817
    · exact prime_146297
    · exact prime_82857403
  · decide

theorem prime_633572335947429457777997 : Nat.Prime 633572335947429457777997 := by
  apply certify 80 633572335947429457777997 5 [2, 2, 7, 19, 31, 3083, 126142561, 98784251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_31
    · exact prime_3083
    · exact prime_126142561
    · exact prime_98784251
  · decide

theorem prime_643257947839800184153421 : Nat.Prime 643257947839800184153421 := by
  apply certify 80 643257947839800184153421 2 [2, 2, 5, 32162897391990009207671]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_32162897391990009207671
  · decide

theorem prime_648947830165981663663967 : Nat.Prime 648947830165981663663967 := by
  apply certify 80 648947830165981663663967 5 [2, 2437, 2190077, 12659, 4802479013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2437
    · exact prime_2190077
    · exact prime_12659
    · exact prime_4802479013
  · decide

theorem prime_669820707389255116880431 : Nat.Prime 669820707389255116880431 := by
  apply certify 80 669820707389255116880431 11 [2, 3, 3, 3, 5, 7, 53, 6686839446832935179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_53
    · exact prime_6686839446832935179
  · decide

theorem prime_735210323775732316083977 : Nat.Prime 735210323775732316083977 := by
  apply certify 80 735210323775732316083977 3 [2, 2, 2, 19, 349, 13859341045387805687]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_349
    · exact prime_13859341045387805687
  · decide

theorem prime_842349073662174806274479 : Nat.Prime 842349073662174806274479 := by
  apply certify 80 842349073662174806274479 7 [2, 17, 6580237, 3765057817031491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_6580237
    · exact prime_3765057817031491
  · decide

theorem prime_926816822456832550537351 : Nat.Prime 926816822456832550537351 := by
  apply certify 80 926816822456832550537351 3 [2, 3, 5, 5, 7, 61, 14470208000887315387]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_61
    · exact prime_14470208000887315387
  · decide

theorem prime_982735162597617857001127 : Nat.Prime 982735162597617857001127 := by
  apply certify 80 982735162597617857001127 5 [2, 3, 3, 3, 7, 17, 19, 97, 82979428440856357]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_19
    · exact prime_97
    · exact prime_82979428440856357
  · decide

theorem prime_1090616151210897225938563 : Nat.Prime 1090616151210897225938563 := by
  apply certify 80 1090616151210897225938563 2 [2, 3, 3, 7, 11, 2129, 369600911216064973]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_2129
    · exact prime_369600911216064973
  · decide

theorem prime_1092100976394273104802527 : Nat.Prime 1092100976394273104802527 := by
  apply certify 80 1092100976394273104802527 5 [2, 193, 1447, 59443, 32893208665571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_193
    · exact prime_1447
    · exact prime_59443
    · exact prime_32893208665571
  · decide

theorem prime_1201651124277443872640791 : Nat.Prime 1201651124277443872640791 := by
  apply certify 80 1201651124277443872640791 3 [2, 3, 5, 7, 7, 13, 59, 150107, 7100104701553]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_59
    · exact prime_150107
    · exact prime_7100104701553
  · decide

theorem prime_1210632375614912074462951 : Nat.Prime 1210632375614912074462951 := by
  apply certify 81 1210632375614912074462951 6 [2, 3, 3, 5, 5, 13, 17, 17, 41, 1523, 30689, 373673309]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_17
    · exact prime_17
    · exact prime_41
    · exact prime_1523
    · exact prime_30689
    · exact prime_373673309
  · decide

theorem prime_1289076606004227299230267 : Nat.Prime 1289076606004227299230267 := by
  apply certify 81 1289076606004227299230267 2 [2, 3, 3, 3, 3, 23, 37, 109, 2856703961, 30029107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_23
    · exact prime_37
    · exact prime_109
    · exact prime_2856703961
    · exact prime_30029107
  · decide

theorem prime_1314564885692323246513351 : Nat.Prime 1314564885692323246513351 := by
  apply certify 81 1314564885692323246513351 3 [2, 3, 3, 3, 3, 5, 5, 7, 7, 13, 19, 9397, 2853939379177]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_9397
    · exact prime_2853939379177
  · decide

theorem prime_1317015763861691681556577 : Nat.Prime 1317015763861691681556577 := by
  apply certify 81 1317015763861691681556577 5 [2, 2, 2, 2, 2, 3, 411013, 425071, 78524052547]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_411013
    · exact prime_425071
    · exact prime_78524052547
  · decide

theorem prime_1362445891630053412393777 : Nat.Prime 1362445891630053412393777 := by
  apply certify 81 1362445891630053412393777 5 [2, 2, 2, 2, 3, 8107877, 30869, 113409207049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_8107877
    · exact prime_30869
    · exact prime_113409207049
  · decide

theorem prime_1376867024067757997646959 : Nat.Prime 1376867024067757997646959 := by
  apply certify 81 1376867024067757997646959 19 [2, 30745651, 22391248506459629]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_30745651
    · exact prime_22391248506459629
  · decide

theorem prime_1387161457746103592408113 : Nat.Prime 1387161457746103592408113 := by
  apply certify 81 1387161457746103592408113 5 [2, 2, 2, 2, 3, 188519, 153295938533395351]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_188519
    · exact prime_153295938533395351
  · decide

theorem prime_1426890419070789226746151 : Nat.Prime 1426890419070789226746151 := by
  apply certify 81 1426890419070789226746151 3 [2, 3, 3, 5, 5, 7, 7, 41, 42677, 36983183168479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_41
    · exact prime_42677
    · exact prime_36983183168479
  · decide

theorem prime_1448069705955160400499367 : Nat.Prime 1448069705955160400499367 := by
  apply certify 81 1448069705955160400499367 3 [2, 3, 7, 7, 17, 260609, 1111741471416113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_260609
    · exact prime_1111741471416113
  · decide

theorem prime_1837862485484972865205351 : Nat.Prime 1837862485484972865205351 := by
  apply certify 81 1837862485484972865205351 3 [2, 3, 5, 5, 7, 7, 17, 13877, 1059939712995509]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_13877
    · exact prime_1059939712995509
  · decide

theorem prime_1859978253711519262481161 : Nat.Prime 1859978253711519262481161 := by
  apply certify 81 1859978253711519262481161 19 [2, 2, 2, 3, 5, 7, 11, 13, 23, 73, 104445917, 88297901]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_23
    · exact prime_73
    · exact prime_104445917
    · exact prime_88297901
  · decide

theorem prime_1905626852572668544336657 : Nat.Prime 1905626852572668544336657 := by
  apply certify 81 1905626852572668544336657 5 [2, 2, 2, 2, 3, 57017687, 696284986597181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_57017687
    · exact prime_696284986597181
  · decide

theorem prime_1910927543844550898216551 : Nat.Prime 1910927543844550898216551 := by
  apply certify 81 1910927543844550898216551 6 [2, 3, 5, 5, 7, 7, 11, 13, 19, 37, 37, 37, 1889130982273]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_19
    · exact prime_37
    · exact prime_37
    · exact prime_37
    · exact prime_1889130982273
  · decide

theorem prime_2015950012517406720473359 : Nat.Prime 2015950012517406720473359 := by
  apply certify 81 2015950012517406720473359 6 [2, 3, 45643261, 7361254682326513]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_45643261
    · exact prime_7361254682326513
  · decide

theorem prime_2050047968535260741532871 : Nat.Prime 2050047968535260741532871 := by
  apply certify 81 2050047968535260741532871 3 [2, 3, 3, 5, 7, 11, 19, 31, 433, 3881, 8269, 36143563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_31
    · exact prime_433
    · exact prime_3881
    · exact prime_8269
    · exact prime_36143563
  · decide

theorem prime_2133782222187481872826951 : Nat.Prime 2133782222187481872826951 := by
  apply certify 81 2133782222187481872826951 6 [2, 3, 3, 3, 5, 5, 13, 13, 223, 2341, 7331, 2443768841]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_223
    · exact prime_2341
    · exact prime_7331
    · exact prime_2443768841
  · decide

theorem prime_2172862360233349540978951 : Nat.Prime 2172862360233349540978951 := by
  apply certify 81 2172862360233349540978951 6 [2, 3, 3, 5, 5, 7, 13, 179, 296432133509778179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_179
    · exact prime_296432133509778179
  · decide

theorem prime_2222615896632468533603087 : Nat.Prime 2222615896632468533603087 := by
  apply certify 81 2222615896632468533603087 5 [2, 463, 1063, 28297, 11959, 6672443489]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_463
    · exact prime_1063
    · exact prime_28297
    · exact prime_11959
    · exact prime_6672443489
  · decide

theorem prime_2255218507938650002735351 : Nat.Prime 2255218507938650002735351 := by
  apply certify 81 2255218507938650002735351 6 [2, 3, 5, 5, 7, 7, 13, 17, 61331, 22637526323831]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_61331
    · exact prime_22637526323831
  · decide

theorem prime_2287327059914169046627793 : Nat.Prime 2287327059914169046627793 := by
  apply certify 81 2287327059914169046627793 3 [2, 2, 2, 2, 709, 201633203448005028793]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_709
    · exact prime_201633203448005028793
  · decide

theorem prime_2400947125904946234499927 : Nat.Prime 2400947125904946234499927 := by
  apply certify 81 2400947125904946234499927 5 [2, 3, 7, 7, 17, 67, 1847, 11197, 595709, 581981]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_67
    · exact prime_1847
    · exact prime_11197
    · exact prime_595709
    · exact prime_581981
  · decide

theorem prime_2980079928266022070224709 : Nat.Prime 2980079928266022070224709 := by
  apply certify 82 2980079928266022070224709 2 [2, 2, 3, 7, 521867329, 67981151591053]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_521867329
    · exact prime_67981151591053
  · decide

theorem prime_2980835685464708708941151 : Nat.Prime 2980835685464708708941151 := by
  apply certify 82 2980835685464708708941151 14 [2, 5, 5, 7, 11, 17, 1700549, 26781767506903]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_1700549
    · exact prime_26781767506903
  · decide

theorem prime_3022543676776330910702159 : Nat.Prime 3022543676776330910702159 := by
  apply certify 82 3022543676776330910702159 11 [2, 11, 4457, 30825297048323688077]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_4457
    · exact prime_30825297048323688077
  · decide

theorem prime_3044419702983171492705031 : Nat.Prime 3044419702983171492705031 := by
  apply certify 82 3044419702983171492705031 3 [2, 3, 5, 19, 71, 317, 17864999, 13283394203]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_71
    · exact prime_317
    · exact prime_17864999
    · exact prime_13283394203
  · decide

theorem prime_3054679379077100495787991 : Nat.Prime 3054679379077100495787991 := by
  apply certify 82 3054679379077100495787991 7 [2, 3, 3, 3, 5, 7, 11, 17, 19, 31, 14673946376094437]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_19
    · exact prime_31
    · exact prime_14673946376094437
  · decide

theorem prime_3190069350685762850323591 : Nat.Prime 3190069350685762850323591 := by
  apply certify 82 3190069350685762850323591 3 [2, 3, 5, 11, 13, 13, 57200454557750813167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_13
    · exact prime_57200454557750813167
  · decide

theorem prime_3237667049610927426100429 : Nat.Prime 3237667049610927426100429 := by
  apply certify 82 3237667049610927426100429 2 [2, 2, 3, 3, 43991, 18433, 3181681, 34858861]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_43991
    · exact prime_18433
    · exact prime_3181681
    · exact prime_34858861
  · decide

theorem prime_3271852524773178334308571 : Nat.Prime 3271852524773178334308571 := by
  apply certify 82 3271852524773178334308571 2 [2, 3, 5, 659, 1439, 25819, 3741497, 1190533]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_659
    · exact prime_1439
    · exact prime_25819
    · exact prime_3741497
    · exact prime_1190533
  · decide

theorem prime_3389566935945448769829319 : Nat.Prime 3389566935945448769829319 := by
  apply certify 82 3389566935945448769829319 6 [2, 3, 3, 7, 7, 7, 11, 13, 19, 14797543, 13655208647]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_19
    · exact prime_14797543
    · exact prime_13655208647
  · decide

theorem prime_3463738774530761417137399 : Nat.Prime 3463738774530761417137399 := by
  apply certify 82 3463738774530761417137399 3 [2, 3, 3, 7, 19, 709, 2040679257223195163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_709
    · exact prime_2040679257223195163
  · decide

theorem prime_3611045258446114165610407 : Nat.Prime 3611045258446114165610407 := by
  apply certify 82 3611045258446114165610407 5 [2, 3, 11, 29, 67, 109, 258338835462767993]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_29
    · exact prime_67
    · exact prime_109
    · exact prime_258338835462767993
  · decide

theorem prime_3682583196669022205906377 : Nat.Prime 3682583196669022205906377 := by
  apply certify 82 3682583196669022205906377 19 [2, 2, 2, 3, 153440966527875925246099]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_153440966527875925246099
  · decide

theorem prime_3791246026184989508740759 : Nat.Prime 3791246026184989508740759 := by
  apply certify 82 3791246026184989508740759 3 [2, 3, 7, 11, 43, 6229, 30637491664411547]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_43
    · exact prime_6229
    · exact prime_30637491664411547
  · decide

theorem prime_3926578296284755596531071 : Nat.Prime 3926578296284755596531071 := by
  apply certify 82 3926578296284755596531071 7 [2, 5, 76841629, 7926671, 644654273]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_76841629
    · exact prime_7926671
    · exact prime_644654273
  · decide

theorem prime_3934245383884293237664087 : Nat.Prime 3934245383884293237664087 := by
  apply certify 82 3934245383884293237664087 5 [2, 3, 7, 13, 17, 23, 41, 79, 1879, 328037, 9230633]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_23
    · exact prime_41
    · exact prime_79
    · exact prime_1879
    · exact prime_328037
    · exact prime_9230633
  · decide

theorem prime_4013829253501123152511729 : Nat.Prime 4013829253501123152511729 := by
  apply certify 82 4013829253501123152511729 7 [2, 2, 2, 2, 3, 3, 10665563, 2613440496336149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_10665563
    · exact prime_2613440496336149
  · decide

theorem prime_4142357348697093521102251 : Nat.Prime 4142357348697093521102251 := by
  apply certify 82 4142357348697093521102251 2 [2, 3, 5, 5, 5, 11, 13, 13, 13, 29, 263, 564089, 53120503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_13
    · exact prime_13
    · exact prime_29
    · exact prime_263
    · exact prime_564089
    · exact prime_53120503
  · decide

theorem prime_4579665345679468602523961 : Nat.Prime 4579665345679468602523961 := by
  apply certify 82 4579665345679468602523961 3 [2, 2, 2, 5, 114491633641986715063099]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_114491633641986715063099
  · decide

theorem prime_4637639589558215784268511 : Nat.Prime 4637639589558215784268511 := by
  apply certify 82 4637639589558215784268511 13 [2, 5, 224309, 2067522742983213239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_224309
    · exact prime_2067522742983213239
  · decide

theorem prime_4723634989997829042323863 : Nat.Prime 4723634989997829042323863 := by
  apply certify 82 4723634989997829042323863 3 [2, 3, 13, 173, 9419, 221672021, 167656327]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_173
    · exact prime_9419
    · exact prime_221672021
    · exact prime_167656327
  · decide

theorem prime_4874131639092281765232727 : Nat.Prime 4874131639092281765232727 := by
  apply certify 83 4874131639092281765232727 3 [2, 3, 3, 7, 11, 19, 23, 236737, 287669, 118166231]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_23
    · exact prime_236737
    · exact prime_287669
    · exact prime_118166231
  · decide

theorem prime_4893716051283631744507733 : Nat.Prime 4893716051283631744507733 := by
  apply certify 83 4893716051283631744507733 2 [2, 2, 19, 64391000674784628217207]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_64391000674784628217207
  · decide

theorem prime_4964425295022913939608287 : Nat.Prime 4964425295022913939608287 := by
  apply certify 83 4964425295022913939608287 5 [2, 1279, 84699971, 22913170038427]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_1279
    · exact prime_84699971
    · exact prime_22913170038427
  · decide

theorem prime_5123607514494899985969751 : Nat.Prime 5123607514494899985969751 := by
  apply certify 83 5123607514494899985969751 7 [2, 3, 3, 3, 5, 5, 5, 7, 298602487, 363145461253]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_298602487
    · exact prime_363145461253
  · decide

theorem prime_5158638476320890334046803 : Nat.Prime 5158638476320890334046803 := by
  apply certify 83 5158638476320890334046803 3 [2, 3, 36739, 6792234497, 3445433249]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_36739
    · exact prime_6792234497
    · exact prime_3445433249
  · decide

theorem prime_5240835764961043425286813 : Nat.Prime 5240835764961043425286813 := by
  apply certify 83 5240835764961043425286813 5 [2, 2, 3, 11, 9811, 411193, 9841643527717]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_9811
    · exact prime_411193
    · exact prime_9841643527717
  · decide

theorem prime_5565296555469396619157059 : Nat.Prime 5565296555469396619157059 := by
  apply certify 83 5565296555469396619157059 3 [2, 3, 79, 97, 121042597665609565861]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_97
    · exact prime_121042597665609565861
  · decide

theorem prime_5592851935426315833096521 : Nat.Prime 5592851935426315833096521 := by
  apply certify 83 5592851935426315833096521 3 [2, 2, 2, 5, 739, 52901, 3576555845171867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_739
    · exact prime_52901
    · exact prime_3576555845171867
  · decide

theorem prime_5764021061937638773483853 : Nat.Prime 5764021061937638773483853 := by
  apply certify 83 5764021061937638773483853 2 [2, 2, 14407, 100021188691914325909]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_14407
    · exact prime_100021188691914325909
  · decide

theorem prime_5869295610698821353499063 : Nat.Prime 5869295610698821353499063 := by
  apply certify 83 5869295610698821353499063 7 [2, 3, 3, 3, 3, 3, 7, 11, 1019, 338159, 455159754601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_1019
    · exact prime_338159
    · exact prime_455159754601
  · decide

theorem prime_5893037127689952859379671 : Nat.Prime 5893037127689952859379671 := by
  apply certify 83 5893037127689952859379671 6 [2, 3, 5, 7, 7, 13, 19, 56687, 290803, 984560783]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_56687
    · exact prime_290803
    · exact prime_984560783
  · decide

theorem prime_5932949351565631474780471 : Nat.Prime 5932949351565631474780471 := by
  apply certify 83 5932949351565631474780471 14 [2, 3, 3, 3, 3, 5, 7, 11, 19, 1279, 34283, 114180497957]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_1279
    · exact prime_34283
    · exact prime_114180497957
  · decide

theorem prime_5939861786146525676433751 : Nat.Prime 5939861786146525676433751 := by
  apply certify 83 5939861786146525676433751 3 [2, 3, 3, 5, 5, 5, 5, 7, 7, 43, 113, 2217587873225513]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_43
    · exact prime_113
    · exact prime_2217587873225513
  · decide

theorem prime_6129843538625965999261871 : Nat.Prime 6129843538625965999261871 := by
  apply certify 83 6129843538625965999261871 7 [2, 5, 59, 2521, 24415207, 168796765919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_59
    · exact prime_2521
    · exact prime_24415207
    · exact prime_168796765919
  · decide

theorem prime_6786159659197853476983751 : Nat.Prime 6786159659197853476983751 := by
  apply certify 83 6786159659197853476983751 3 [2, 3, 3, 5, 5, 5, 5, 29, 20800489376851658167]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_29
    · exact prime_20800489376851658167
  · decide

theorem prime_7073219286683336300664151 : Nat.Prime 7073219286683336300664151 := by
  apply certify 83 7073219286683336300664151 7 [2, 3, 3, 5, 5, 7, 11, 11, 13, 19, 11071, 2500621, 2713873]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_13
    · exact prime_19
    · exact prime_11071
    · exact prime_2500621
    · exact prime_2713873
  · decide

theorem prime_7105403109837218073167837 : Nat.Prime 7105403109837218073167837 := by
  apply certify 83 7105403109837218073167837 2 [2, 2, 71, 991, 39937, 632151669015887]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_71
    · exact prime_991
    · exact prime_39937
    · exact prime_632151669015887
  · decide

theorem prime_7170650806162758032693431 : Nat.Prime 7170650806162758032693431 := by
  apply certify 83 7170650806162758032693431 3 [2, 3, 3, 5, 17, 41, 157, 887, 820842839655149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_41
    · exact prime_157
    · exact prime_887
    · exact prime_820842839655149
  · decide

theorem prime_7194199330676826381475241 : Nat.Prime 7194199330676826381475241 := by
  apply certify 83 7194199330676826381475241 3 [2, 2, 2, 5, 7, 7, 31657, 97459907, 1189681331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_31657
    · exact prime_97459907
    · exact prime_1189681331
  · decide

theorem prime_7348705721997269843804797 : Nat.Prime 7348705721997269843804797 := by
  apply certify 83 7348705721997269843804797 5 [2, 2, 3, 3, 421, 33347, 14540170204794953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_421
    · exact prime_33347
    · exact prime_14540170204794953
  · decide

theorem prime_8192803544650392109191751 : Nat.Prime 8192803544650392109191751 := by
  apply certify 83 8192803544650392109191751 3 [2, 3, 5, 5, 5, 7, 7, 11, 13, 29, 31, 6216437, 278957429]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_29
    · exact prime_31
    · exact prime_6216437
    · exact prime_278957429
  · decide

theorem prime_8309869438054525894441351 : Nat.Prime 8309869438054525894441351 := by
  apply certify 83 8309869438054525894441351 3 [2, 3, 3, 3, 5, 5, 7, 11, 79941023935108474213]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_79941023935108474213
  · decide

theorem prime_8888654905267646352520951 : Nat.Prime 8888654905267646352520951 := by
  apply certify 83 8888654905267646352520951 3 [2, 3, 5, 5, 7, 13, 661, 2137, 460996270977679]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_661
    · exact prime_2137
    · exact prime_460996270977679
  · decide

theorem prime_8945026968719752650876151 : Nat.Prime 8945026968719752650876151 := by
  apply certify 83 8945026968719752650876151 7 [2, 3, 3, 5, 5, 7, 7, 53, 1954531, 38653, 101314457]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_53
    · exact prime_1954531
    · exact prime_38653
    · exact prime_101314457
  · decide

theorem prime_8991259665182983838424727 : Nat.Prime 8991259665182983838424727 := by
  apply certify 83 8991259665182983838424727 10 [2, 3, 3, 3, 7, 47, 431, 5231, 224475471369001]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_47
    · exact prime_431
    · exact prime_5231
    · exact prime_224475471369001
  · decide

theorem prime_9054463982344467135711751 : Nat.Prime 9054463982344467135711751 := by
  apply certify 83 9054463982344467135711751 15 [2, 3, 3, 3, 5, 5, 5, 19, 70600109024128398719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_19
    · exact prime_70600109024128398719
  · decide

theorem prime_9593073488723933249899097 : Nat.Prime 9593073488723933249899097 := by
  apply certify 83 9593073488723933249899097 3 [2, 2, 2, 54812557519, 21876997541573]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_54812557519
    · exact prime_21876997541573
  · decide

theorem prime_9717801564436138131705899 : Nat.Prime 9717801564436138131705899 := by
  apply certify 84 9717801564436138131705899 2 [2, 127, 5023, 7616775090047308469]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_127
    · exact prime_5023
    · exact prime_7616775090047308469
  · decide

theorem prime_9785245381491936387868663 : Nat.Prime 9785245381491936387868663 := by
  apply certify 84 9785245381491936387868663 6 [2, 3, 7, 41, 67, 456727, 185697939454219]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_41
    · exact prime_67
    · exact prime_456727
    · exact prime_185697939454219
  · decide

theorem prime_10466796478782397811104279 : Nat.Prime 10466796478782397811104279 := by
  apply certify 84 10466796478782397811104279 3 [2, 3, 3, 7, 11, 11, 31, 71, 241, 1493, 4589869, 188869]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_31
    · exact prime_71
    · exact prime_241
    · exact prime_1493
    · exact prime_4589869
    · exact prime_188869
  · decide

theorem prime_10583122580442056263824871 : Nat.Prime 10583122580442056263824871 := by
  apply certify 84 10583122580442056263824871 7 [2, 3, 5, 7, 7, 19, 378915953470893528959]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_378915953470893528959
  · decide

theorem prime_10791485580231446066076673 : Nat.Prime 10791485580231446066076673 := by
  apply certify 84 10791485580231446066076673 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 13, 601, 13624741122920969]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact prime_11
    · exact prime_13
    · exact prime_601
    · exact prime_13624741122920969
  · decide

theorem prime_11239059917761630337291897 : Nat.Prime 11239059917761630337291897 := by
  apply certify 84 11239059917761630337291897 6 [2, 2, 2, 13, 23, 31, 43, 523, 997, 2957, 2286075083]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_23
    · exact prime_31
    · exact prime_43
    · exact prime_523
    · exact prime_997
    · exact prime_2957
    · exact prime_2286075083
  · decide

theorem prime_11443348486399325325907351 : Nat.Prime 11443348486399325325907351 := by
  apply certify 84 11443348486399325325907351 3 [2, 3, 5, 5, 7, 7, 13, 83, 1748653, 825164817523]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_83
    · exact prime_1748653
    · exact prime_825164817523
  · decide

theorem prime_11480795213282642253544567 : Nat.Prime 11480795213282642253544567 := by
  apply certify 84 11480795213282642253544567 10 [2, 3, 7, 19, 29, 359, 24683, 55985903251709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_29
    · exact prime_359
    · exact prime_24683
    · exact prime_55985903251709
  · decide

theorem prime_12102391900160321894608951 : Nat.Prime 12102391900160321894608951 := by
  apply certify 84 12102391900160321894608951 7 [2, 3, 3, 5, 5, 7, 17, 226001716156121790749]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_226001716156121790749
  · decide

theorem prime_12301194058294942255777687 : Nat.Prime 12301194058294942255777687 := by
  apply certify 84 12301194058294942255777687 6 [2, 3, 3, 7, 13, 67, 1693, 66206649703128287]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_67
    · exact prime_1693
    · exact prime_66206649703128287
  · decide

theorem prime_12908209677708652606586071 : Nat.Prime 12908209677708652606586071 := by
  apply certify 84 12908209677708652606586071 7 [2, 3, 3, 3, 3, 5, 7, 23, 31, 89, 367, 1499, 65213231141]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_31
    · exact prime_89
    · exact prime_367
    · exact prime_1499
    · exact prime_65213231141
  · decide

theorem prime_13147168610220882227384213 : Nat.Prime 13147168610220882227384213 := by
  apply certify 84 13147168610220882227384213 2 [2, 2, 7, 13, 23, 131143, 11974514074422047]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_131143
    · exact prime_11974514074422047
  · decide

theorem prime_13434267902222360510984551 : Nat.Prime 13434267902222360510984551 := by
  apply certify 84 13434267902222360510984551 6 [2, 3, 5, 5, 13, 13, 19, 47, 389, 2346431, 650170399]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_19
    · exact prime_47
    · exact prime_389
    · exact prime_2346431
    · exact prime_650170399
  · decide

theorem prime_13491528365009932970946151 : Nat.Prime 13491528365009932970946151 := by
  apply certify 84 13491528365009932970946151 6 [2, 3, 5, 5, 7, 7, 7, 53, 30319, 1170787, 139382143]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_53
    · exact prime_30319
    · exact prime_1170787
    · exact prime_139382143
  · decide

theorem prime_13669779064526800018870951 : Nat.Prime 13669779064526800018870951 := by
  apply certify 84 13669779064526800018870951 3 [2, 3, 3, 5, 5, 13, 47, 12517, 66037, 60147860489]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_47
    · exact prime_12517
    · exact prime_66037
    · exact prime_60147860489
  · decide

theorem prime_13903647199701015448135151 : Nat.Prime 13903647199701015448135151 := by
  apply certify 84 13903647199701015448135151 11 [2, 5, 5, 7, 7, 23, 79, 3123257039457507991]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_23
    · exact prime_79
    · exact prime_3123257039457507991
  · decide

theorem prime_13908897645223872119991751 : Nat.Prime 13908897645223872119991751 := by
  apply certify 84 13908897645223872119991751 14 [2, 3, 3, 5, 5, 5, 7, 23, 193, 198942242035405831]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_193
    · exact prime_198942242035405831
  · decide

theorem prime_14233355059288402503094639 : Nat.Prime 14233355059288402503094639 := by
  apply certify 84 14233355059288402503094639 15 [2, 3, 839, 383287507, 7376823763801]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_839
    · exact prime_383287507
    · exact prime_7376823763801
  · decide

theorem prime_14300729999628108868322041 : Nat.Prime 14300729999628108868322041 := by
  apply certify 84 14300729999628108868322041 7 [2, 2, 2, 3, 5, 11, 193, 56134126234998072179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_193
    · exact prime_56134126234998072179
  · decide

theorem prime_14679363706492649196262231 : Nat.Prime 14679363706492649196262231 := by
  apply certify 84 14679363706492649196262231 7 [2, 3, 3, 3, 5, 7, 11, 11, 13, 17, 290447593731138127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_13
    · exact prime_17
    · exact prime_290447593731138127
  · decide

theorem prime_14833522484664348270388201 : Nat.Prime 14833522484664348270388201 := by
  apply certify 84 14833522484664348270388201 7 [2, 2, 2, 3, 5, 5, 631, 900569, 43505753147273]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_631
    · exact prime_900569
    · exact prime_43505753147273
  · decide

theorem prime_15724791186819770019457351 : Nat.Prime 15724791186819770019457351 := by
  apply certify 84 15724791186819770019457351 3 [2, 3, 3, 3, 5, 5, 11, 13, 81454499802226210927]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_81454499802226210927
  · decide

theorem prime_16049610713149797935414551 : Nat.Prime 16049610713149797935414551 := by
  apply certify 84 16049610713149797935414551 3 [2, 3, 5, 5, 7, 1997, 73433, 10141, 31249, 328919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_1997
    · exact prime_73433
    · exact prime_10141
    · exact prime_31249
    · exact prime_328919
  · decide

theorem prime_16077555267997347926817751 : Nat.Prime 16077555267997347926817751 := by
  apply certify 84 16077555267997347926817751 3 [2, 3, 3, 3, 3, 5, 5, 5, 7, 7, 17784643, 911074207213]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_17784643
    · exact prime_911074207213
  · decide

theorem prime_17270486553782706115666537 : Nat.Prime 17270486553782706115666537 := by
  apply certify 84 17270486553782706115666537 13 [2, 2, 2, 3, 3, 3, 7, 107, 112339, 950251251929761]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_107
    · exact prime_112339
    · exact prime_950251251929761
  · decide

theorem prime_17390809591800399766576951 : Nat.Prime 17390809591800399766576951 := by
  apply certify 84 17390809591800399766576951 6 [2, 3, 5, 5, 7, 7, 11, 11, 19554516885141282697]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_19554516885141282697
  · decide

theorem prime_19479767957028794256457351 : Nat.Prime 19479767957028794256457351 := by
  apply certify 85 19479767957028794256457351 7 [2, 3, 5, 5, 7, 37, 53, 148988947, 63498407821]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_37
    · exact prime_53
    · exact prime_148988947
    · exact prime_63498407821
  · decide

theorem prime_20672921816426586829549351 : Nat.Prime 20672921816426586829549351 := by
  apply certify 85 20672921816426586829549351 7 [2, 3, 5, 5, 7, 7, 11, 2647, 8140651, 11866120663]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_2647
    · exact prime_8140651
    · exact prime_11866120663
  · decide

theorem prime_21216185468374276584518807 : Nat.Prime 21216185468374276584518807 := by
  apply certify 85 21216185468374276584518807 5 [2, 59925288457, 177021971980979]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_59925288457
    · exact prime_177021971980979
  · decide

theorem prime_21455986132138255741578151 : Nat.Prime 21455986132138255741578151 := by
  apply certify 85 21455986132138255741578151 11 [2, 3, 3, 3, 3, 5, 5, 7, 11, 11, 11, 2657, 444487, 481467241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_11
    · exact prime_2657
    · exact prime_444487
    · exact prime_481467241
  · decide

theorem prime_21503565082844440808300551 : Nat.Prime 21503565082844440808300551 := by
  apply certify 85 21503565082844440808300551 3 [2, 3, 3, 5, 5, 7, 11, 2022701, 306814259193227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_2022701
    · exact prime_306814259193227
  · decide

theorem prime_22019032317992950823367751 : Nat.Prime 22019032317992950823367751 := by
  apply certify 85 22019032317992950823367751 7 [2, 3, 5, 5, 5, 7, 7, 4787, 77011931, 1625247269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_4787
    · exact prime_77011931
    · exact prime_1625247269
  · decide

theorem prime_22975989358281907073583311 : Nat.Prime 22975989358281907073583311 := by
  apply certify 85 22975989358281907073583311 7 [2, 5, 7, 2549, 6263, 8719, 1897163, 1242947]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_2549
    · exact prime_6263
    · exact prime_8719
    · exact prime_1897163
    · exact prime_1242947
  · decide

theorem prime_23780967638220278445952381 : Nat.Prime 23780967638220278445952381 := by
  apply certify 85 23780967638220278445952381 2 [2, 2, 3, 5, 396349460637004640765873]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_396349460637004640765873
  · decide

theorem prime_24268554104200018039410391 : Nat.Prime 24268554104200018039410391 := by
  apply certify 85 24268554104200018039410391 3 [2, 3, 3, 5, 11, 11, 17, 31, 638233, 6625614316361]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_17
    · exact prime_31
    · exact prime_638233
    · exact prime_6625614316361
  · decide

theorem prime_25124334177665826149859751 : Nat.Prime 25124334177665826149859751 := by
  apply certify 85 25124334177665826149859751 7 [2, 3, 5, 5, 5, 7, 17, 94999, 288179, 10282648087]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_94999
    · exact prime_288179
    · exact prime_10282648087
  · decide

theorem prime_25516813508478384832611607 : Nat.Prime 25516813508478384832611607 := by
  apply certify 85 25516813508478384832611607 3 [2, 3, 7, 23, 37, 713916778817032757893]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_23
    · exact prime_37
    · exact prime_713916778817032757893
  · decide

theorem prime_25751957541155909428229681 : Nat.Prime 25751957541155909428229681 := by
  apply certify 85 25751957541155909428229681 6 [2, 2, 2, 2, 5, 149, 141481, 15269888695868659]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_149
    · exact prime_141481
    · exact prime_15269888695868659
  · decide

theorem prime_26811780569298580524804451 : Nat.Prime 26811780569298580524804451 := by
  apply certify 85 26811780569298580524804451 7 [2, 3, 3, 5, 5, 7, 19, 31, 43, 71059, 4729467667571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_31
    · exact prime_43
    · exact prime_71059
    · exact prime_4729467667571
  · decide

theorem prime_28579052953474606271934631 : Nat.Prime 28579052953474606271934631 := by
  apply certify 85 28579052953474606271934631 3 [2, 3, 3, 5, 7, 7, 11, 11, 17, 3150467123871543799]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_17
    · exact prime_3150467123871543799
  · decide

theorem prime_28822327801988866641421927 : Nat.Prime 28822327801988866641421927 := by
  apply certify 85 28822327801988866641421927 3 [2, 3, 7, 11, 13, 19, 1361, 1663, 486043, 229596391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_19
    · exact prime_1361
    · exact prime_1663
    · exact prime_486043
    · exact prime_229596391
  · decide

theorem prime_28964893409072683971895351 : Nat.Prime 28964893409072683971895351 := by
  apply certify 85 28964893409072683971895351 3 [2, 3, 3, 3, 5, 5, 7, 13, 31, 19753, 385036602238157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_31
    · exact prime_19753
    · exact prime_385036602238157
  · decide

theorem prime_30635407157893473319716151 : Nat.Prime 30635407157893473319716151 := by
  apply certify 85 30635407157893473319716151 15 [2, 3, 3, 3, 3, 5, 5, 7, 7, 13, 296176523, 40093924733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_296176523
    · exact prime_40093924733
  · decide

theorem prime_31969101987374872708099207 : Nat.Prime 31969101987374872708099207 := by
  apply certify 85 31969101987374872708099207 3 [2, 3, 3, 3, 3, 3, 11, 19, 18047, 160907, 108384686461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_19
    · exact prime_18047
    · exact prime_160907
    · exact prime_108384686461
  · decide

theorem prime_32391019397040259007067943 : Nat.Prime 32391019397040259007067943 := by
  apply certify 85 32391019397040259007067943 5 [2, 3, 43, 109, 1151803548717739101311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_109
    · exact prime_1151803548717739101311
  · decide

theorem prime_32446939324788264748868551 : Nat.Prime 32446939324788264748868551 := by
  apply certify 85 32446939324788264748868551 12 [2, 3, 3, 5, 5, 7, 7, 11, 31, 653, 134873, 48997346939]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_31
    · exact prime_653
    · exact prime_134873
    · exact prime_48997346939
  · decide

theorem prime_35596165207613857125149471 : Nat.Prime 35596165207613857125149471 := by
  apply certify 85 35596165207613857125149471 23 [2, 5, 41, 10193, 8517601799325184219]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_41
    · exact prime_10193
    · exact prime_8517601799325184219
  · decide

theorem prime_37215150504559391653874551 : Nat.Prime 37215150504559391653874551 := by
  apply certify 85 37215150504559391653874551 3 [2, 3, 3, 5, 5, 7, 7, 379, 4507, 458569, 2154664843]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_379
    · exact prime_4507
    · exact prime_458569
    · exact prime_2154664843
  · decide

theorem prime_38027760623178732400443751 : Nat.Prime 38027760623178732400443751 := by
  apply certify 85 38027760623178732400443751 6 [2, 3, 3, 5, 5, 5, 5, 5, 7, 181, 533582539656984757]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_181
    · exact prime_533582539656984757
  · decide

theorem prime_39837798990915332246391511 : Nat.Prime 39837798990915332246391511 := by
  apply certify 86 39837798990915332246391511 3 [2, 3, 3, 5, 7, 23, 2221, 1237879560184043219]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_2221
    · exact prime_1237879560184043219
  · decide

theorem prime_40195973662191405816398521 : Nat.Prime 40195973662191405816398521 := by
  apply certify 86 40195973662191405816398521 7 [2, 2, 2, 3, 5, 11, 197, 2593, 6158069, 9680445139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_197
    · exact prime_2593
    · exact prime_6158069
    · exact prime_9680445139
  · decide

theorem prime_41275503576687433592161351 : Nat.Prime 41275503576687433592161351 := by
  apply certify 86 41275503576687433592161351 3 [2, 3, 3, 3, 3, 5, 5, 7, 13, 19553, 18573077, 308388877]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_19553
    · exact prime_18573077
    · exact prime_308388877
  · decide

theorem prime_44493932821732595305690951 : Nat.Prime 44493932821732595305690951 := by
  apply certify 86 44493932821732595305690951 3 [2, 3, 3, 3, 3, 3, 5, 5, 7, 13, 40242330594430963963]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_40242330594430963963
  · decide

theorem prime_45249853530903279652790551 : Nat.Prime 45249853530903279652790551 := by
  apply certify 86 45249853530903279652790551 3 [2, 3, 3, 5, 5, 7, 7, 7, 11, 26651266914570356423]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_26651266914570356423
  · decide

theorem prime_45822471625913918032790551 : Nat.Prime 45822471625913918032790551 := by
  apply certify 86 45822471625913918032790551 3 [2, 3, 3, 5, 5, 11, 13, 47, 15150679173374966699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_47
    · exact prime_15150679173374966699
  · decide

theorem prime_45844174846936816958924993 : Nat.Prime 45844174846936816958924993 := by
  apply certify 86 45844174846936816958924993 3 [2, 2, 2, 2, 2, 2, 13, 107, 32266331429, 15959800777]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_107
    · exact prime_32266331429
    · exact prime_15959800777
  · decide

theorem prime_51181886979940718589938359 : Nat.Prime 51181886979940718589938359 := by
  apply certify 86 51181886979940718589938359 3 [2, 3, 283, 20183, 1493457565861901837]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_283
    · exact prime_20183
    · exact prime_1493457565861901837
  · decide

theorem prime_52892337510887052091222319 : Nat.Prime 52892337510887052091222319 := by
  apply certify 86 52892337510887052091222319 17 [2, 1779163, 14864387779783823093]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_1779163
    · exact prime_14864387779783823093
  · decide

theorem prime_54843488277607706236837831 : Nat.Prime 54843488277607706236837831 := by
  apply certify 86 54843488277607706236837831 7 [2, 3, 3, 5, 7, 7, 43, 811, 356612999808295031]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_43
    · exact prime_811
    · exact prime_356612999808295031
  · decide

theorem prime_61924064481755736671705911 : Nat.Prime 61924064481755736671705911 := by
  apply certify 86 61924064481755736671705911 3 [2, 3, 5, 7, 11, 31, 149, 293090341, 19801496159]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_31
    · exact prime_149
    · exact prime_293090341
    · exact prime_19801496159
  · decide

theorem prime_62821136984857208546362901 : Nat.Prime 62821136984857208546362901 := by
  apply certify 86 62821136984857208546362901 3 [2, 2, 5, 5, 7, 94747469, 947196609620663]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_94747469
    · exact prime_947196609620663
  · decide

theorem prime_62870736064053414987393751 : Nat.Prime 62870736064053414987393751 := by
  apply certify 86 62870736064053414987393751 3 [2, 3, 3, 5, 5, 5, 5, 5, 7, 11, 37, 1789, 13613, 16109029759]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_37
    · exact prime_1789
    · exact prime_13613
    · exact prime_16109029759
  · decide

theorem prime_65532511952655690519012151 : Nat.Prime 65532511952655690519012151 := by
  apply certify 86 65532511952655690519012151 11 [2, 3, 3, 5, 5, 11, 13, 1018376254120523551189]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_1018376254120523551189
  · decide

theorem prime_66484256862975194349824551 : Nat.Prime 66484256862975194349824551 := by
  apply certify 86 66484256862975194349824551 6 [2, 3, 5, 5, 7, 31, 109, 277, 67649027674113937]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_31
    · exact prime_109
    · exact prime_277
    · exact prime_67649027674113937
  · decide

theorem prime_66719783968290419666631751 : Nat.Prime 66719783968290419666631751 := by
  apply certify 86 66719783968290419666631751 3 [2, 3, 3, 3, 5, 5, 5, 7, 7, 13, 23, 1166334269, 578442979]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_1166334269
    · exact prime_578442979
  · decide

theorem prime_74643967061840197626837751 : Nat.Prime 74643967061840197626837751 := by
  apply certify 86 74643967061840197626837751 3 [2, 3, 3, 3, 5, 5, 5, 7, 37, 167, 23767, 25013, 430065451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_37
    · exact prime_167
    · exact prime_23767
    · exact prime_25013
    · exact prime_430065451
  · decide

theorem prime_78626548777398702543690151 : Nat.Prime 78626548777398702543690151 := by
  apply certify 87 78626548777398702543690151 3 [2, 3, 5, 5, 7, 7, 7, 11, 11, 12629857886160631367]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_12629857886160631367
  · decide

theorem prime_81759578153061116182170871 : Nat.Prime 81759578153061116182170871 := by
  apply certify 87 81759578153061116182170871 3 [2, 3, 3, 3, 3, 3, 5, 7, 7, 7, 19, 431, 123631, 96890231857]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_431
    · exact prime_123631
    · exact prime_96890231857
  · decide

theorem prime_84216187212896376699971911 : Nat.Prime 84216187212896376699971911 := by
  apply certify 87 84216187212896376699971911 15 [2, 3, 5, 7, 11, 13, 37, 1087, 69728283612006463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_37
    · exact prime_1087
    · exact prime_69728283612006463
  · decide

theorem prime_85855586474617872428391751 : Nat.Prime 85855586474617872428391751 := by
  apply certify 87 85855586474617872428391751 3 [2, 3, 3, 5, 5, 5, 7, 7, 17, 113, 17959, 288307, 78293419]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_113
    · exact prime_17959
    · exact prime_288307
    · exact prime_78293419
  · decide

theorem prime_86319765671427793006547431 : Nat.Prime 86319765671427793006547431 := by
  apply certify 87 86319765671427793006547431 11 [2, 3, 5, 7, 11, 23, 78833731, 20609068165981]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_78833731
    · exact prime_20609068165981
  · decide

theorem prime_87569033311786869273989431 : Nat.Prime 87569033311786869273989431 := by
  apply certify 87 87569033311786869273989431 3 [2, 3, 3, 3, 5, 72767, 1008850747, 4417996841]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_72767
    · exact prime_1008850747
    · exact prime_4417996841
  · decide

theorem prime_89922606788469934348809031 : Nat.Prime 89922606788469934348809031 := by
  apply certify 87 89922606788469934348809031 7 [2, 3, 3, 3, 5, 7, 13, 31, 37, 41, 2313977, 33632365901]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_31
    · exact prime_37
    · exact prime_41
    · exact prime_2313977
    · exact prime_33632365901
  · decide

theorem prime_91527007772140164470104951 : Nat.Prime 91527007772140164470104951 := by
  apply certify 87 91527007772140164470104951 7 [2, 3, 5, 5, 7, 13, 23, 179, 421, 3868598421735659]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_179
    · exact prime_421
    · exact prime_3868598421735659
  · decide

theorem prime_96956978259865999998360203 : Nat.Prime 96956978259865999998360203 := by
  apply certify 87 96956978259865999998360203 2 [2, 31, 47, 1621, 28619, 1321219, 542846753]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_47
    · exact prime_1621
    · exact prime_28619
    · exact prime_1321219
    · exact prime_542846753
  · decide

theorem prime_98658062932683817106163271 : Nat.Prime 98658062932683817106163271 := by
  apply certify 87 98658062932683817106163271 3 [2, 3, 3, 5, 7, 17, 17, 107, 149, 227, 121283, 1234520647]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_17
    · exact prime_107
    · exact prime_149
    · exact prime_227
    · exact prime_121283
    · exact prime_1234520647
  · decide

theorem prime_100715641329533283741054151 : Nat.Prime 100715641329533283741054151 := by
  apply certify 87 100715641329533283741054151 3 [2, 3, 3, 5, 5, 7, 7, 7, 17, 56737, 676511212265221]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_56737
    · exact prime_676511212265221
  · decide

theorem prime_104293968369208935244646167 : Nat.Prime 104293968369208935244646167 := by
  apply certify 87 104293968369208935244646167 5 [2, 3, 3, 7, 7, 19, 109, 941, 60676550814986633]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_109
    · exact prime_941
    · exact prime_60676550814986633
  · decide

theorem prime_105249916464683947616713759 : Nat.Prime 105249916464683947616713759 := by
  apply certify 87 105249916464683947616713759 3 [2, 3, 73, 131, 142867, 151871, 84541427323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_73
    · exact prime_131
    · exact prime_142867
    · exact prime_151871
    · exact prime_84541427323
  · decide

theorem prime_105970920425973139086285367 : Nat.Prime 105970920425973139086285367 := by
  apply certify 87 105970920425973139086285367 5 [2, 3, 17, 19, 67, 347, 1889, 16097, 77348474771]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_19
    · exact prime_67
    · exact prime_347
    · exact prime_1889
    · exact prime_16097
    · exact prime_77348474771
  · decide

theorem prime_110799765363538217935298791 : Nat.Prime 110799765363538217935298791 := by
  apply certify 87 110799765363538217935298791 3 [2, 3, 3, 5, 89, 1619, 134569991, 63490866251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_89
    · exact prime_1619
    · exact prime_134569991
    · exact prime_63490866251
  · decide

theorem prime_112305658995213674063794183 : Nat.Prime 112305658995213674063794183 := by
  apply certify 87 112305658995213674063794183 13 [2, 3, 3, 3, 7, 11, 29, 37, 229, 12071, 47569, 191432063]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_29
    · exact prime_37
    · exact prime_229
    · exact prime_12071
    · exact prime_47569
    · exact prime_191432063
  · decide

theorem prime_114618607628931568980357751 : Nat.Prime 114618607628931568980357751 := by
  apply certify 87 114618607628931568980357751 3 [2, 3, 3, 5, 5, 5, 7, 7, 1039624558992576589391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_1039624558992576589391
  · decide

theorem prime_120694970184571588239763919 : Nat.Prime 120694970184571588239763919 := by
  apply certify 87 120694970184571588239763919 7 [2, 6577, 1430959, 21788719, 294287927]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_6577
    · exact prime_1430959
    · exact prime_21788719
    · exact prime_294287927
  · decide

theorem prime_121382364573324357267486151 : Nat.Prime 121382364573324357267486151 := by
  apply certify 87 121382364573324357267486151 3 [2, 3, 3, 3, 5, 5, 11, 13, 13, 48366252096238263211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_13
    · exact prime_48366252096238263211
  · decide

theorem prime_123082795777023340009154551 : Nat.Prime 123082795777023340009154551 := by
  apply certify 87 123082795777023340009154551 3 [2, 3, 3, 5, 5, 7, 7, 7, 19, 83, 107, 4789, 986802885283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_83
    · exact prime_107
    · exact prime_4789
    · exact prime_986802885283
  · decide

theorem prime_124610239759110292401526951 : Nat.Prime 124610239759110292401526951 := by
  apply certify 87 124610239759110292401526951 3 [2, 3, 5, 5, 11, 79, 1032679, 44502361, 20801483]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_79
    · exact prime_1032679
    · exact prime_44502361
    · exact prime_20801483
  · decide

theorem prime_125675055811711606905182311 : Nat.Prime 125675055811711606905182311 := by
  apply certify 87 125675055811711606905182311 6 [2, 3, 5, 7, 7, 43, 43, 107, 26021, 195739, 84841769]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_43
    · exact prime_43
    · exact prime_107
    · exact prime_26021
    · exact prime_195739
    · exact prime_84841769
  · decide

theorem prime_127523343640102749833261591 : Nat.Prime 127523343640102749833261591 := by
  apply certify 87 127523343640102749833261591 13 [2, 5, 3863, 3301147906810840016393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_3863
    · exact prime_3301147906810840016393
  · decide

theorem prime_127639711121193160696941751 : Nat.Prime 127639711121193160696941751 := by
  apply certify 87 127639711121193160696941751 6 [2, 3, 3, 5, 5, 5, 7, 11, 43, 47, 59, 1091, 5663299030031]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_43
    · exact prime_47
    · exact prime_59
    · exact prime_1091
    · exact prime_5663299030031
  · decide

theorem prime_130698736685789092834996711 : Nat.Prime 130698736685789092834996711 := by
  apply certify 87 130698736685789092834996711 11 [2, 3, 3, 3, 3, 5, 7, 13, 14297159, 124021000781939]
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
    · exact prime_14297159
    · exact prime_124021000781939
  · decide

theorem prime_132602331521437117817229271 : Nat.Prime 132602331521437117817229271 := by
  apply certify 87 132602331521437117817229271 39 [2, 3, 3, 3, 5, 7, 59, 3691223, 322156620792199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_59
    · exact prime_3691223
    · exact prime_322156620792199
  · decide

theorem prime_139433945068957130519213287 : Nat.Prime 139433945068957130519213287 := by
  apply certify 87 139433945068957130519213287 5 [2, 3, 3, 7, 7, 11, 13, 29, 31, 33822511, 36357863449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_29
    · exact prime_31
    · exact prime_33822511
    · exact prime_36357863449
  · decide

theorem prime_143551272427411206815241751 : Nat.Prime 143551272427411206815241751 := by
  apply certify 87 143551272427411206815241751 3 [2, 3, 3, 5, 5, 5, 7, 7, 7, 19, 409, 23936105991474571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_409
    · exact prime_23936105991474571
  · decide

theorem prime_147639700500327719972926471 : Nat.Prime 147639700500327719972926471 := by
  apply certify 87 147639700500327719972926471 3 [2, 3, 3, 3, 5, 7, 19, 31, 383, 95881, 36173831, 99839]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_31
    · exact prime_383
    · exact prime_95881
    · exact prime_36173831
    · exact prime_99839
  · decide

theorem prime_148830651387881377604691751 : Nat.Prime 148830651387881377604691751 := by
  apply certify 87 148830651387881377604691751 7 [2, 3, 3, 3, 5, 5, 5, 7, 7, 7, 317, 202784720004389191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_317
    · exact prime_202784720004389191
  · decide

theorem prime_150555118699031070496833917 : Nat.Prime 150555118699031070496833917 := by
  apply certify 87 150555118699031070496833917 2 [2, 2, 41, 109, 203387, 41409690941587993]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_41
    · exact prime_109
    · exact prime_203387
    · exact prime_41409690941587993
  · decide

theorem prime_154160009059017456126818551 : Nat.Prime 154160009059017456126818551 := by
  apply certify 87 154160009059017456126818551 7 [2, 3, 3, 3, 5, 5, 7, 7, 13, 11801, 340468507, 44617247]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_11801
    · exact prime_340468507
    · exact prime_44617247
  · decide

theorem prime_160815687604574504858713351 : Nat.Prime 160815687604574504858713351 := by
  apply certify 88 160815687604574504858713351 3 [2, 3, 3, 3, 3, 5, 5, 7, 5672511026616384651101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_5672511026616384651101
  · decide

theorem prime_170419849826545622366756551 : Nat.Prime 170419849826545622366756551 := by
  apply certify 88 170419849826545622366756551 3 [2, 3, 3, 3, 5, 5, 11, 13, 1151, 766964122395491921]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_1151
    · exact prime_766964122395491921
  · decide

theorem prime_172307384811386498340010807 : Nat.Prime 172307384811386498340010807 := by
  apply certify 88 172307384811386498340010807 10 [2, 3, 7, 11, 47, 336403, 269383, 257503, 340057]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_47
    · exact prime_336403
    · exact prime_269383
    · exact prime_257503
    · exact prime_340057
  · decide

theorem prime_205443020459713961193968791 : Nat.Prime 205443020459713961193968791 := by
  apply certify 88 205443020459713961193968791 7 [2, 3, 3, 3, 3, 5, 7, 13, 43, 64818134063950794343]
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
    · exact prime_43
    · exact prime_64818134063950794343
  · decide

theorem prime_210244899257233384978646551 : Nat.Prime 210244899257233384978646551 := by
  apply certify 88 210244899257233384978646551 3 [2, 3, 3, 3, 3, 5, 5, 13, 19, 41, 5126130226548351613]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_19
    · exact prime_41
    · exact prime_5126130226548351613
  · decide

theorem prime_210489803264599591114432751 : Nat.Prime 210489803264599591114432751 := by
  apply certify 88 210489803264599591114432751 7 [2, 5, 5, 5, 7, 251, 887, 7829, 8849, 7798214629]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_251
    · exact prime_887
    · exact prime_7829
    · exact prime_8849
    · exact prime_7798214629
  · decide

theorem prime_218603197606677981282966409 : Nat.Prime 218603197606677981282966409 := by
  apply certify 88 218603197606677981282966409 7 [2, 2, 2, 3, 59, 131, 269, 4380963968053940567]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_59
    · exact prime_131
    · exact prime_269
    · exact prime_4380963968053940567
  · decide

theorem prime_229872074616816445743063751 : Nat.Prime 229872074616816445743063751 := by
  apply certify 88 229872074616816445743063751 6 [2, 3, 3, 5, 5, 5, 5, 7, 11, 17, 2263909, 6895012858219]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_2263909
    · exact prime_6895012858219
  · decide

theorem prime_231396034337300959192414169 : Nat.Prime 231396034337300959192414169 := by
  apply certify 88 231396034337300959192414169 3 [2, 2, 2, 20323, 44507, 235013041, 136068571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_20323
    · exact prime_44507
    · exact prime_235013041
    · exact prime_136068571
  · decide

theorem prime_257623365319919666023130431 : Nat.Prime 257623365319919666023130431 := by
  apply certify 88 257623365319919666023130431 3 [2, 3, 5, 547, 1037087, 15137755196719429]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_547
    · exact prime_1037087
    · exact prime_15137755196719429
  · decide

theorem prime_264286480743018186364908439 : Nat.Prime 264286480743018186364908439 := by
  apply certify 88 264286480743018186364908439 3 [2, 3, 13, 17, 41, 4861245645127803891493]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_17
    · exact prime_41
    · exact prime_4861245645127803891493
  · decide

theorem prime_266163790515760518102043687 : Nat.Prime 266163790515760518102043687 := by
  apply certify 88 266163790515760518102043687 6 [2, 3, 3, 7, 13, 43, 3778910618675079054179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_43
    · exact prime_3778910618675079054179
  · decide

theorem prime_270244888078988650450407751 : Nat.Prime 270244888078988650450407751 := by
  apply certify 88 270244888078988650450407751 6 [2, 3, 3, 3, 5, 5, 5, 7, 31, 80334013, 2296648430393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_31
    · exact prime_80334013
    · exact prime_2296648430393
  · decide

theorem prime_270599942481382852977039031 : Nat.Prime 270599942481382852977039031 := by
  apply certify 88 270599942481382852977039031 3 [2, 3, 3, 5, 7, 23, 18674944270626835954247]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_18674944270626835954247
  · decide

theorem prime_313249512864967428028067671 : Nat.Prime 313249512864967428028067671 := by
  apply certify 89 313249512864967428028067671 11 [2, 3, 5, 7, 7, 31, 21407377, 321105628622203]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_31
    · exact prime_21407377
    · exact prime_321105628622203
  · decide

theorem prime_329024271730480204269082231 : Nat.Prime 329024271730480204269082231 := by
  apply certify 89 329024271730480204269082231 7 [2, 3, 3, 3, 3, 5, 7, 11, 19, 31, 53, 521, 19469, 16660178863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_31
    · exact prime_53
    · exact prime_521
    · exact prime_19469
    · exact prime_16660178863
  · decide

theorem prime_336523520339760456229437751 : Nat.Prime 336523520339760456229437751 := by
  apply certify 89 336523520339760456229437751 6 [2, 3, 5, 5, 5, 7, 19, 340903, 9896273652152383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_340903
    · exact prime_9896273652152383
  · decide

theorem prime_347960049310217459608301719 : Nat.Prime 347960049310217459608301719 := by
  apply certify 89 347960049310217459608301719 6 [2, 3, 3, 3, 3, 7, 13, 19, 23, 191, 9767, 28953227639461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_23
    · exact prime_191
    · exact prime_9767
    · exact prime_28953227639461
  · decide

theorem prime_349166099779093155682133431 : Nat.Prime 349166099779093155682133431 := by
  apply certify 89 349166099779093155682133431 3 [2, 3, 5, 7, 7, 37, 10427, 615678005991194131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_37
    · exact prime_10427
    · exact prime_615678005991194131
  · decide

theorem prime_404212939991582149311914551 : Nat.Prime 404212939991582149311914551 := by
  apply certify 89 404212939991582149311914551 3 [2, 3, 5, 5, 13, 13, 15945283628859256383113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_15945283628859256383113
  · decide

theorem prime_419670984655012663436136967 : Nat.Prime 419670984655012663436136967 := by
  apply certify 89 419670984655012663436136967 3 [2, 3, 3, 3, 7, 11, 19, 67, 83, 955252015829255303]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_67
    · exact prime_83
    · exact prime_955252015829255303
  · decide

theorem prime_445173797627875171407226951 : Nat.Prime 445173797627875171407226951 := by
  apply certify 89 445173797627875171407226951 3 [2, 3, 3, 3, 5, 5, 11, 11, 11, 337, 643, 1143343946265817]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_11
    · exact prime_337
    · exact prime_643
    · exact prime_1143343946265817
  · decide

theorem prime_451868214749741787196064791 : Nat.Prime 451868214749741787196064791 := by
  apply certify 89 451868214749741787196064791 6 [2, 3, 3, 3, 5, 17, 19, 19, 244313, 1116208510082317]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_19
    · exact prime_19
    · exact prime_244313
    · exact prime_1116208510082317
  · decide

theorem prime_462911252973986135405258551 : Nat.Prime 462911252973986135405258551 := by
  apply certify 89 462911252973986135405258551 3 [2, 3, 3, 5, 5, 7, 31, 47, 167, 603964151279082043]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_31
    · exact prime_47
    · exact prime_167
    · exact prime_603964151279082043
  · decide

theorem prime_528464001207848423423208953 : Nat.Prime 528464001207848423423208953 := by
  apply certify 89 528464001207848423423208953 3 [2, 2, 2, 1136087, 292979077, 198461936581]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1136087
    · exact prime_292979077
    · exact prime_198461936581
  · decide

theorem prime_530836857259960485455097031 : Nat.Prime 530836857259960485455097031 := by
  apply certify 89 530836857259960485455097031 7 [2, 3, 3, 3, 3, 5, 7, 11, 853, 5557, 1795543360424939]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_853
    · exact prime_5557
    · exact prime_1795543360424939
  · decide

theorem prime_551263723437686795426699429 : Nat.Prime 551263723437686795426699429 := by
  apply certify 89 551263723437686795426699429 2 [2, 2, 3684011, 37409207209050596987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3684011
    · exact prime_37409207209050596987
  · decide

theorem prime_559076082751499390437462471 : Nat.Prime 559076082751499390437462471 := by
  apply certify 89 559076082751499390437462471 3 [2, 3, 3, 3, 5, 19, 19, 53, 108224123678403106217]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_19
    · exact prime_53
    · exact prime_108224123678403106217
  · decide

theorem prime_561724807053005116754903671 : Nat.Prime 561724807053005116754903671 := by
  apply certify 89 561724807053005116754903671 6 [2, 3, 5, 7, 11, 13, 42193, 443330760560278973]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_42193
    · exact prime_443330760560278973
  · decide

theorem prime_591355576301752707651436231 : Nat.Prime 591355576301752707651436231 := by
  apply certify 89 591355576301752707651436231 7 [2, 3, 3, 5, 7, 11, 13, 2347, 3413, 1239523, 661101499]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_2347
    · exact prime_3413
    · exact prime_1239523
    · exact prime_661101499
  · decide

theorem prime_603416914773329106310962151 : Nat.Prime 603416914773329106310962151 := by
  apply certify 89 603416914773329106310962151 3 [2, 3, 3, 3, 5, 5, 7, 19, 47, 313373, 181081, 1260084743]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_47
    · exact prime_313373
    · exact prime_181081
    · exact prime_1260084743
  · decide

theorem prime_604551880673572114796098951 : Nat.Prime 604551880673572114796098951 := by
  apply certify 89 604551880673572114796098951 15 [2, 3, 3, 3, 5, 5, 7, 13, 127, 20897, 1854260521794413]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_127
    · exact prime_20897
    · exact prime_1854260521794413
  · decide

theorem prime_618374815851295137365680951 : Nat.Prime 618374815851295137365680951 := by
  apply certify 89 618374815851295137365680951 29 [2, 3, 3, 5, 5, 7, 11, 13, 107, 3343, 3837823947887591]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_107
    · exact prime_3343
    · exact prime_3837823947887591
  · decide

theorem prime_628725728492090801641388551 : Nat.Prime 628725728492090801641388551 := by
  apply certify 90 628725728492090801641388551 3 [2, 3, 5, 5, 7, 11, 23, 181, 474839, 27537623377513]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_181
    · exact prime_474839
    · exact prime_27537623377513
  · decide

theorem prime_668417587659106646181624173 : Nat.Prime 668417587659106646181624173 := by
  apply certify 90 668417587659106646181624173 2 [2, 2, 23, 751, 1877, 116911, 44085975650953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_751
    · exact prime_1877
    · exact prime_116911
    · exact prime_44085975650953
  · decide

theorem prime_686385182349798942853935751 : Nat.Prime 686385182349798942853935751 := by
  apply certify 90 686385182349798942853935751 15 [2, 3, 5, 5, 5, 7, 7, 5711, 112369289, 29103871411]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_5711
    · exact prime_112369289
    · exact prime_29103871411
  · decide

theorem prime_708918284885545999660644151 : Nat.Prime 708918284885545999660644151 := by
  apply certify 90 708918284885545999660644151 3 [2, 3, 5, 5, 7, 41, 16467323690721161432303]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_41
    · exact prime_16467323690721161432303
  · decide

theorem prime_720795658399877820802971499 : Nat.Prime 720795658399877820802971499 := by
  apply certify 90 720795658399877820802971499 7 [2, 3, 29, 72101, 18671, 3077188116891737]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_72101
    · exact prime_18671
    · exact prime_3077188116891737
  · decide

theorem prime_754587602337165632778033271 : Nat.Prime 754587602337165632778033271 := by
  apply certify 90 754587602337165632778033271 19 [2, 3, 3, 3, 3, 3, 5, 7, 7, 29, 3559, 61401831576844351]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_29
    · exact prime_3559
    · exact prime_61401831576844351
  · decide

theorem prime_771251315921215691246275111 : Nat.Prime 771251315921215691246275111 := by
  apply certify 90 771251315921215691246275111 15 [2, 3, 5, 13, 13, 19, 59, 135700780671177237013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_19
    · exact prime_59
    · exact prime_135700780671177237013
  · decide

theorem prime_783905408725643923555459351 : Nat.Prime 783905408725643923555459351 := by
  apply certify 90 783905408725643923555459351 7 [2, 3, 3, 3, 5, 5, 7, 13, 6380996408023149560891]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_6380996408023149560891
  · decide

theorem prime_797378827937211882172833751 : Nat.Prime 797378827937211882172833751 := by
  apply certify 90 797378827937211882172833751 3 [2, 3, 3, 5, 5, 5, 5, 7, 7, 13, 523, 212750728765224413]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_523
    · exact prime_212750728765224413
  · decide

theorem prime_810245744989975885355163127 : Nat.Prime 810245744989975885355163127 := by
  apply certify 90 810245744989975885355163127 7 [2, 3, 3, 3, 7, 13, 17, 19, 510480414831684468433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_19
    · exact prime_510480414831684468433
  · decide

theorem prime_812016409197819674562897751 : Nat.Prime 812016409197819674562897751 := by
  apply certify 90 812016409197819674562897751 3 [2, 3, 5, 5, 5, 7, 17, 40536860017, 224443212139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_40536860017
    · exact prime_224443212139
  · decide

theorem prime_841988623769062806289363111 : Nat.Prime 841988623769062806289363111 := by
  apply certify 90 841988623769062806289363111 7 [2, 3, 3, 5, 7, 11, 13, 13, 22434047, 32046356456189]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_13
    · exact prime_22434047
    · exact prime_32046356456189
  · decide

theorem prime_878096254618874990292831271 : Nat.Prime 878096254618874990292831271 := by
  apply certify 90 878096254618874990292831271 12 [2, 3, 3, 3, 5, 11, 29, 104327, 105001223, 930671899]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_29
    · exact prime_104327
    · exact prime_105001223
    · exact prime_930671899
  · decide

theorem prime_885546017815122272264229127 : Nat.Prime 885546017815122272264229127 := by
  apply certify 90 885546017815122272264229127 3 [2, 3, 3, 7, 17, 19, 31, 701901827477550828577]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_19
    · exact prime_31
    · exact prime_701901827477550828577
  · decide

theorem prime_895089249614561011453101751 : Nat.Prime 895089249614561011453101751 := by
  apply certify 90 895089249614561011453101751 3 [2, 3, 5, 5, 5, 7, 7, 13, 13, 101, 163, 918199, 9534029677]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_101
    · exact prime_163
    · exact prime_918199
    · exact prime_9534029677
  · decide

theorem prime_969241003145937091547284231 : Nat.Prime 969241003145937091547284231 := by
  apply certify 90 969241003145937091547284231 6 [2, 3, 3, 5, 7, 11, 11, 19, 31, 933263, 23130579616843]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_19
    · exact prime_31
    · exact prime_933263
    · exact prime_23130579616843
  · decide

theorem prime_984830291808609441998382649 : Nat.Prime 984830291808609441998382649 := by
  apply certify 90 984830291808609441998382649 14 [2, 2, 2, 3, 29, 283, 428899, 11657641337085089]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_283
    · exact prime_428899
    · exact prime_11657641337085089
  · decide

theorem prime_989512479462958109418352951 : Nat.Prime 989512479462958109418352951 := by
  apply certify 90 989512479462958109418352951 7 [2, 3, 3, 5, 5, 7, 7, 7, 126349, 4690831, 10816656703]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_126349
    · exact prime_4690831
    · exact prime_10816656703
  · decide

theorem prime_1002952188862458914198185831 : Nat.Prime 1002952188862458914198185831 := by
  apply certify 90 1002952188862458914198185831 7 [2, 3, 3, 3, 5, 17, 19, 11500426428878097858023]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_19
    · exact prime_11500426428878097858023
  · decide

theorem prime_1042981496032129502643623431 : Nat.Prime 1042981496032129502643623431 := by
  apply certify 90 1042981496032129502643623431 7 [2, 3, 3, 5, 7, 7, 31, 401, 809, 7639, 3078554993183]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_31
    · exact prime_401
    · exact prime_809
    · exact prime_7639
    · exact prime_3078554993183
  · decide

theorem prime_1052419133845730956266471511 : Nat.Prime 1052419133845730956266471511 := by
  apply certify 90 1052419133845730956266471511 3 [2, 3, 3, 5, 7, 11, 13, 341813, 34176184251481603]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_341813
    · exact prime_34176184251481603
  · decide

theorem prime_1062603109317370318436859751 : Nat.Prime 1062603109317370318436859751 := by
  apply certify 90 1062603109317370318436859751 3 [2, 3, 3, 5, 5, 5, 7, 41, 1645533270332745363433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_41
    · exact prime_1645533270332745363433
  · decide

theorem prime_1100060863538351536379064151 : Nat.Prime 1100060863538351536379064151 := by
  apply certify 90 1100060863538351536379064151 3 [2, 3, 3, 5, 5, 7, 17, 23, 893160283796818525051]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_23
    · exact prime_893160283796818525051
  · decide

theorem prime_1193181529504147256856223351 : Nat.Prime 1193181529504147256856223351 := by
  apply certify 90 1193181529504147256856223351 12 [2, 3, 3, 3, 3, 3, 5, 5, 7, 13, 13, 157, 56503, 2873473, 3256621]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_157
    · exact prime_56503
    · exact prime_2873473
    · exact prime_3256621
  · decide

theorem prime_1195973487628328293340242819 : Nat.Prime 1195973487628328293340242819 := by
  apply certify 90 1195973487628328293340242819 3 [2, 3, 17, 83, 401, 352288864311088653673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_83
    · exact prime_401
    · exact prime_352288864311088653673
  · decide

theorem prime_1243650416505271582350702391 : Nat.Prime 1243650416505271582350702391 := by
  apply certify 91 1243650416505271582350702391 11 [2, 3, 5, 7, 7, 11, 23, 15289, 218716417187014961]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_15289
    · exact prime_218716417187014961
  · decide

theorem prime_1256795436776079080362905751 : Nat.Prime 1256795436776079080362905751 := by
  apply certify 91 1256795436776079080362905751 6 [2, 3, 5, 5, 5, 37, 47, 963615439352945432519]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_37
    · exact prime_47
    · exact prime_963615439352945432519
  · decide

theorem prime_1266435454759893245357775031 : Nat.Prime 1266435454759893245357775031 := by
  apply certify 91 1266435454759893245357775031 3 [2, 3, 5, 19, 107, 7802551, 2661263092389347]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_107
    · exact prime_7802551
    · exact prime_2661263092389347
  · decide

theorem prime_1279535911938835293270447991 : Nat.Prime 1279535911938835293270447991 := by
  apply certify 91 1279535911938835293270447991 3 [2, 3, 3, 5, 7, 7, 17, 1439, 453553, 51613, 506660477]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_1439
    · exact prime_453553
    · exact prime_51613
    · exact prime_506660477
  · decide

theorem prime_1288411452178941324508527751 : Nat.Prime 1288411452178941324508527751 := by
  apply certify 91 1288411452178941324508527751 12 [2, 3, 5, 5, 5, 7, 7, 5716961, 6132421582948933]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_5716961
    · exact prime_6132421582948933
  · decide

theorem prime_1293747905648657845645369111 : Nat.Prime 1293747905648657845645369111 := by
  apply certify 91 1293747905648657845645369111 6 [2, 3, 3, 5, 7, 11, 13, 29, 495193659079869496651]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_29
    · exact prime_495193659079869496651
  · decide

theorem prime_1342892898179690878030868551 : Nat.Prime 1342892898179690878030868551 := by
  apply certify 91 1342892898179690878030868551 7 [2, 3, 3, 5, 5, 7, 11, 37, 3833, 273273547622662907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_37
    · exact prime_3833
    · exact prime_273273547622662907
  · decide

theorem prime_1458454387945353827094063271 : Nat.Prime 1458454387945353827094063271 := by
  apply certify 91 1458454387945353827094063271 12 [2, 3, 3, 5, 7, 13, 17, 43, 61, 3993574013715470563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_43
    · exact prime_61
    · exact prime_3993574013715470563
  · decide

theorem prime_1549314903152768431149016471 : Nat.Prime 1549314903152768431149016471 := by
  apply certify 91 1549314903152768431149016471 6 [2, 3, 3, 3, 3, 3, 5, 7, 11, 19, 109, 5657, 706767258102391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_109
    · exact prime_5657
    · exact prime_706767258102391
  · decide

theorem prime_1580483242973249838581617351 : Nat.Prime 1580483242973249838581617351 := by
  apply certify 91 1580483242973249838581617351 6 [2, 3, 3, 3, 3, 3, 5, 5, 7, 13, 359, 3457, 1151803508851213]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_359
    · exact prime_3457
    · exact prime_1151803508851213
  · decide

theorem prime_1626953801407085146222977751 : Nat.Prime 1626953801407085146222977751 := by
  apply certify 91 1626953801407085146222977751 6 [2, 3, 3, 3, 5, 5, 5, 7, 11, 13, 13, 13441, 1378041946270321]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_13
    · exact prime_13441
    · exact prime_1378041946270321
  · decide

theorem prime_1761696459216054215013805183 : Nat.Prime 1761696459216054215013805183 := by
  apply certify 91 1761696459216054215013805183 3 [2, 3, 3, 3, 1789, 3329, 152851, 35838093777643]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_1789
    · exact prime_3329
    · exact prime_152851
    · exact prime_35838093777643
  · decide

theorem prime_1807139966390281189521521473 : Nat.Prime 1807139966390281189521521473 := by
  apply certify 91 1807139966390281189521521473 5 [2, 2, 2, 2, 2, 2, 3, 13, 719, 971, 649423, 1596876846241]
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
    · exact prime_13
    · exact prime_719
    · exact prime_971
    · exact prime_649423
    · exact prime_1596876846241
  · decide

theorem prime_1861627012637085995964753751 : Nat.Prime 1861627012637085995964753751 := by
  apply certify 91 1861627012637085995964753751 6 [2, 3, 5, 5, 5, 5, 11, 11, 101, 113, 359481228117100237]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_101
    · exact prime_113
    · exact prime_359481228117100237
  · decide

theorem prime_1957676718794863305522864001 : Nat.Prime 1957676718794863305522864001 := by
  apply certify 91 1957676718794863305522864001 13 [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 5, 7, 7, 7, 7, 31, 2011, 272479487802373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_31
    · exact prime_2011
    · exact prime_272479487802373
  · decide

theorem prime_1999373815537024205570530973 : Nat.Prime 1999373815537024205570530973 := by
  apply certify 91 1999373815537024205570530973 2 [2, 2, 43, 803186173, 14472692334808537]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_43
    · exact prime_803186173
    · exact prime_14472692334808537
  · decide

theorem prime_2013217260309961112113639957 : Nat.Prime 2013217260309961112113639957 := by
  apply certify 91 2013217260309961112113639957 2 [2, 2, 3, 3, 17, 97, 362309, 93602697873145481]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_97
    · exact prime_362309
    · exact prime_93602697873145481
  · decide

theorem prime_2255452292728469650409016151 : Nat.Prime 2255452292728469650409016151 := by
  apply certify 91 2255452292728469650409016151 6 [2, 3, 5, 5, 7, 7, 13, 1399, 173137, 7529941, 12942071]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_1399
    · exact prime_173137
    · exact prime_7529941
    · exact prime_12942071
  · decide

theorem prime_2265542507528218695182203351 : Nat.Prime 2265542507528218695182203351 := by
  apply certify 91 2265542507528218695182203351 3 [2, 3, 3, 5, 5, 7, 41, 43, 1277, 175129687, 1824142157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_41
    · exact prime_43
    · exact prime_1277
    · exact prime_175129687
    · exact prime_1824142157
  · decide

theorem prime_2302435399551026136488037571 : Nat.Prime 2302435399551026136488037571 := by
  apply certify 91 2302435399551026136488037571 2 [2, 3, 5, 13, 13, 239, 10321, 184102554903257129]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_239
    · exact prime_10321
    · exact prime_184102554903257129
  · decide

theorem prime_2308224929519243353422525751 : Nat.Prime 2308224929519243353422525751 := by
  apply certify 91 2308224929519243353422525751 3 [2, 3, 3, 5, 5, 5, 7, 41, 113, 31632627623354107057]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_41
    · exact prime_113
    · exact prime_31632627623354107057
  · decide

theorem prime_2335453738196669709492861703 : Nat.Prime 2335453738196669709492861703 := by
  apply certify 91 2335453738196669709492861703 3 [2, 3, 3, 3, 11, 13, 13, 31, 3877, 145417, 1331145240833]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_13
    · exact prime_31
    · exact prime_3877
    · exact prime_145417
    · exact prime_1331145240833
  · decide

theorem prime_2338841512942721179949697751 : Nat.Prime 2338841512942721179949697751 := by
  apply certify 91 2338841512942721179949697751 3 [2, 3, 3, 5, 5, 5, 7, 23, 6841, 133161979, 7087491781]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_6841
    · exact prime_133161979
    · exact prime_7087491781
  · decide

theorem prime_2492605456159924108230686551 : Nat.Prime 2492605456159924108230686551 := by
  apply certify 92 2492605456159924108230686551 3 [2, 3, 3, 3, 5, 5, 7, 7, 13, 14341, 441289097, 458012897]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_14341
    · exact prime_441289097
    · exact prime_458012897
  · decide

theorem prime_2526117478944663231071433991 : Nat.Prime 2526117478944663231071433991 := by
  apply certify 92 2526117478944663231071433991 15 [2, 3, 3, 3, 5, 7, 11, 13, 67, 71, 6541529347, 300360803]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_67
    · exact prime_71
    · exact prime_6541529347
    · exact prime_300360803
  · decide

theorem prime_2851949703981470443179081751 : Nat.Prime 2851949703981470443179081751 := by
  apply certify 92 2851949703981470443179081751 3 [2, 3, 3, 5, 5, 5, 7, 9929, 18237100582270440401]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_9929
    · exact prime_18237100582270440401
  · decide

theorem prime_2883182633599511283211885997 : Nat.Prime 2883182633599511283211885997 := by
  apply certify 92 2883182633599511283211885997 2 [2, 2, 720795658399877820802971499]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_720795658399877820802971499
  · decide

theorem prime_3083581405063040198976177751 : Nat.Prime 3083581405063040198976177751 := by
  apply certify 92 3083581405063040198976177751 3 [2, 3, 3, 5, 5, 5, 7, 7, 11, 23, 3323, 33267943672229009]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_3323
    · exact prime_33267943672229009
  · decide

theorem prime_3125454144942049532422287751 : Nat.Prime 3125454144942049532422287751 := by
  apply certify 92 3125454144942049532422287751 6 [2, 3, 3, 5, 5, 5, 7, 13, 47, 324781559758091032907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_47
    · exact prime_324781559758091032907
  · decide

theorem prime_3149329204124651721377145943 : Nat.Prime 3149329204124651721377145943 := by
  apply certify 92 3149329204124651721377145943 3 [2, 3, 3, 3, 7, 11, 13, 29, 61, 606743, 54282221853319]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_29
    · exact prime_61
    · exact prime_606743
    · exact prime_54282221853319
  · decide

theorem prime_3272491529719006160535038551 : Nat.Prime 3272491529719006160535038551 := by
  apply certify 92 3272491529719006160535038551 6 [2, 3, 3, 5, 5, 13, 23, 24321750499583843630881]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_23
    · exact prime_24321750499583843630881
  · decide

theorem prime_3326610116890166368353255991 : Nat.Prime 3326610116890166368353255991 := by
  apply certify 92 3326610116890166368353255991 6 [2, 3, 3, 3, 3, 3, 5, 7, 19, 41, 181, 1123, 2791, 442529233057]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_41
    · exact prime_181
    · exact prime_1123
    · exact prime_2791
    · exact prime_442529233057
  · decide

theorem prime_3547878512951982281691293767 : Nat.Prime 3547878512951982281691293767 := by
  apply certify 92 3547878512951982281691293767 3 [2, 3, 3, 7, 13, 43, 1069, 4830593, 9754572351647]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_43
    · exact prime_1069
    · exact prime_4830593
    · exact prime_9754572351647
  · decide

theorem prime_3697577394539405666756307751 : Nat.Prime 3697577394539405666756307751 := by
  apply certify 92 3697577394539405666756307751 6 [2, 3, 3, 5, 5, 5, 7, 13, 79, 4550387, 50236333783513]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_79
    · exact prime_4550387
    · exact prime_50236333783513
  · decide

theorem prime_3749885867478978116910868807 : Nat.Prime 3749885867478978116910868807 := by
  apply certify 92 3749885867478978116910868807 3 [2, 3, 3, 7, 7, 19, 31, 37, 271, 1907, 377496093506423]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_31
    · exact prime_37
    · exact prime_271
    · exact prime_1907
    · exact prime_377496093506423
  · decide

theorem prime_3762415536734793194283122551 : Nat.Prime 3762415536734793194283122551 := by
  apply certify 92 3762415536734793194283122551 3 [2, 3, 3, 5, 5, 7, 7, 13, 3217, 5387, 30253, 25035042281]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_3217
    · exact prime_5387
    · exact prime_30253
    · exact prime_25035042281
  · decide

end OrdowskiPrimes.Supplement
