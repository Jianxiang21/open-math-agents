import PrimeBlock14

namespace OrdowskiPrimes.Supplement
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_810506930424803629 : Nat.Prime 810506930424803629 := by
  apply certify 60 810506930424803629 2 [2, 2, 3, 6961, 778027, 12471227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_6961
    · exact prime_778027
    · exact prime_12471227
  · decide

theorem prime_813085419803918017 : Nat.Prime 813085419803918017 := by
  apply certify 60 813085419803918017 10 [2, 2, 2, 2, 2, 2, 3, 7, 5388997699, 112261]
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
    · exact prime_7
    · exact prime_5388997699
    · exact prime_112261
  · decide

theorem prime_821051992468704151 : Nat.Prime 821051992468704151 := by
  apply certify 60 821051992468704151 3 [2, 3, 3, 3, 5, 5, 7, 11, 11, 61, 11771278787]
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
    · exact prime_11
    · exact prime_11
    · exact prime_61
    · exact prime_11771278787
  · decide

theorem prime_842158835537352191 : Nat.Prime 842158835537352191 := by
  apply certify 60 842158835537352191 19 [2, 5, 11, 13, 19, 83, 131, 229, 12448571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_19
    · exact prime_83
    · exact prime_131
    · exact prime_229
    · exact prime_12448571
  · decide

theorem prime_948119030285132093 : Nat.Prime 948119030285132093 := by
  apply certify 60 948119030285132093 2 [2, 2, 1051, 225527837841373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1051
    · exact prime_225527837841373
  · decide

theorem prime_955252015829255303 : Nat.Prime 955252015829255303 := by
  apply certify 60 955252015829255303 5 [2, 231607, 2062226132693]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_231607
    · exact prime_2062226132693
  · decide

theorem prime_969962788379602967 : Nat.Prime 969962788379602967 := by
  apply certify 60 969962788379602967 5 [2, 13, 113, 131, 271, 443, 20992249]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_113
    · exact prime_131
    · exact prime_271
    · exact prime_443
    · exact prime_20992249
  · decide

theorem prime_987494223079078471 : Nat.Prime 987494223079078471 := by
  apply certify 60 987494223079078471 11 [2, 3, 3, 5, 7, 17, 37, 61, 251, 409, 397939]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_37
    · exact prime_61
    · exact prime_251
    · exact prime_409
    · exact prime_397939
  · decide

theorem prime_988736932175025983 : Nat.Prime 988736932175025983 := by
  apply certify 60 988736932175025983 5 [2, 13, 17, 8599, 56531, 4601759]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_17
    · exact prime_8599
    · exact prime_56531
    · exact prime_4601759
  · decide

theorem prime_1001386264095653921 : Nat.Prime 1001386264095653921 := by
  apply certify 60 1001386264095653921 17 [2, 2, 2, 2, 2, 5, 11, 3229, 176206091123]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_3229
    · exact prime_176206091123
  · decide

theorem prime_1122508833218262701 : Nat.Prime 1122508833218262701 := by
  apply certify 60 1122508833218262701 2 [2, 2, 5, 5, 7, 23, 317903, 219315469]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_317903
    · exact prime_219315469
  · decide

theorem prime_1217619189037018301 : Nat.Prime 1217619189037018301 := by
  apply certify 61 1217619189037018301 2 [2, 2, 5, 5, 13, 4943, 189486171437]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_4943
    · exact prime_189486171437
  · decide

theorem prime_1229952738480730553 : Nat.Prime 1229952738480730553 := by
  apply certify 61 1229952738480730553 3 [2, 2, 2, 1291, 7717, 41183, 374719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_1291
    · exact prime_7717
    · exact prime_41183
    · exact prime_374719
  · decide

theorem prime_1237879560184043219 : Nat.Prime 1237879560184043219 := by
  apply certify 61 1237879560184043219 2 [2, 13, 419, 113629480464847]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_419
    · exact prime_113629480464847
  · decide

theorem prime_1239495926250879991 : Nat.Prime 1239495926250879991 := by
  apply certify 61 1239495926250879991 3 [2, 3, 3, 3, 5, 7, 11, 23, 349, 7427409203]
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
    · exact prime_23
    · exact prime_349
    · exact prime_7427409203
  · decide

theorem prime_1243434861420981181 : Nat.Prime 1243434861420981181 := by
  apply certify 61 1243434861420981181 2 [2, 2, 3, 5, 7, 2960559193859479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_2960559193859479
  · decide

theorem prime_1291915875837131683 : Nat.Prime 1291915875837131683 := by
  apply certify 61 1291915875837131683 2 [2, 3, 863, 249500941644869]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_863
    · exact prime_249500941644869
  · decide

theorem prime_1316956223950128407 : Nat.Prime 1316956223950128407 := by
  apply certify 61 1316956223950128407 5 [2, 1373989, 479245548527]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_1373989
    · exact prime_479245548527
  · decide

theorem prime_1417274909551805477 : Nat.Prime 1417274909551805477 := by
  apply certify 61 1417274909551805477 2 [2, 2, 3637, 59971, 1624461847]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3637
    · exact prime_59971
    · exact prime_1624461847
  · decide

theorem prime_1437710127651036917 : Nat.Prime 1437710127651036917 := by
  apply certify 61 1437710127651036917 2 [2, 2, 23, 5077, 7541, 408175939]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_5077
    · exact prime_7541
    · exact prime_408175939
  · decide

theorem prime_1493457565861901837 : Nat.Prime 1493457565861901837 := by
  apply certify 61 1493457565861901837 3 [2, 2, 7, 7, 17, 29, 149, 4937, 21010699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_29
    · exact prime_149
    · exact prime_4937
    · exact prime_21010699
  · decide

theorem prime_1672556376586537847 : Nat.Prime 1672556376586537847 := by
  apply certify 61 1672556376586537847 5 [2, 19, 44014641489119417]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_44014641489119417
  · decide

theorem prime_1674131751330366149 : Nat.Prime 1674131751330366149 := by
  apply certify 61 1674131751330366149 2 [2, 2, 41, 499, 36997, 552940919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_41
    · exact prime_499
    · exact prime_36997
    · exact prime_552940919
  · decide

theorem prime_1700206209584241701 : Nat.Prime 1700206209584241701 := by
  apply certify 61 1700206209584241701 2 [2, 2, 5, 5, 11, 293, 4621, 1141577299]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_293
    · exact prime_4621
    · exact prime_1141577299
  · decide

theorem prime_1735538222303313751 : Nat.Prime 1735538222303313751 := by
  apply certify 61 1735538222303313751 3 [2, 3, 3, 3, 3, 3, 5, 5, 5, 5, 7, 191, 4273527361]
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
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_191
    · exact prime_4273527361
  · decide

theorem prime_1742055648230821687 : Nat.Prime 1742055648230821687 := by
  apply certify 61 1742055648230821687 7 [2, 3, 7, 4670191, 8881331713]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_4670191
    · exact prime_8881331713
  · decide

theorem prime_1814658957668646007 : Nat.Prime 1814658957668646007 := by
  apply certify 61 1814658957668646007 5 [2, 3, 18191, 3354359, 4956529]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_18191
    · exact prime_3354359
    · exact prime_4956529
  · decide

theorem prime_1873662794612805433 : Nat.Prime 1873662794612805433 := by
  apply certify 61 1873662794612805433 5 [2, 2, 2, 3, 61, 12011, 106554351283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_61
    · exact prime_12011
    · exact prime_106554351283
  · decide

theorem prime_1969989344265475837 : Nat.Prime 1969989344265475837 := by
  apply certify 61 1969989344265475837 2 [2, 2, 3, 3, 193, 283533296526407]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_193
    · exact prime_283533296526407
  · decide

theorem prime_2040679257223195163 : Nat.Prime 2040679257223195163 := by
  apply certify 61 2040679257223195163 2 [2, 7, 31, 4702025938302293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_31
    · exact prime_4702025938302293
  · decide

theorem prime_2047216485670928051 : Nat.Prime 2047216485670928051 := by
  apply certify 61 2047216485670928051 6 [2, 5, 5, 97, 13171, 5387, 5949169]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_97
    · exact prime_13171
    · exact prime_5387
    · exact prime_5949169
  · decide

theorem prime_2067522742983213239 : Nat.Prime 2067522742983213239 := by
  apply certify 61 2067522742983213239 11 [2, 59, 641, 27334444895201]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_641
    · exact prime_27334444895201
  · decide

theorem prime_2089480776851300387 : Nat.Prime 2089480776851300387 := by
  apply certify 61 2089480776851300387 2 [2, 20509, 50940581619077]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_20509
    · exact prime_50940581619077
  · decide

theorem prime_2098977524486023879 : Nat.Prime 2098977524486023879 := by
  apply certify 61 2098977524486023879 3 [2, 3, 3, 4908811, 23755215361]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_4908811
    · exact prime_23755215361
  · decide

theorem prime_2101734723088052999 : Nat.Prime 2101734723088052999 := by
  apply certify 61 2101734723088052999 7 [2, 11, 71249, 1340838418841]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_71249
    · exact prime_1340838418841
  · decide

theorem prime_2212247850067723529 : Nat.Prime 2212247850067723529 := by
  apply certify 61 2212247850067723529 3 [2, 2, 2, 3371, 51901687, 1580533]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3371
    · exact prime_51901687
    · exact prime_1580533
  · decide

theorem prime_2220583998197457617 : Nat.Prime 2220583998197457617 := by
  apply certify 61 2220583998197457617 3 [2, 2, 2, 2, 10499, 7856507, 1682557]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_10499
    · exact prime_7856507
    · exact prime_1682557
  · decide

theorem prime_2293689497426987851 : Nat.Prime 2293689497426987851 := by
  apply certify 61 2293689497426987851 2 [2, 3, 3, 5, 5, 31, 71, 127, 11833, 1541003]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_31
    · exact prime_71
    · exact prime_127
    · exact prime_11833
    · exact prime_1541003
  · decide

theorem prime_2338970774912275351 : Nat.Prime 2338970774912275351 := by
  apply certify 62 2338970774912275351 3 [2, 3, 5, 5, 7, 11, 1301, 155655874097]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_1301
    · exact prime_155655874097
  · decide

theorem prime_2348843411595972919 : Nat.Prime 2348843411595972919 := by
  apply certify 62 2348843411595972919 3 [2, 3, 11, 61, 251, 146381, 15878953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_61
    · exact prime_251
    · exact prime_146381
    · exact prime_15878953
  · decide

theorem prime_2411701333481219231 : Nat.Prime 2411701333481219231 := by
  apply certify 62 2411701333481219231 7 [2, 5, 11, 11, 4144061, 480963383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_4144061
    · exact prime_480963383
  · decide

theorem prime_2474411353438578089 : Nat.Prime 2474411353438578089 := by
  apply certify 62 2474411353438578089 3 [2, 2, 2, 6301, 2294843, 21390427]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_6301
    · exact prime_2294843
    · exact prime_21390427
  · decide

theorem prime_2573021516084468731 : Nat.Prime 2573021516084468731 := by
  apply certify 62 2573021516084468731 2 [2, 3, 3, 5, 97, 139, 761, 2786311819]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_97
    · exact prime_139
    · exact prime_761
    · exact prime_2786311819
  · decide

theorem prime_2686732337210623591 : Nat.Prime 2686732337210623591 := by
  apply certify 62 2686732337210623591 12 [2, 3, 5, 7, 7, 19, 71, 173, 86509, 90529]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_71
    · exact prime_173
    · exact prime_86509
    · exact prime_90529
  · decide

theorem prime_2774902404293826467 : Nat.Prime 2774902404293826467 := by
  apply certify 62 2774902404293826467 2 [2, 11, 17, 2447, 3032090373997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_17
    · exact prime_2447
    · exact prime_3032090373997
  · decide

theorem prime_2793715311801405223 : Nat.Prime 2793715311801405223 := by
  apply certify 62 2793715311801405223 6 [2, 3, 3, 7, 7, 11, 11, 11, 17, 17, 67, 127, 271, 3571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_11
    · exact prime_17
    · exact prime_17
    · exact prime_67
    · exact prime_127
    · exact prime_271
    · exact prime_3571
  · decide

theorem prime_2801055339304128629 : Nat.Prime 2801055339304128629 := by
  apply certify 62 2801055339304128629 2 [2, 2, 37, 18926049589892761]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_37
    · exact prime_18926049589892761
  · decide

theorem prime_2821439470910134891 : Nat.Prime 2821439470910134891 := by
  apply certify 62 2821439470910134891 3 [2, 3, 5, 17, 59, 131, 151, 37997, 124753]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_59
    · exact prime_131
    · exact prime_151
    · exact prime_37997
    · exact prime_124753
  · decide

theorem prime_3123257039457507991 : Nat.Prime 3123257039457507991 := by
  apply certify 62 3123257039457507991 6 [2, 3, 3, 3, 5, 1123, 10300639950719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_1123
    · exact prime_10300639950719
  · decide

theorem prime_3150467123871543799 : Nat.Prime 3150467123871543799 := by
  apply certify 62 3150467123871543799 3 [2, 3, 7, 632459, 118602347341]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_632459
    · exact prime_118602347341
  · decide

theorem prime_3311766442254222209 : Nat.Prime 3311766442254222209 := by
  apply certify 62 3311766442254222209 3 [2, 2, 2, 2, 2, 2, 2, 2620129, 9874771559]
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
    · exact prime_2620129
    · exact prime_9874771559
  · decide

theorem prime_3687675585127597351 : Nat.Prime 3687675585127597351 := by
  apply certify 62 3687675585127597351 6 [2, 3, 3, 3, 3, 5, 5, 7, 67, 661, 1583, 1855421]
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
    · exact prime_67
    · exact prime_661
    · exact prime_1583
    · exact prime_1855421
  · decide

theorem prime_3793038680192375407 : Nat.Prime 3793038680192375407 := by
  apply certify 62 3793038680192375407 5 [2, 3, 13, 48628701028107377]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_48628701028107377
  · decide

theorem prime_3993574013715470563 : Nat.Prime 3993574013715470563 := by
  apply certify 62 3993574013715470563 11 [2, 3, 3, 7, 37, 9677, 88521492463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_37
    · exact prime_9677
    · exact prime_88521492463
  · decide

theorem prime_4004425917888738907 : Nat.Prime 4004425917888738907 := by
  apply certify 62 4004425917888738907 2 [2, 3, 4673, 37171, 3842279797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_4673
    · exact prime_37171
    · exact prime_3842279797
  · decide

theorem prime_4151604252635576251 : Nat.Prime 4151604252635576251 := by
  apply certify 62 4151604252635576251 2 [2, 3, 5, 5, 5, 5, 17, 29, 1563469, 1436311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_17
    · exact prime_29
    · exact prime_1563469
    · exact prime_1436311
  · decide

theorem prime_4167965790715487161 : Nat.Prime 4167965790715487161 := by
  apply certify 62 4167965790715487161 13 [2, 2, 2, 3, 5, 29, 29, 41299700661073]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29
    · exact prime_29
    · exact prime_41299700661073
  · decide

theorem prime_4229277999466814269 : Nat.Prime 4229277999466814269 := by
  apply certify 62 4229277999466814269 2 [2, 2, 3, 13, 607, 44663519615879]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_607
    · exact prime_44663519615879
  · decide

theorem prime_4380963968053940567 : Nat.Prime 4380963968053940567 := by
  apply certify 62 4380963968053940567 5 [2, 13, 168498614155920791]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_168498614155920791
  · decide

theorem prime_4393251604091939861 : Nat.Prime 4393251604091939861 := by
  apply certify 62 4393251604091939861 2 [2, 2, 5, 89, 153343, 16095412759]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_89
    · exact prime_153343
    · exact prime_16095412759
  · decide

theorem prime_4850944606631470961 : Nat.Prime 4850944606631470961 := by
  apply certify 63 4850944606631470961 3 [2, 2, 2, 2, 5, 23, 31, 47, 103, 197, 3709, 24043]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_23
    · exact prime_31
    · exact prime_47
    · exact prime_103
    · exact prime_197
    · exact prime_3709
    · exact prime_24043
  · decide

theorem prime_4906908775273010579 : Nat.Prime 4906908775273010579 := by
  apply certify 63 4906908775273010579 2 [2, 71, 863, 381739, 104891987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_71
    · exact prime_863
    · exact prime_381739
    · exact prime_104891987
  · decide

theorem prime_5117543556648413173 : Nat.Prime 5117543556648413173 := by
  apply certify 63 5117543556648413173 2 [2, 2, 3, 29, 971, 1229, 75853, 162457]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_971
    · exact prime_1229
    · exact prime_75853
    · exact prime_162457
  · decide

theorem prime_5126130226548351613 : Nat.Prime 5126130226548351613 := by
  apply certify 63 5126130226548351613 2 [2, 2, 3, 3, 3, 17, 37, 59, 137, 9335609027]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_37
    · exact prime_59
    · exact prime_137
    · exact prime_9335609027
  · decide

theorem prime_5177805211820509133 : Nat.Prime 5177805211820509133 := by
  apply certify 63 5177805211820509133 2 [2, 2, 23, 236333, 238140638137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_236333
    · exact prime_238140638137
  · decide

theorem prime_5221460859377791211 : Nat.Prime 5221460859377791211 := by
  apply certify 63 5221460859377791211 2 [2, 5, 7, 13, 37, 155077542601063]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_37
    · exact prime_155077542601063
  · decide

theorem prime_5767545136141953389 : Nat.Prime 5767545136141953389 := by
  apply certify 63 5767545136141953389 2 [2, 2, 7, 7, 7, 97, 2264569, 19137253]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_97
    · exact prime_2264569
    · exact prime_19137253
  · decide

theorem prime_5799615497943304963 : Nat.Prime 5799615497943304963 := by
  apply certify 63 5799615497943304963 2 [2, 3, 137, 409, 17117, 64483, 15629]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_137
    · exact prime_409
    · exact prime_17117
    · exact prime_64483
    · exact prime_15629
  · decide

theorem prime_5931801419307650503 : Nat.Prime 5931801419307650503 := by
  apply certify 63 5931801419307650503 6 [2, 3, 7, 11, 11, 17, 19, 3613677740357]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_17
    · exact prime_19
    · exact prime_3613677740357
  · decide

theorem prime_6102832975988827889 : Nat.Prime 6102832975988827889 := by
  apply certify 63 6102832975988827889 3 [2, 2, 2, 2, 10791049, 35346615607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_10791049
    · exact prime_35346615607
  · decide

theorem prime_6297305798017173031 : Nat.Prime 6297305798017173031 := by
  apply certify 63 6297305798017173031 3 [2, 3, 5, 7, 13, 17, 89, 197, 307, 25208593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_89
    · exact prime_197
    · exact prime_307
    · exact prime_25208593
  · decide

theorem prime_6664573008926679137 : Nat.Prime 6664573008926679137 := by
  apply certify 63 6664573008926679137 3 [2, 2, 2, 2, 2, 208267906528958723]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_208267906528958723
  · decide

theorem prime_6686839446832935179 : Nat.Prime 6686839446832935179 := by
  apply certify 63 6686839446832935179 2 [2, 37, 151, 2693, 222216281179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_151
    · exact prime_2693
    · exact prime_222216281179
  · decide

theorem prime_6805056449166015367 : Nat.Prime 6805056449166015367 := by
  apply certify 63 6805056449166015367 6 [2, 3, 3, 3, 3, 3, 3, 17, 274552426739531]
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
    · exact prime_17
    · exact prime_274552426739531
  · decide

theorem prime_7075165350572926147 : Nat.Prime 7075165350572926147 := by
  apply certify 63 7075165350572926147 5 [2, 3, 3, 3, 19, 61, 113047092809461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_19
    · exact prime_61
    · exact prime_113047092809461
  · decide

theorem prime_7213847935194647671 : Nat.Prime 7213847935194647671 := by
  apply certify 63 7213847935194647671 12 [2, 3, 5, 7, 7, 11, 11, 23, 1091, 1616261737]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_23
    · exact prime_1091
    · exact prime_1616261737
  · decide

theorem prime_7616775090047308469 : Nat.Prime 7616775090047308469 := by
  apply certify 63 7616775090047308469 2 [2, 2, 38953009, 48884382013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_38953009
    · exact prime_48884382013
  · decide

theorem prime_7735995447809745271 : Nat.Prime 7735995447809745271 := by
  apply certify 63 7735995447809745271 3 [2, 3, 5, 7, 7, 11, 19, 503, 11437, 4376959]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_503
    · exact prime_11437
    · exact prime_4376959
  · decide

theorem prime_8517601799325184219 : Nat.Prime 8517601799325184219 := by
  apply certify 63 8517601799325184219 2 [2, 3, 17, 827, 100974486086317]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_827
    · exact prime_100974486086317
  · decide

theorem prime_8759279735112384407 : Nat.Prime 8759279735112384407 := by
  apply certify 63 8759279735112384407 5 [2, 6581, 665497624609663]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_6581
    · exact prime_665497624609663
  · decide

theorem prime_8860997496381070951 : Nat.Prime 8860997496381070951 := by
  apply certify 63 8860997496381070951 3 [2, 3, 3, 5, 5, 7, 13, 17, 61, 208665164173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_61
    · exact prime_208665164173
  · decide

theorem prime_8981683562507842603 : Nat.Prime 8981683562507842603 := by
  apply certify 63 8981683562507842603 2 [2, 3, 3, 3, 3, 13, 41, 104019683164337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_41
    · exact prime_104019683164337
  · decide

theorem prime_9691294416355186933 : Nat.Prime 9691294416355186933 := by
  apply certify 64 9691294416355186933 5 [2, 2, 3, 11, 19403, 133391, 28366937]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_19403
    · exact prime_133391
    · exact prime_28366937
  · decide

theorem prime_10502535951218277751 : Nat.Prime 10502535951218277751 := by
  apply certify 64 10502535951218277751 3 [2, 3, 5, 5, 5, 7, 7, 7, 40826184455659]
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
    · exact prime_7
    · exact prime_40826184455659
  · decide

theorem prime_10764292868795639227 : Nat.Prime 10764292868795639227 := by
  apply certify 64 10764292868795639227 2 [2, 3, 149, 311, 9270383, 4176283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_149
    · exact prime_311
    · exact prime_9270383
    · exact prime_4176283
  · decide

theorem prime_11436666036278793077 : Nat.Prime 11436666036278793077 := by
  apply certify 64 11436666036278793077 2 [2, 2, 13, 397, 8334581, 66469409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_397
    · exact prime_8334581
    · exact prime_66469409
  · decide

theorem prime_11853699142610996633 : Nat.Prime 11853699142610996633 := by
  apply certify 64 11853699142610996633 3 [2, 2, 2, 13, 41, 283, 486391, 20195971]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_41
    · exact prime_283
    · exact prime_486391
    · exact prime_20195971
  · decide

theorem prime_11882942070095724223 : Nat.Prime 11882942070095724223 := by
  apply certify 64 11882942070095724223 3 [2, 3, 7, 49477, 1633817, 3499999]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_49477
    · exact prime_1633817
    · exact prime_3499999
  · decide

theorem prime_12283298914025568307 : Nat.Prime 12283298914025568307 := by
  apply certify 64 12283298914025568307 2 [2, 3, 2047216485670928051]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2047216485670928051
  · decide

theorem prime_12401132662693447529 : Nat.Prime 12401132662693447529 := by
  apply certify 64 12401132662693447529 3 [2, 2, 2, 48348877, 32061584033]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_48348877
    · exact prime_32061584033
  · decide

theorem prime_12629857886160631367 : Nat.Prime 12629857886160631367 := by
  apply certify 64 12629857886160631367 5 [2, 19, 47, 1597, 9281, 477108683]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_47
    · exact prime_1597
    · exact prime_9281
    · exact prime_477108683
  · decide

theorem prime_12796586497925450861 : Nat.Prime 12796586497925450861 := by
  apply certify 64 12796586497925450861 2 [2, 2, 5, 2311, 276862537817513]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_2311
    · exact prime_276862537817513
  · decide

theorem prime_13770699017732145497 : Nat.Prime 13770699017732145497 := by
  apply certify 64 13770699017732145497 3 [2, 2, 2, 7, 19, 34327, 377032257257]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_34327
    · exact prime_377032257257
  · decide

theorem prime_13771988507175261149 : Nat.Prime 13771988507175261149 := by
  apply certify 64 13771988507175261149 2 [2, 2, 83, 137, 436483, 693698359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_83
    · exact prime_137
    · exact prime_436483
    · exact prime_693698359
  · decide

theorem prime_13859341045387805687 : Nat.Prime 13859341045387805687 := by
  apply certify 64 13859341045387805687 5 [2, 29, 59, 67, 131, 461441317069]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_59
    · exact prime_67
    · exact prime_131
    · exact prime_461441317069
  · decide

theorem prime_14161494969527330279 : Nat.Prime 14161494969527330279 := by
  apply certify 64 14161494969527330279 14 [2, 7, 47, 439, 4211, 11642156879]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_47
    · exact prime_439
    · exact prime_4211
    · exact prime_11642156879
  · decide

theorem prime_14470208000887315387 : Nat.Prime 14470208000887315387 := by
  apply certify 64 14470208000887315387 3 [2, 3, 2411701333481219231]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2411701333481219231
  · decide

theorem prime_14864387779783823093 : Nat.Prime 14864387779783823093 := by
  apply certify 64 14864387779783823093 3 [2, 2, 7, 2591, 25609, 8000717981]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_2591
    · exact prime_25609
    · exact prime_8000717981
  · decide

theorem prime_15040950365941991863 : Nat.Prime 15040950365941991863 := by
  apply certify 64 15040950365941991863 5 [2, 3, 7, 7, 51159695122251673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_51159695122251673
  · decide

theorem prime_15150679173374966699 : Nat.Prime 15150679173374966699 := by
  apply certify 64 15150679173374966699 2 [2, 193, 25253, 66374393, 23417]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_193
    · exact prime_25253
    · exact prime_66374393
    · exact prime_23417
  · decide

theorem prime_15404664738257936969 : Nat.Prime 15404664738257936969 := by
  apply certify 64 15404664738257936969 3 [2, 2, 2, 71, 27120888623693551]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_71
    · exact prime_27120888623693551
  · decide

theorem prime_15757662718500455671 : Nat.Prime 15757662718500455671 := by
  apply certify 64 15757662718500455671 3 [2, 3, 5, 29166955591, 18008579]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_29166955591
    · exact prime_18008579
  · decide

theorem prime_16438241506384688941 : Nat.Prime 16438241506384688941 := by
  apply certify 64 16438241506384688941 2 [2, 2, 3, 3, 3, 5, 191, 159377947511971]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_191
    · exact prime_159377947511971
  · decide

theorem prime_16454336410253415733 : Nat.Prime 16454336410253415733 := by
  apply certify 64 16454336410253415733 2 [2, 2, 3, 34512061, 39730884251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_34512061
    · exact prime_39730884251
  · decide

theorem prime_17178643882402954129 : Nat.Prime 17178643882402954129 := by
  apply certify 64 17178643882402954129 11 [2, 2, 2, 2, 3, 3, 169069, 705606220373]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_169069
    · exact prime_705606220373
  · decide

theorem prime_17615904967202845397 : Nat.Prime 17615904967202845397 := by
  apply certify 64 17615904967202845397 2 [2, 2, 258613, 132233, 128781881]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_258613
    · exact prime_132233
    · exact prime_128781881
  · decide

theorem prime_18237100582270440401 : Nat.Prime 18237100582270440401 := by
  apply certify 64 18237100582270440401 3 [2, 2, 2, 2, 5, 5, 2243, 713309, 28496323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_2243
    · exact prime_713309
    · exact prime_28496323
  · decide

theorem prime_18677252606816366419 : Nat.Prime 18677252606816366419 := by
  apply certify 65 18677252606816366419 2 [2, 3, 17, 43, 617, 112807, 61181927]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_43
    · exact prime_617
    · exact prime_112807
    · exact prime_61181927
  · decide

theorem prime_18783400614593027617 : Nat.Prime 18783400614593027617 := by
  apply certify 65 18783400614593027617 5 [2, 2, 2, 2, 2, 3, 3, 3, 7, 421, 524257, 14071361]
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
    · exact prime_7
    · exact prime_421
    · exact prime_524257
    · exact prime_14071361
  · decide

theorem prime_18806528888400562711 : Nat.Prime 18806528888400562711 := by
  apply certify 65 18806528888400562711 6 [2, 3, 5, 19, 43, 71, 11079797, 975383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_43
    · exact prime_71
    · exact prime_11079797
    · exact prime_975383
  · decide

theorem prime_19545954161548827041 : Nat.Prime 19545954161548827041 := by
  apply certify 65 19545954161548827041 3 [2, 2, 2, 2, 2, 5, 7, 167, 104501465791001]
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
    · exact prime_167
    · exact prime_104501465791001
  · decide

theorem prime_19554516885141282697 : Nat.Prime 19554516885141282697 := by
  apply certify 65 19554516885141282697 5 [2, 2, 2, 3, 23, 149, 237750667312777]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_149
    · exact prime_237750667312777
  · decide

theorem prime_19789806456465004807 : Nat.Prime 19789806456465004807 := by
  apply certify 65 19789806456465004807 5 [2, 3, 7, 11, 1901, 22532918942713]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_1901
    · exact prime_22532918942713
  · decide

theorem prime_19985207919304008151 : Nat.Prime 19985207919304008151 := by
  apply certify 65 19985207919304008151 7 [2, 3, 3, 3, 3, 5, 5, 7, 11, 64085964147199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_64085964147199
  · decide

theorem prime_20581380787045851919 : Nat.Prime 20581380787045851919 := by
  apply certify 65 20581380787045851919 3 [2, 3, 3, 1639927, 697232281513]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1639927
    · exact prime_697232281513
  · decide

theorem prime_20800489376851658167 : Nat.Prime 20800489376851658167 := by
  apply certify 65 20800489376851658167 3 [2, 3, 7, 11, 23, 263, 31649, 235173293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_263
    · exact prime_31649
    · exact prime_235173293
  · decide

theorem prime_21828203480777442851 : Nat.Prime 21828203480777442851 := by
  apply certify 65 21828203480777442851 6 [2, 5, 5, 19, 103, 223078216461701]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_19
    · exact prime_103
    · exact prime_223078216461701
  · decide

theorem prime_21948665651907320981 : Nat.Prime 21948665651907320981 := by
  apply certify 65 21948665651907320981 3 [2, 2, 5, 197, 5570727322819117]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_197
    · exact prime_5570727322819117
  · decide

theorem prime_22071387075532899211 : Nat.Prime 22071387075532899211 := by
  apply certify 65 22071387075532899211 2 [2, 3, 3, 5, 107, 1021, 201623, 11133649]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_107
    · exact prime_1021
    · exact prime_201623
    · exact prime_11133649
  · decide

theorem prime_22858364037664364117 : Nat.Prime 22858364037664364117 := by
  apply certify 65 22858364037664364117 2 [2, 2, 19, 383, 1770851, 443456227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_383
    · exact prime_1770851
    · exact prime_443456227
  · decide

theorem prime_23089337754377793277 : Nat.Prime 23089337754377793277 := by
  apply certify 65 23089337754377793277 2 [2, 2, 3, 7, 274873068504497539]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_274873068504497539
  · decide

theorem prime_26339710978324386007 : Nat.Prime 26339710978324386007 := by
  apply certify 65 26339710978324386007 3 [2, 3, 7, 13, 23, 42407, 49459870651]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_42407
    · exact prime_49459870651
  · decide

theorem prime_26651266914570356423 : Nat.Prime 26651266914570356423 := by
  apply certify 65 26651266914570356423 5 [2, 7, 13, 17, 17, 53, 103, 92818711171]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_17
    · exact prime_53
    · exact prime_103
    · exact prime_92818711171
  · decide

theorem prime_28322989939054660559 : Nat.Prime 28322989939054660559 := by
  apply certify 65 28322989939054660559 13 [2, 14161494969527330279]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_14161494969527330279
  · decide

theorem prime_30825297048323688077 : Nat.Prime 30825297048323688077 := by
  apply certify 65 30825297048323688077 2 [2, 2, 2447, 34629281, 90943117]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2447
    · exact prime_34629281
    · exact prime_90943117
  · decide

theorem prime_31632627623354107057 : Nat.Prime 31632627623354107057 := by
  apply certify 65 31632627623354107057 10 [2, 2, 2, 2, 3, 3, 3, 3, 7, 2880443, 1210522711]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_2880443
    · exact prime_1210522711
  · decide

theorem prime_37409207209050596987 : Nat.Prime 37409207209050596987 := by
  apply certify 66 37409207209050596987 2 [2, 11, 17, 100024618206017639]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_17
    · exact prime_100024618206017639
  · decide

theorem prime_38788703603025839143 : Nat.Prime 38788703603025839143 := by
  apply certify 66 38788703603025839143 3 [2, 3, 61, 173, 70139, 8734106971]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_61
    · exact prime_173
    · exact prime_70139
    · exact prime_8734106971
  · decide

theorem prime_40069803349324319411 : Nat.Prime 40069803349324319411 := by
  apply certify 66 40069803349324319411 2 [2, 5, 7, 61, 9384028887429583]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_61
    · exact prime_9384028887429583
  · decide

theorem prime_40242330594430963963 : Nat.Prime 40242330594430963963 := by
  apply certify 66 40242330594430963963 2 [2, 3, 29, 231277762036959563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_231277762036959563
  · decide

theorem prime_45158640934164462281 : Nat.Prime 45158640934164462281 := by
  apply certify 66 45158640934164462281 3 [2, 2, 2, 5, 17, 19, 147377, 23716392967]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_19
    · exact prime_147377
    · exact prime_23716392967
  · decide

theorem prime_47024341637770447603 : Nat.Prime 47024341637770447603 := by
  apply certify 66 47024341637770447603 3 [2, 3, 1997145127, 3924296821]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1997145127
    · exact prime_3924296821
  · decide

theorem prime_48366252096238263211 : Nat.Prime 48366252096238263211 := by
  apply certify 66 48366252096238263211 10 [2, 3, 5, 60449, 57557, 463376399]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_60449
    · exact prime_57557
    · exact prime_463376399
  · decide

theorem prime_48429326283706984309 : Nat.Prime 48429326283706984309 := by
  apply certify 66 48429326283706984309 2 [2, 2, 3, 7, 11, 251, 349, 571, 1019, 1028317]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_251
    · exact prime_349
    · exact prime_571
    · exact prime_1019
    · exact prime_1028317
  · decide

theorem prime_53936777476112085127 : Nat.Prime 53936777476112085127 := by
  apply certify 66 53936777476112085127 5 [2, 3, 3, 3, 11, 11, 13, 229, 331, 8377202947]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_13
    · exact prime_229
    · exact prime_331
    · exact prime_8377202947
  · decide

theorem prime_54264588247384760827 : Nat.Prime 54264588247384760827 := by
  apply certify 66 54264588247384760827 2 [2, 3, 3, 7, 67, 7486561, 858595873]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_67
    · exact prime_7486561
    · exact prime_858595873
  · decide

theorem prime_55563471746040239351 : Nat.Prime 55563471746040239351 := by
  apply certify 66 55563471746040239351 13 [2, 5, 5, 29, 169733, 225764204291]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_29
    · exact prime_169733
    · exact prime_225764204291
  · decide

theorem prime_56134126234998072179 : Nat.Prime 56134126234998072179 := by
  apply certify 66 56134126234998072179 2 [2, 26730413, 1050004843453]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_26730413
    · exact prime_1050004843453
  · decide

theorem prime_56229803597367295237 : Nat.Prime 56229803597367295237 := by
  apply certify 66 56229803597367295237 6 [2, 2, 3, 3, 11, 19, 29, 29, 31, 263, 1089944393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_19
    · exact prime_29
    · exact prime_29
    · exact prime_31
    · exact prime_263
    · exact prime_1089944393
  · decide

theorem prime_56266190291154754003 : Nat.Prime 56266190291154754003 := by
  apply certify 66 56266190291154754003 2 [2, 3, 103, 3163, 61141, 470790083]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_103
    · exact prime_3163
    · exact prime_61141
    · exact prime_470790083
  · decide

theorem prime_57112728082816595863 : Nat.Prime 57112728082816595863 := by
  apply certify 66 57112728082816595863 3 [2, 3, 5521657381, 1723900517]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5521657381
    · exact prime_1723900517
  · decide

theorem prime_57200454557750813167 : Nat.Prime 57200454557750813167 := by
  apply certify 66 57200454557750813167 5 [2, 3, 3, 3, 11, 13, 37, 53, 101, 37399923623]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_37
    · exact prime_53
    · exact prime_101
    · exact prime_37399923623
  · decide

theorem prime_58950535283298177751 : Nat.Prime 58950535283298177751 := by
  apply certify 66 58950535283298177751 3 [2, 3, 3, 3, 3, 3, 5, 5, 5, 7, 11, 331, 38073495571]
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
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_331
    · exact prime_38073495571
  · decide

theorem prime_59397029500925295407 : Nat.Prime 59397029500925295407 := by
  apply certify 66 59397029500925295407 5 [2, 227, 2033263, 64345075603]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_227
    · exact prime_2033263
    · exact prime_64345075603
  · decide

theorem prime_59666238269973818407 : Nat.Prime 59666238269973818407 := by
  apply certify 66 59666238269973818407 6 [2, 3, 3, 3, 3, 3, 7, 11, 23, 283, 244955611097]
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
    · exact prime_23
    · exact prime_283
    · exact prime_244955611097
  · decide

theorem prime_59821972232624008471 : Nat.Prime 59821972232624008471 := by
  apply certify 66 59821972232624008471 12 [2, 3, 3, 3, 5, 7, 17, 47, 67, 211, 823, 3404827]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_47
    · exact prime_67
    · exact prime_211
    · exact prime_823
    · exact prime_3404827
  · decide

theorem prime_62468772070988286559 : Nat.Prime 62468772070988286559 := by
  apply certify 66 62468772070988286559 21 [2, 3, 3, 23, 29, 43, 59, 2050898478989]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_23
    · exact prime_29
    · exact prime_43
    · exact prime_59
    · exact prime_2050898478989
  · decide

theorem prime_64261371870497632267 : Nat.Prime 64261371870497632267 := by
  apply certify 66 64261371870497632267 2 [2, 3, 3, 293, 165523, 73612491683]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_293
    · exact prime_165523
    · exact prime_73612491683
  · decide

theorem prime_64818134063950794343 : Nat.Prime 64818134063950794343 := by
  apply certify 66 64818134063950794343 6 [2, 3, 7349, 1469998958224493]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7349
    · exact prime_1469998958224493
  · decide

theorem prime_66285986590562324071 : Nat.Prime 66285986590562324071 := by
  apply certify 66 66285986590562324071 6 [2, 3, 5, 6577, 3962557, 84780721]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_6577
    · exact prime_3962557
    · exact prime_84780721
  · decide

theorem prime_70600109024128398719 : Nat.Prime 70600109024128398719 := by
  apply certify 66 70600109024128398719 7 [2, 31, 89, 157, 761, 13781, 7770673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_89
    · exact prime_157
    · exact prime_761
    · exact prime_13781
    · exact prime_7770673
  · decide

theorem prime_75144281388364320479 : Nat.Prime 75144281388364320479 := by
  apply certify 67 75144281388364320479 7 [2, 29, 31, 43, 173, 1523, 3688856713]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_31
    · exact prime_43
    · exact prime_173
    · exact prime_1523
    · exact prime_3688856713
  · decide

theorem prime_76887285562804597591 : Nat.Prime 76887285562804597591 := by
  apply certify 67 76887285562804597591 3 [2, 3, 5, 4463, 34747, 16526811473]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_4463
    · exact prime_34747
    · exact prime_16526811473
  · decide

theorem prime_79941023935108474213 : Nat.Prime 79941023935108474213 := by
  apply certify 67 79941023935108474213 2 [2, 2, 3, 3, 2220583998197457617]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_2220583998197457617
  · decide

theorem prime_81454499802226210927 : Nat.Prime 81454499802226210927 := by
  apply certify 67 81454499802226210927 3 [2, 3, 7, 7, 7, 1221641, 32398590067]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_1221641
    · exact prime_32398590067
  · decide

theorem prime_83455458140060792551 : Nat.Prime 83455458140060792551 := by
  apply certify 67 83455458140060792551 6 [2, 3, 3, 3, 5, 5, 29, 2131684754535397]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_29
    · exact prime_2131684754535397
  · decide

theorem prime_91767701463410962043 : Nat.Prime 91767701463410962043 := by
  apply certify 67 91767701463410962043 2 [2, 23873, 1921997684903677]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23873
    · exact prime_1921997684903677
  · decide

theorem prime_94943695649766060439 : Nat.Prime 94943695649766060439 := by
  apply certify 67 94943695649766060439 3 [2, 3, 3, 3, 3, 11, 17, 6954391, 450661447]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_17
    · exact prime_6954391
    · exact prime_450661447
  · decide

theorem prime_95843142328875951839 : Nat.Prime 95843142328875951839 := by
  apply certify 67 95843142328875951839 7 [2, 29, 137, 12061810008668003]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_137
    · exact prime_12061810008668003
  · decide

theorem prime_100021188691914325909 : Nat.Prime 100021188691914325909 := by
  apply certify 67 100021188691914325909 2 [2, 2, 3, 43, 1433, 86243, 1568455727]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_1433
    · exact prime_86243
    · exact prime_1568455727
  · decide

theorem prime_100259237779381578151 : Nat.Prime 100259237779381578151 := by
  apply certify 67 100259237779381578151 3 [2, 3, 3, 3, 3, 5, 5, 11, 11, 251, 815098855913]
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
    · exact prime_11
    · exact prime_11
    · exact prime_251
    · exact prime_815098855913
  · decide

theorem prime_100285460118148399421 : Nat.Prime 100285460118148399421 := by
  apply certify 67 100285460118148399421 2 [2, 2, 5, 421, 11910387187428551]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_421
    · exact prime_11910387187428551
  · decide

theorem prime_100622942063430127421 : Nat.Prime 100622942063430127421 := by
  apply certify 67 100622942063430127421 2 [2, 2, 5, 31, 241, 8009, 84083345989]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_241
    · exact prime_8009
    · exact prime_84083345989
  · decide

theorem prime_108224123678403106217 : Nat.Prime 108224123678403106217 := by
  apply certify 67 108224123678403106217 3 [2, 2, 2, 17, 271, 7189423, 408433957]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_271
    · exact prime_7189423
    · exact prime_408433957
  · decide

theorem prime_116305234439305531439 : Nat.Prime 116305234439305531439 := by
  apply certify 67 116305234439305531439 7 [2, 7, 7, 13, 37, 38351, 64335609001]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_37
    · exact prime_38351
    · exact prime_64335609001
  · decide

theorem prime_117223069928514017287 : Nat.Prime 117223069928514017287 := by
  apply certify 67 117223069928514017287 3 [2, 3, 7, 13, 13, 19, 10177, 85409016389]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_19
    · exact prime_10177
    · exact prime_85409016389
  · decide

theorem prime_120059863995725961661 : Nat.Prime 120059863995725961661 := by
  apply certify 67 120059863995725961661 6 [2, 2, 3, 3, 5, 139, 4798555715256833]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_139
    · exact prime_4798555715256833
  · decide

theorem prime_121042597665609565861 : Nat.Prime 121042597665609565861 := by
  apply certify 67 121042597665609565861 7 [2, 2, 3, 5, 181, 117186833, 95110747]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_181
    · exact prime_117186833
    · exact prime_95110747
  · decide

theorem prime_121601009648168192011 : Nat.Prime 121601009648168192011 := by
  apply certify 67 121601009648168192011 7 [2, 3, 5, 11, 368487908024752097]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_368487908024752097
  · decide

theorem prime_126177004717924743151 : Nat.Prime 126177004717924743151 := by
  apply certify 67 126177004717924743151 3 [2, 3, 5, 5, 19, 31, 61, 4173973, 5609113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_19
    · exact prime_31
    · exact prime_61
    · exact prime_4173973
    · exact prime_5609113
  · decide

theorem prime_130606227068885073031 : Nat.Prime 130606227068885073031 := by
  apply certify 67 130606227068885073031 6 [2, 3, 5, 7, 7, 43, 53, 53, 73, 101, 99765899]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_43
    · exact prime_53
    · exact prime_53
    · exact prime_73
    · exact prime_101
    · exact prime_99765899
  · decide

theorem prime_135700780671177237013 : Nat.Prime 135700780671177237013 := by
  apply certify 67 135700780671177237013 5 [2, 2, 3, 7, 7, 7, 38186191, 863377327]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_38186191
    · exact prime_863377327
  · decide

theorem prime_153413503913191841519 : Nat.Prime 153413503913191841519 := by
  apply certify 68 153413503913191841519 7 [2, 31, 2474411353438578089]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_2474411353438578089
  · decide

theorem prime_157986443081379363751 : Nat.Prime 157986443081379363751 := by
  apply certify 68 157986443081379363751 3 [2, 3, 3, 3, 5, 5, 5, 5, 13, 13, 1289, 9439, 2276567]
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
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_1289
    · exact prime_9439
    · exact prime_2276567
  · decide

theorem prime_164165572132599351649 : Nat.Prime 164165572132599351649 := by
  apply certify 68 164165572132599351649 7 [2, 2, 2, 2, 2, 3, 29, 23197, 2542032104401]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_29
    · exact prime_23197
    · exact prime_2542032104401
  · decide

theorem prime_174616265074492631963 : Nat.Prime 174616265074492631963 := by
  apply certify 68 174616265074492631963 2 [2, 11, 13, 47, 331, 3884689, 10102679]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_13
    · exact prime_47
    · exact prime_331
    · exact prime_3884689
    · exact prime_10102679
  · decide

theorem prime_176224158224299716413 : Nat.Prime 176224158224299716413 := by
  apply certify 68 176224158224299716413 2 [2, 2, 7, 19, 23, 31, 1289, 360422060563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_23
    · exact prime_31
    · exact prime_1289
    · exact prime_360422060563
  · decide

theorem prime_183234323597553743521 : Nat.Prime 183234323597553743521 := by
  apply certify 68 183234323597553743521 11 [2, 2, 2, 2, 2, 3, 5, 59, 59, 997, 23539, 4672813]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_59
    · exact prime_59
    · exact prime_997
    · exact prime_23539
    · exact prime_4672813
  · decide

theorem prime_201633203448005028793 : Nat.Prime 201633203448005028793 := by
  apply certify 68 201633203448005028793 5 [2, 2, 2, 3, 113644441, 73926919813]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_113644441
    · exact prime_73926919813
  · decide

theorem prime_203154462190938371639 : Nat.Prime 203154462190938371639 := by
  apply certify 68 203154462190938371639 13 [2, 7, 17, 6841, 83417, 1495805933]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_6841
    · exact prime_83417
    · exact prime_1495805933
  · decide

theorem prime_218760969523324429111 : Nat.Prime 218760969523324429111 := by
  apply certify 68 218760969523324429111 7 [2, 3, 5, 7, 13, 43, 1863540076014349]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_43
    · exact prime_1863540076014349
  · decide

theorem prime_226001716156121790749 : Nat.Prime 226001716156121790749 := by
  apply certify 68 226001716156121790749 2 [2, 2, 67, 8404403801, 100339061]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_67
    · exact prime_8404403801
    · exact prime_100339061
  · decide

theorem prime_226104358841234480839 : Nat.Prime 226104358841234480839 := by
  apply certify 68 226104358841234480839 3 [2, 3, 7, 11, 67, 2436979, 2997370093]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_67
    · exact prime_2436979
    · exact prime_2997370093
  · decide

theorem prime_232129723931981860819 : Nat.Prime 232129723931981860819 := by
  apply certify 68 232129723931981860819 3 [2, 3, 15329, 2523862438645507]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_15329
    · exact prime_2523862438645507
  · decide

theorem prime_232612697530534518583 : Nat.Prime 232612697530534518583 := by
  apply certify 68 232612697530534518583 5 [2, 3, 7, 11, 23, 31, 1607, 509699, 862129]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_31
    · exact prime_1607
    · exact prime_509699
    · exact prime_862129
  · decide

theorem prime_240986270058284790601 : Nat.Prime 240986270058284790601 := by
  apply certify 68 240986270058284790601 17 [2, 2, 2, 3, 5, 5, 11, 2579, 483389, 29288711]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_2579
    · exact prime_483389
    · exact prime_29288711
  · decide

theorem prime_252869707772917995493 : Nat.Prime 252869707772917995493 := by
  apply certify 68 252869707772917995493 2 [2, 2, 3, 3, 57255377, 122681203361]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_57255377
    · exact prime_122681203361
  · decide

theorem prime_262816263266038479271 : Nat.Prime 262816263266038479271 := by
  apply certify 68 262816263266038479271 3 [2, 3, 3, 5, 7, 13, 19, 1171, 275593, 5233469]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_1171
    · exact prime_275593
    · exact prime_5233469
  · decide

theorem prime_291839365309429778069 : Nat.Prime 291839365309429778069 := by
  apply certify 68 291839365309429778069 2 [2, 2, 107, 10789, 188249, 335726971]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_107
    · exact prime_10789
    · exact prime_188249
    · exact prime_335726971
  · decide

theorem prime_314659924030358133589 : Nat.Prime 314659924030358133589 := by
  apply certify 69 314659924030358133589 2 [2, 2, 3, 3, 1583, 5521511967964451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_1583
    · exact prime_5521511967964451
  · decide

theorem prime_322018927127248889509 : Nat.Prime 322018927127248889509 := by
  apply certify 69 322018927127248889509 2 [2, 2, 3, 20190017, 1329117781027]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_20190017
    · exact prime_1329117781027
  · decide

theorem prime_322225404016534123727 : Nat.Prime 322225404016534123727 := by
  apply certify 69 322225404016534123727 5 [2, 29, 2549, 59843947, 36420149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_2549
    · exact prime_59843947
    · exact prime_36420149
  · decide

theorem prime_324781559758091032907 : Nat.Prime 324781559758091032907 := by
  apply certify 69 324781559758091032907 2 [2, 97, 1674131751330366149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_97
    · exact prime_1674131751330366149
  · decide

theorem prime_325664624176170418859 : Nat.Prime 325664624176170418859 := by
  apply certify 69 325664624176170418859 2 [2, 29, 2207, 5419, 469484336597]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_2207
    · exact prime_5419
    · exact prime_469484336597
  · decide

theorem prime_350345192047806004639 : Nat.Prime 350345192047806004639 := by
  apply certify 69 350345192047806004639 6 [2, 3, 1447, 105373, 84121, 4552423]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1447
    · exact prime_105373
    · exact prime_84121
    · exact prime_4552423
  · decide

theorem prime_352288864311088653673 : Nat.Prime 352288864311088653673 := by
  apply certify 69 352288864311088653673 5 [2, 2, 2, 3, 31, 26213471, 18063481103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_26213471
    · exact prime_18063481103
  · decide

theorem prime_354973794347723714633 : Nat.Prime 354973794347723714633 := by
  apply certify 69 354973794347723714633 3 [2, 2, 2, 7, 41, 176213, 877377441659]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_41
    · exact prime_176213
    · exact prime_877377441659
  · decide

theorem prime_378915953470893528959 : Nat.Prime 378915953470893528959 := by
  apply certify 69 378915953470893528959 11 [2, 29, 101, 101, 1171, 546909232081]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_101
    · exact prime_101
    · exact prime_1171
    · exact prime_546909232081
  · decide

theorem prime_394323930080410328071 : Nat.Prime 394323930080410328071 := by
  apply certify 69 394323930080410328071 12 [2, 3, 5, 109821947, 119685831127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_109821947
    · exact prime_119685831127
  · decide

theorem prime_413120970531964364911 : Nat.Prime 413120970531964364911 := by
  apply certify 69 413120970531964364911 3 [2, 3, 5, 13770699017732145497]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13770699017732145497
  · decide

theorem prime_452075709777470566327 : Nat.Prime 452075709777470566327 := by
  apply certify 69 452075709777470566327 3 [2, 3, 3, 3, 3, 7, 11, 17, 43, 49577891895029]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_43
    · exact prime_49577891895029
  · decide

theorem prime_452572485476145883679 : Nat.Prime 452572485476145883679 := by
  apply certify 69 452572485476145883679 17 [2, 281, 1061, 3181, 23761, 10041719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_281
    · exact prime_1061
    · exact prime_3181
    · exact prime_23761
    · exact prime_10041719
  · decide

theorem prime_487135030259080780711 : Nat.Prime 487135030259080780711 := by
  apply certify 69 487135030259080780711 3 [2, 3, 5, 7, 7, 67, 4946035437700079]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_67
    · exact prime_4946035437700079
  · decide

theorem prime_487836875376814506871 : Nat.Prime 487836875376814506871 := by
  apply certify 69 487836875376814506871 15 [2, 3, 5, 23, 67, 149, 1783, 13697, 2899931]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_67
    · exact prime_149
    · exact prime_1783
    · exact prime_13697
    · exact prime_2899931
  · decide

theorem prime_495193659079869496651 : Nat.Prime 495193659079869496651 := by
  apply certify 69 495193659079869496651 3 [2, 3, 5, 5, 23, 37, 191, 20310512796971]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_23
    · exact prime_37
    · exact prime_191
    · exact prime_20310512796971
  · decide

theorem prime_505596261591354580037 : Nat.Prime 505596261591354580037 := by
  apply certify 69 505596261591354580037 3 [2, 2, 13, 13, 37, 3057547, 6611230399]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_13
    · exact prime_37
    · exact prime_3057547
    · exact prime_6611230399
  · decide

theorem prime_510480414831684468433 : Nat.Prime 510480414831684468433 := by
  apply certify 69 510480414831684468433 10 [2, 2, 2, 2, 3, 337, 20032487, 1575335561]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_337
    · exact prime_20032487
    · exact prime_1575335561
  · decide

theorem prime_520757096437633146283 : Nat.Prime 520757096437633146283 := by
  apply certify 69 520757096437633146283 2 [2, 3, 3, 19, 59, 25808162178493069]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_19
    · exact prime_59
    · exact prime_25808162178493069
  · decide

theorem prime_541834198073254791907 : Nat.Prime 541834198073254791907 := by
  apply certify 69 541834198073254791907 5 [2, 3, 41, 353, 6239597849711587]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_353
    · exact prime_6239597849711587
  · decide

theorem prime_546095825851833069751 : Nat.Prime 546095825851833069751 := by
  apply certify 69 546095825851833069751 3 [2, 3, 3, 3, 5, 5, 5, 7, 11557583615911811]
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
    · exact prime_7
    · exact prime_11557583615911811
  · decide

theorem prime_552034350217958730151 : Nat.Prime 552034350217958730151 := by
  apply certify 69 552034350217958730151 3 [2, 3, 5, 5, 7, 53, 11423, 868401883997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_53
    · exact prime_11423
    · exact prime_868401883997
  · decide

theorem prime_558772670271668349331 : Nat.Prime 558772670271668349331 := by
  apply certify 69 558772670271668349331 2 [2, 3, 3, 3, 5, 3436877417, 602153687]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_3436877417
    · exact prime_602153687
  · decide

theorem prime_560180997101389150217 : Nat.Prime 560180997101389150217 := by
  apply certify 69 560180997101389150217 3 [2, 2, 2, 383, 461, 886307, 447460297]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_383
    · exact prime_461
    · exact prime_886307
    · exact prime_447460297
  · decide

theorem prime_564330749533209281101 : Nat.Prime 564330749533209281101 := by
  apply certify 69 564330749533209281101 2 [2, 2, 3, 5, 5, 71, 26494401386535647]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_71
    · exact prime_26494401386535647
  · decide

theorem prime_579400743843713189161 : Nat.Prime 579400743843713189161 := by
  apply certify 69 579400743843713189161 69 [2, 2, 2, 3, 3, 5, 7, 2008079, 114497950577]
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
    · exact prime_2008079
    · exact prime_114497950577
  · decide

theorem prime_640468309615931091751 : Nat.Prime 640468309615931091751 := by
  apply certify 70 640468309615931091751 6 [2, 3, 5, 5, 5, 7, 13, 9384151056643679]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_9384151056643679
  · decide

theorem prime_650531395767828502673 : Nat.Prime 650531395767828502673 := by
  apply certify 70 650531395767828502673 3 [2, 2, 2, 2, 281, 15054157, 9611374901]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_281
    · exact prime_15054157
    · exact prime_9611374901
  · decide

theorem prime_700822004278969851127 : Nat.Prime 700822004278969851127 := by
  apply certify 70 700822004278969851127 3 [2, 3, 2657, 43960732924286153]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2657
    · exact prime_43960732924286153
  · decide

theorem prime_701901827477550828577 : Nat.Prime 701901827477550828577 := by
  apply certify 70 701901827477550828577 10 [2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 2087, 13331, 1390458907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_2087
    · exact prime_13331
    · exact prime_1390458907
  · decide

theorem prime_713916778817032757893 : Nat.Prime 713916778817032757893 := by
  apply certify 70 713916778817032757893 2 [2, 2, 3, 3, 181, 181, 16617907, 36426011]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_181
    · exact prime_181
    · exact prime_16617907
    · exact prime_36426011
  · decide

theorem prime_742637654055870282551 : Nat.Prime 742637654055870282551 := by
  apply certify 70 742637654055870282551 7 [2, 5, 5, 61, 1481, 1553, 105864563687]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_61
    · exact prime_1481
    · exact prime_1553
    · exact prime_105864563687
  · decide

theorem prime_820282121383881954179 : Nat.Prime 820282121383881954179 := by
  apply certify 70 820282121383881954179 2 [2, 151, 257, 54214441, 194943247]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_151
    · exact prime_257
    · exact prime_54214441
    · exact prime_194943247
  · decide

theorem prime_860529870408149636311 : Nat.Prime 860529870408149636311 := by
  apply certify 70 860529870408149636311 3 [2, 3, 3, 5, 7, 11, 239713, 518013559859]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_239713
    · exact prime_518013559859
  · decide

theorem prime_880488303439697223587 : Nat.Prime 880488303439697223587 := by
  apply certify 70 880488303439697223587 2 [2, 7, 43, 277, 5280163015218209]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_43
    · exact prime_277
    · exact prime_5280163015218209
  · decide

theorem prime_885893768005050416903 : Nat.Prime 885893768005050416903 := by
  apply certify 70 885893768005050416903 5 [2, 257591, 1719574379549461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_257591
    · exact prime_1719574379549461
  · decide

theorem prime_893160283796818525051 : Nat.Prime 893160283796818525051 := by
  apply certify 70 893160283796818525051 2 [2, 3, 5, 5, 23, 491, 527264844769219]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_23
    · exact prime_491
    · exact prime_527264844769219
  · decide

theorem prime_963615439352945432519 : Nat.Prime 963615439352945432519 := by
  apply certify 70 963615439352945432519 7 [2, 17, 420569, 67388777035883]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_420569
    · exact prime_67388777035883
  · decide

theorem prime_1011624297117054776381 : Nat.Prime 1011624297117054776381 := by
  apply certify 70 1011624297117054776381 3 [2, 2, 5, 41, 362393, 3404282552963]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_41
    · exact prime_362393
    · exact prime_3404282552963
  · decide

theorem prime_1018376254120523551189 : Nat.Prime 1018376254120523551189 := by
  apply certify 70 1018376254120523551189 2 [2, 2, 3, 13, 17, 6337, 60596987914387]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_17
    · exact prime_6337
    · exact prime_60596987914387
  · decide

theorem prime_1029412456728013918619 : Nat.Prime 1029412456728013918619 := by
  apply certify 70 1029412456728013918619 2 [2, 1085863, 18021281, 26302603]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_1085863
    · exact prime_18021281
    · exact prime_26302603
  · decide

theorem prime_1039624558992576589391 : Nat.Prime 1039624558992576589391 := by
  apply certify 70 1039624558992576589391 7 [2, 5, 31, 45757, 73292121635017]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_31
    · exact prime_45757
    · exact prime_73292121635017
  · decide

theorem prime_1084193519336124939463 : Nat.Prime 1084193519336124939463 := by
  apply certify 70 1084193519336124939463 5 [2, 3, 7, 19, 127, 3251, 3290661614497]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_127
    · exact prime_3251
    · exact prime_3290661614497
  · decide

theorem prime_1089633262474444259893 : Nat.Prime 1089633262474444259893 := by
  apply certify 70 1089633262474444259893 2 [2, 2, 3, 19, 29, 42934679, 3838303279]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_29
    · exact prime_42934679
    · exact prime_3838303279
  · decide

theorem prime_1108375613084754483311 : Nat.Prime 1108375613084754483311 := by
  apply certify 70 1108375613084754483311 26 [2, 5, 22859, 13675399, 354559991]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_22859
    · exact prime_13675399
    · exact prime_354559991
  · decide

theorem prime_1142940884125050194887 : Nat.Prime 1142940884125050194887 := by
  apply certify 70 1142940884125050194887 5 [2, 3, 3, 13, 17, 41, 7007694049743407]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_17
    · exact prime_41
    · exact prime_7007694049743407
  · decide

theorem prime_1151803548717739101311 : Nat.Prime 1151803548717739101311 := by
  apply certify 70 1151803548717739101311 7 [2, 5, 7, 16454336410253415733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_16454336410253415733
  · decide

theorem prime_1222558112720582617351 : Nat.Prime 1222558112720582617351 := by
  apply certify 71 1222558112720582617351 3 [2, 3, 5, 5, 7, 23, 76988537, 657546257]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_76988537
    · exact prime_657546257
  · decide

theorem prime_1241523748166430924119 : Nat.Prime 1241523748166430924119 := by
  apply certify 71 1241523748166430924119 7 [2, 7, 7, 11, 92295743, 12478276367]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_92295743
    · exact prime_12478276367
  · decide

theorem prime_1317873680289149892677 : Nat.Prime 1317873680289149892677 := by
  apply certify 71 1317873680289149892677 2 [2, 2, 11617, 28360886637883057]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11617
    · exact prime_28360886637883057
  · decide

theorem prime_1416434004848701018951 : Nat.Prime 1416434004848701018951 := by
  apply certify 71 1416434004848701018951 7 [2, 3, 5, 5, 7, 11, 43, 89, 32044676972767]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_43
    · exact prime_89
    · exact prime_32044676972767
  · decide

theorem prime_1641470860204328187667 : Nat.Prime 1641470860204328187667 := by
  apply certify 71 1641470860204328187667 2 [2, 3, 3, 331, 275507025881894627]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_331
    · exact prime_275507025881894627
  · decide

theorem prime_1645533270332745363433 : Nat.Prime 1645533270332745363433 := by
  apply certify 71 1645533270332745363433 5 [2, 2, 2, 3, 3, 3, 41, 185809989874971247]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_41
    · exact prime_185809989874971247
  · decide

theorem prime_1666904152381207180531 : Nat.Prime 1666904152381207180531 := by
  apply certify 71 1666904152381207180531 2 [2, 3, 5, 55563471746040239351]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_55563471746040239351
  · decide

theorem prime_1676611243810326957751 : Nat.Prime 1676611243810326957751 := by
  apply certify 71 1676611243810326957751 3 [2, 3, 3, 3, 3, 5, 5, 5, 19, 59581, 73138484609]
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
    · exact prime_5
    · exact prime_19
    · exact prime_59581
    · exact prime_73138484609
  · decide

theorem prime_1747625263521004273381 : Nat.Prime 1747625263521004273381 := by
  apply certify 71 1747625263521004273381 6 [2, 2, 3, 5, 13, 13, 1283, 134333305932149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_1283
    · exact prime_134333305932149
  · decide

theorem prime_1752367702298869939583 : Nat.Prime 1752367702298869939583 := by
  apply certify 71 1752367702298869939583 5 [2, 13, 163, 659, 1637, 383292387383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_163
    · exact prime_659
    · exact prime_1637
    · exact prime_383292387383
  · decide

theorem prime_1929409648317887808487 : Nat.Prime 1929409648317887808487 := by
  apply certify 71 1929409648317887808487 6 [2, 3, 48952807, 6568944549383]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_48952807
    · exact prime_6568944549383
  · decide

theorem prime_1949045213404259291513 : Nat.Prime 1949045213404259291513 := by
  apply certify 71 1949045213404259291513 3 [2, 2, 2, 41, 41, 10047071, 14425296289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_41
    · exact prime_41
    · exact prime_10047071
    · exact prime_14425296289
  · decide

theorem prime_1996740285117682540153 : Nat.Prime 1996740285117682540153 := by
  apply certify 71 1996740285117682540153 15 [2, 2, 2, 3, 431329, 5541671, 34806547]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_431329
    · exact prime_5541671
    · exact prime_34806547
  · decide

theorem prime_2177830575022217126551 : Nat.Prime 2177830575022217126551 := by
  apply certify 71 2177830575022217126551 6 [2, 3, 5, 5, 7, 7, 11, 1223, 48299, 456015359]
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
    · exact prime_1223
    · exact prime_48299
    · exact prime_456015359
  · decide

theorem prime_2212661584605404303911 : Nat.Prime 2212661584605404303911 := by
  apply certify 71 2212661584605404303911 6 [2, 3, 3, 5, 7, 11, 17, 171870499, 109277689]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_171870499
    · exact prime_109277689
  · decide

theorem prime_2268419392048625869621 : Nat.Prime 2268419392048625869621 := by
  apply certify 71 2268419392048625869621 6 [2, 2, 3, 5, 7, 19, 709, 1667, 661097, 363809]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_709
    · exact prime_1667
    · exact prime_661097
    · exact prime_363809
  · decide

theorem prime_2300525771666208171751 : Nat.Prime 2300525771666208171751 := by
  apply certify 71 2300525771666208171751 14 [2, 3, 3, 5, 5, 5, 7, 19, 1343917, 5720322263]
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
    · exact prime_19
    · exact prime_1343917
    · exact prime_5720322263
  · decide

theorem prime_2308002254726257495193 : Nat.Prime 2308002254726257495193 := by
  apply certify 71 2308002254726257495193 3 [2, 2, 2, 43, 823, 33581, 242764023211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_43
    · exact prime_823
    · exact prime_33581
    · exact prime_242764023211
  · decide

theorem prime_2378526806641367276189 : Nat.Prime 2378526806641367276189 := by
  apply certify 72 2378526806641367276189 2 [2, 2, 7, 869467, 97700529118963]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_869467
    · exact prime_97700529118963
  · decide

theorem prime_2455344314171172257527 : Nat.Prime 2455344314171172257527 := by
  apply certify 72 2455344314171172257527 3 [2, 3, 3, 3, 7, 11, 61, 28069, 344882486933]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_61
    · exact prime_28069
    · exact prime_344882486933
  · decide

theorem prime_2474988092062015731197 : Nat.Prime 2474988092062015731197 := by
  apply certify 72 2474988092062015731197 2 [2, 2, 823, 20887, 35994589122799]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_823
    · exact prime_20887
    · exact prime_35994589122799
  · decide

theorem prime_2561189378996273011351 : Nat.Prime 2561189378996273011351 := by
  apply certify 72 2561189378996273011351 3 [2, 3, 5, 5, 7, 13, 43, 4363556314841593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_43
    · exact prime_4363556314841593
  · decide

theorem prime_2599988382693961243027 : Nat.Prime 2599988382693961243027 := by
  apply certify 72 2599988382693961243027 3 [2, 3, 7, 313, 27647, 7153684244723]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_313
    · exact prime_27647
    · exact prime_7153684244723
  · decide

theorem prime_2740622643324466702231 : Nat.Prime 2740622643324466702231 := by
  apply certify 72 2740622643324466702231 3 [2, 3, 5, 11, 13, 31, 47, 76651, 5720244241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_31
    · exact prime_47
    · exact prime_76651
    · exact prime_5720244241
  · decide

theorem prime_2767708542509377648343 : Nat.Prime 2767708542509377648343 := by
  apply certify 72 2767708542509377648343 5 [2, 7, 7, 2637669169, 10707151691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_2637669169
    · exact prime_10707151691
  · decide

theorem prime_2820424418131141155079 : Nat.Prime 2820424418131141155079 := by
  apply certify 72 2820424418131141155079 3 [2, 3, 3, 17, 21187, 482627, 901388387]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_21187
    · exact prime_482627
    · exact prime_901388387
  · decide

theorem prime_3149830958511320097269 : Nat.Prime 3149830958511320097269 := by
  apply certify 72 3149830958511320097269 2 [2, 2, 23, 23, 211, 7054871837481343]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_23
    · exact prime_23
    · exact prime_211
    · exact prime_7054871837481343
  · decide

theorem prime_3220189271272488895091 : Nat.Prime 3220189271272488895091 := by
  apply certify 72 3220189271272488895091 6 [2, 5, 322018927127248889509]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_322018927127248889509
  · decide

theorem prime_3247284004822471118599 : Nat.Prime 3247284004822471118599 := by
  apply certify 72 3247284004822471118599 3 [2, 3, 3, 31, 119580203, 48666127327]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_31
    · exact prime_119580203
    · exact prime_48666127327
  · decide

theorem prime_3251005188439528751443 : Nat.Prime 3251005188439528751443 := by
  apply certify 72 3251005188439528751443 5 [2, 3, 541834198073254791907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_541834198073254791907
  · decide

theorem prime_3301147906810840016393 : Nat.Prime 3301147906810840016393 := by
  apply certify 72 3301147906810840016393 3 [2, 2, 2, 7, 7, 11, 765572334603627091]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_765572334603627091
  · decide

theorem prime_3306040693338356749649 : Nat.Prime 3306040693338356749649 := by
  apply certify 72 3306040693338356749649 3 [2, 2, 2, 2, 141793, 1457247842514421]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_141793
    · exact prime_1457247842514421
  · decide

theorem prime_3310543236688949152613 : Nat.Prime 3310543236688949152613 := by
  apply certify 72 3310543236688949152613 2 [2, 2, 7, 46237, 2557122802617067]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_46237
    · exact prime_2557122802617067
  · decide

theorem prime_3356516609801930877751 : Nat.Prime 3356516609801930877751 := by
  apply certify 72 3356516609801930877751 3 [2, 3, 3, 5, 5, 5, 7, 7, 30444595100244271]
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
    · exact prime_30444595100244271
  · decide

theorem prime_3439824654006425650363 : Nat.Prime 3439824654006425650363 := by
  apply certify 72 3439824654006425650363 2 [2, 3, 61485239, 9324256005593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_61485239
    · exact prime_9324256005593
  · decide

theorem prime_3510846102769729385803 : Nat.Prime 3510846102769729385803 := by
  apply certify 72 3510846102769729385803 5 [2, 3, 7, 47, 1279, 1109363, 1253488699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_47
    · exact prime_1279
    · exact prime_1109363
    · exact prime_1253488699
  · decide

theorem prime_3778910618675079054179 : Nat.Prime 3778910618675079054179 := by
  apply certify 72 3778910618675079054179 2 [2, 11, 383, 448482152702952653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_383
    · exact prime_448482152702952653
  · decide

theorem prime_3802194656123647893691 : Nat.Prime 3802194656123647893691 := by
  apply certify 72 3802194656123647893691 2 [2, 3, 5, 7, 31, 584054478667227019]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_31
    · exact prime_584054478667227019
  · decide

theorem prime_3993300051358196265751 : Nat.Prime 3993300051358196265751 := by
  apply certify 72 3993300051358196265751 6 [2, 3, 3, 3, 3, 3, 5, 5, 5, 7, 15322081, 612872123]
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
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_15322081
    · exact prime_612872123
  · decide

theorem prime_4110747357391716633919 : Nat.Prime 4110747357391716633919 := by
  apply certify 72 4110747357391716633919 3 [2, 3, 449, 7880263, 193634386019]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_449
    · exact prime_7880263
    · exact prime_193634386019
  · decide

theorem prime_4272713215311930567751 : Nat.Prime 4272713215311930567751 := by
  apply certify 72 4272713215311930567751 21 [2, 3, 3, 5, 5, 5, 11, 13, 23, 251, 5167, 445189763]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_23
    · exact prime_251
    · exact prime_5167
    · exact prime_445189763
  · decide

theorem prime_4302681995284735999757 : Nat.Prime 4302681995284735999757 := by
  apply certify 72 4302681995284735999757 2 [2, 2, 363841, 7019, 308827, 1363883]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_363841
    · exact prime_7019
    · exact prime_308827
    · exact prime_1363883
  · decide

theorem prime_4718462614780755720413 : Nat.Prime 4718462614780755720413 := by
  apply certify 72 4718462614780755720413 2 [2, 2, 13, 14083, 6443205685497457]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_14083
    · exact prime_6443205685497457
  · decide

theorem prime_4756834476141704538611 : Nat.Prime 4756834476141704538611 := by
  apply certify 73 4756834476141704538611 6 [2, 5, 7, 53, 26387, 48590807101693]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_53
    · exact prime_26387
    · exact prime_48590807101693
  · decide

theorem prime_4800658649544183650479 : Nat.Prime 4800658649544183650479 := by
  apply certify 73 4800658649544183650479 3 [2, 3, 641, 1999007, 624420613699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_641
    · exact prime_1999007
    · exact prime_624420613699
  · decide

theorem prime_4861245645127803891493 : Nat.Prime 4861245645127803891493 := by
  apply certify 73 4861245645127803891493 5 [2, 2, 3, 3, 13, 1399, 10343, 717856231717]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_13
    · exact prime_1399
    · exact prime_10343
    · exact prime_717856231717
  · decide

theorem prime_4874522537676332483179 : Nat.Prime 4874522537676332483179 := by
  apply certify 73 4874522537676332483179 10 [2, 3, 1601, 1238903, 409592688721]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1601
    · exact prime_1238903
    · exact prime_409592688721
  · decide

theorem prime_4907082290095249587751 : Nat.Prime 4907082290095249587751 := by
  apply certify 73 4907082290095249587751 7 [2, 3, 5, 5, 5, 7, 19, 67, 734235931634347]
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
    · exact prime_67
    · exact prime_734235931634347
  · decide

theorem prime_5103973820434456016407 : Nat.Prime 5103973820434456016407 := by
  apply certify 73 5103973820434456016407 6 [2, 3, 3, 3, 7, 19, 79, 3673, 2449147930699]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_79
    · exact prime_3673
    · exact prime_2449147930699
  · decide

theorem prime_5672511026616384651101 : Nat.Prime 5672511026616384651101 := by
  apply certify 73 5672511026616384651101 3 [2, 2, 5, 5, 79, 403020847, 1781643247]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_79
    · exact prime_403020847
    · exact prime_1781643247
  · decide

theorem prime_5697590005598274891157 : Nat.Prime 5697590005598274891157 := by
  apply certify 73 5697590005598274891157 2 [2, 2, 3, 7, 919, 2693, 2957, 3863, 2399297]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_919
    · exact prime_2693
    · exact prime_2957
    · exact prime_3863
    · exact prime_2399297
  · decide

theorem prime_5849584616389504261493 : Nat.Prime 5849584616389504261493 := by
  apply certify 73 5849584616389504261493 2 [2, 2, 13, 13, 37, 233871126514853041]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_13
    · exact prime_37
    · exact prime_233871126514853041
  · decide

theorem prime_6212283001127460839357 : Nat.Prime 6212283001127460839357 := by
  apply certify 73 6212283001127460839357 2 [2, 2, 1439, 6339257, 82307, 2068499]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1439
    · exact prime_6339257
    · exact prime_82307
    · exact prime_2068499
  · decide

theorem prime_6380996408023149560891 : Nat.Prime 6380996408023149560891 := by
  apply certify 73 6380996408023149560891 2 [2, 5, 11, 11, 53, 151, 24109, 77069, 354643]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_53
    · exact prime_151
    · exact prime_24109
    · exact prime_77069
    · exact prime_354643
  · decide

theorem prime_6634902811956464200751 : Nat.Prime 6634902811956464200751 := by
  apply certify 73 6634902811956464200751 7 [2, 5, 5, 5, 7, 23, 179, 173023, 5322452719]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_179
    · exact prime_173023
    · exact prime_5322452719
  · decide

theorem prime_7154440115214511651351 : Nat.Prime 7154440115214511651351 := by
  apply certify 73 7154440115214511651351 3 [2, 3, 5, 5, 7, 13, 23, 37, 1033, 596229032953]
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
    · exact prime_37
    · exact prime_1033
    · exact prime_596229032953
  · decide

theorem prime_7268959763977267789207 : Nat.Prime 7268959763977267789207 := by
  apply certify 73 7268959763977267789207 5 [2, 3, 53, 22858364037664364117]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_53
    · exact prime_22858364037664364117
  · decide

theorem prime_7593513232276960162711 : Nat.Prime 7593513232276960162711 := by
  apply certify 73 7593513232276960162711 3 [2, 3, 5, 465529, 543719312314733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_465529
    · exact prime_543719312314733
  · decide

theorem prime_8001785594681139671117 : Nat.Prime 8001785594681139671117 := by
  apply certify 73 8001785594681139671117 2 [2, 2, 7, 19, 15040950365941991863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_15040950365941991863
  · decide

theorem prime_8011008925903910720081 : Nat.Prime 8011008925903910720081 := by
  apply certify 73 8011008925903910720081 3 [2, 2, 2, 2, 5, 7, 239, 751, 2339317, 34070011]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_239
    · exact prime_751
    · exact prime_2339317
    · exact prime_34070011
  · decide

theorem prime_8125050235383639754643 : Nat.Prime 8125050235383639754643 := by
  apply certify 73 8125050235383639754643 2 [2, 53065976267, 76556117563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_53065976267
    · exact prime_76556117563
  · decide

theorem prime_8675126461769027217563 : Nat.Prime 8675126461769027217563 := by
  apply certify 73 8675126461769027217563 2 [2, 11, 394323930080410328071]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_394323930080410328071
  · decide

theorem prime_9012805705304392955497 : Nat.Prime 9012805705304392955497 := by
  apply certify 73 9012805705304392955497 5 [2, 2, 2, 3, 13, 249503, 6224527, 18600443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_249503
    · exact prime_6224527
    · exact prime_18600443
  · decide

theorem prime_9045970791382445136679 : Nat.Prime 9045970791382445136679 := by
  apply certify 73 9045970791382445136679 3 [2, 3, 3, 3, 3, 3, 7, 11, 19, 479, 1787, 14863275227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_479
    · exact prime_1787
    · exact prime_14863275227
  · decide

theorem prime_9145825334253819015751 : Nat.Prime 9145825334253819015751 := by
  apply certify 73 9145825334253819015751 7 [2, 3, 3, 5, 5, 5, 11, 127, 739, 3937309370329]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_127
    · exact prime_739
    · exact prime_3937309370329
  · decide

theorem prime_9266694824472096579751 : Nat.Prime 9266694824472096579751 := by
  apply certify 73 9266694824472096579751 3 [2, 3, 3, 5, 5, 5, 7, 7, 13, 17, 1523, 249720436673]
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
    · exact prime_13
    · exact prime_17
    · exact prime_1523
    · exact prime_249720436673
  · decide

theorem prime_9288485283577274165269 : Nat.Prime 9288485283577274165269 := by
  apply certify 73 9288485283577274165269 6 [2, 2, 3, 3, 3, 22091, 3893191497281981]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_22091
    · exact prime_3893191497281981
  · decide

theorem prime_10656484280741818226291 : Nat.Prime 10656484280741818226291 := by
  apply certify 74 10656484280741818226291 6 [2, 5, 11, 43, 173, 13022869985875201]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_43
    · exact prime_173
    · exact prime_13022869985875201
  · decide

theorem prime_10668597660334525564811 : Nat.Prime 10668597660334525564811 := by
  apply certify 74 10668597660334525564811 6 [2, 5, 32653, 32672641595977477]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_32653
    · exact prime_32672641595977477
  · decide

theorem prime_11500426428878097858023 : Nat.Prime 11500426428878097858023 := by
  apply certify 74 11500426428878097858023 5 [2, 88007, 65338134630643573]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_88007
    · exact prime_65338134630643573
  · decide

theorem prime_11553787510458771641911 : Nat.Prime 11553787510458771641911 := by
  apply certify 74 11553787510458771641911 3 [2, 3, 5, 7, 11, 43, 101, 2605543, 442002089]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_43
    · exact prime_101
    · exact prime_2605543
    · exact prime_442002089
  · decide

theorem prime_11699169232779008522987 : Nat.Prime 11699169232779008522987 := by
  apply certify 74 11699169232779008522987 2 [2, 5849584616389504261493]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_5849584616389504261493
  · decide

theorem prime_12669859849713763787963 : Nat.Prime 12669859849713763787963 := by
  apply certify 74 12669859849713763787963 2 [2, 19237, 1212671, 271557297703]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19237
    · exact prime_1212671
    · exact prime_271557297703
  · decide

theorem prime_13482578976766274494057 : Nat.Prime 13482578976766274494057 := by
  apply certify 74 13482578976766274494057 15 [2, 2, 2, 3, 7, 29, 239, 479, 1049, 7759, 2969963]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_29
    · exact prime_239
    · exact prime_479
    · exact prime_1049
    · exact prime_7759
    · exact prime_2969963
  · decide

theorem prime_14505442125374687364151 : Nat.Prime 14505442125374687364151 := by
  apply certify 74 14505442125374687364151 3 [2, 3, 5, 5, 7, 13, 13, 26903, 3038465120489]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_26903
    · exact prime_3038465120489
  · decide

theorem prime_15204552743838582019351 : Nat.Prime 15204552743838582019351 := by
  apply certify 74 15204552743838582019351 3 [2, 3, 3, 5, 5, 7, 13, 289759, 1281394363247]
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
    · exact prime_289759
    · exact prime_1281394363247
  · decide

theorem prime_15945283628859256383113 : Nat.Prime 15945283628859256383113 := by
  apply certify 74 15945283628859256383113 3 [2, 2, 2, 31283849, 63712123581961]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_31283849
    · exact prime_63712123581961
  · decide

theorem prime_16467323690721161432303 : Nat.Prime 16467323690721161432303 := by
  apply certify 74 16467323690721161432303 5 [2, 17, 17, 17, 2485393, 459397, 1467787]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_17
    · exact prime_17
    · exact prime_2485393
    · exact prime_459397
    · exact prime_1467787
  · decide

theorem prime_16846739833934583954151 : Nat.Prime 16846739833934583954151 := by
  apply certify 74 16846739833934583954151 7 [2, 3, 5, 5, 7, 11, 151, 347779, 27774969017]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_151
    · exact prime_347779
    · exact prime_27774969017
  · decide

theorem prime_17350252923538054435127 : Nat.Prime 17350252923538054435127 := by
  apply certify 74 17350252923538054435127 5 [2, 8675126461769027217563]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_8675126461769027217563
  · decide

theorem prime_17382022315311395674831 : Nat.Prime 17382022315311395674831 := by
  apply certify 74 17382022315311395674831 3 [2, 3, 5, 579400743843713189161]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_579400743843713189161
  · decide

theorem prime_18465605678832094726591 : Nat.Prime 18465605678832094726591 := by
  apply certify 74 18465605678832094726591 3 [2, 3, 5, 59, 233, 138401, 323515536299]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_59
    · exact prime_233
    · exact prime_138401
    · exact prime_323515536299
  · decide

theorem prime_18674944270626835954247 : Nat.Prime 18674944270626835954247 := by
  apply certify 74 18674944270626835954247 5 [2, 11, 229, 2503, 1480949678220739]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_229
    · exact prime_2503
    · exact prime_1480949678220739
  · decide

theorem prime_18859606956615006865207 : Nat.Prime 18859606956615006865207 := by
  apply certify 74 18859606956615006865207 3 [2, 3, 3, 3, 3, 7, 11, 17, 271, 328177411823017]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_271
    · exact prime_328177411823017
  · decide

theorem prime_18960589814474183521903 : Nat.Prime 18960589814474183521903 := by
  apply certify 75 18960589814474183521903 3 [2, 3, 47, 739, 4137559, 21989436311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_739
    · exact prime_4137559
    · exact prime_21989436311
  · decide

theorem prime_19368347685217916278951 : Nat.Prime 19368347685217916278951 := by
  apply certify 75 19368347685217916278951 3 [2, 3, 3, 3, 3, 5, 5, 7, 7, 1031, 1249141, 75782921]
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
    · exact prime_1031
    · exact prime_1249141
    · exact prime_75782921
  · decide

theorem prime_19606669119130946739053 : Nat.Prime 19606669119130946739053 := by
  apply certify 75 19606669119130946739053 2 [2, 2, 149168417, 32859953724539]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_149168417
    · exact prime_32859953724539
  · decide

theorem prime_20030193037909150306367 : Nat.Prime 20030193037909150306367 := by
  apply certify 75 20030193037909150306367 5 [2, 13, 13, 139, 641, 738989, 900031337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_13
    · exact prime_139
    · exact prime_641
    · exact prime_738989
    · exact prime_900031337
  · decide

theorem prime_20404812997419164915281 : Nat.Prime 20404812997419164915281 := by
  apply certify 75 20404812997419164915281 19 [2, 2, 2, 2, 3, 5, 167, 262664561, 1938221581]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_167
    · exact prime_262664561
    · exact prime_1938221581
  · decide

theorem prime_20594864909855535209327 : Nat.Prime 20594864909855535209327 := by
  apply certify 75 20594864909855535209327 5 [2, 13, 31, 5827, 4385093800498223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_31
    · exact prime_5827
    · exact prime_4385093800498223
  · decide

theorem prime_20873811458070391712473 : Nat.Prime 20873811458070391712473 := by
  apply certify 75 20873811458070391712473 23 [2, 2, 2, 3, 3, 3, 3, 7, 17, 17, 19, 69191, 12112329017]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_17
    · exact prime_19
    · exact prime_69191
    · exact prime_12112329017
  · decide

theorem prime_21340394361803660619799 : Nat.Prime 21340394361803660619799 := by
  apply certify 75 21340394361803660619799 3 [2, 3, 3, 3, 7, 37, 37, 167, 246939589368617]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_37
    · exact prime_37
    · exact prime_167
    · exact prime_246939589368617
  · decide

theorem prime_21665049469510660258039 : Nat.Prime 21665049469510660258039 := by
  apply certify 75 21665049469510660258039 3 [2, 3, 7, 29, 43, 179, 56453, 40935856751]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_29
    · exact prime_43
    · exact prime_179
    · exact prime_56453
    · exact prime_40935856751
  · decide

theorem prime_22888774218277555792993 : Nat.Prime 22888774218277555792993 := by
  apply certify 75 22888774218277555792993 5 [2, 2, 2, 2, 2, 3, 3, 19, 641, 839, 2129, 3653261791]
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
    · exact prime_19
    · exact prime_641
    · exact prime_839
    · exact prime_2129
    · exact prime_3653261791
  · decide

theorem prime_22977405971174012754859 : Nat.Prime 22977405971174012754859 := by
  apply certify 75 22977405971174012754859 3 [2, 3, 7, 11, 16381, 105829, 28688901491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_16381
    · exact prime_105829
    · exact prime_28688901491
  · decide

theorem prime_24321750499583843630881 : Nat.Prime 24321750499583843630881 := by
  apply certify 75 24321750499583843630881 11 [2, 2, 2, 2, 2, 3, 5, 71, 541, 1319161530311621]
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
    · exact prime_71
    · exact prime_541
    · exact prime_1319161530311621
  · decide

theorem prime_24754805256656697788197 : Nat.Prime 24754805256656697788197 := by
  apply certify 75 24754805256656697788197 2 [2, 2, 3, 3, 29, 9001, 285839, 9216091331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_29
    · exact prime_9001
    · exact prime_285839
    · exact prime_9216091331
  · decide

theorem prime_25339719699427527575927 : Nat.Prime 25339719699427527575927 := by
  apply certify 75 25339719699427527575927 5 [2, 12669859849713763787963]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_12669859849713763787963
  · decide

theorem prime_25387927711102324879831 : Nat.Prime 25387927711102324879831 := by
  apply certify 75 25387927711102324879831 3 [2, 3, 3, 3, 3, 5, 11, 11, 371251, 697732948333]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_11
    · exact prime_371251
    · exact prime_697732948333
  · decide

theorem prime_27278560328286473949229 : Nat.Prime 27278560328286473949229 := by
  apply certify 75 27278560328286473949229 2 [2, 2, 3, 23, 6701, 32749, 450375443447]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_6701
    · exact prime_32749
    · exact prime_450375443447
  · decide

theorem prime_28226643840359415249751 : Nat.Prime 28226643840359415249751 := by
  apply certify 75 28226643840359415249751 6 [2, 3, 3, 3, 3, 3, 5, 5, 5, 7, 107, 620341939383857]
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
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_107
    · exact prime_620341939383857
  · decide

theorem prime_28781094478997537370191 : Nat.Prime 28781094478997537370191 := by
  apply certify 75 28781094478997537370191 11 [2, 5, 7, 7, 23, 73414301, 34785858097]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_23
    · exact prime_73414301
    · exact prime_34785858097
  · decide

theorem prime_28834949520294518815831 : Nat.Prime 28834949520294518815831 := by
  apply certify 75 28834949520294518815831 3 [2, 3, 3, 5, 7, 11, 31, 977, 137381958486013]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_31
    · exact prime_977
    · exact prime_137381958486013
  · decide

theorem prime_29345102892646156050541 : Nat.Prime 29345102892646156050541 := by
  apply certify 75 29345102892646156050541 11 [2, 2, 3, 5, 7, 23, 23, 101, 359, 557857, 6529681]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_23
    · exact prime_101
    · exact prime_359
    · exact prime_557857
    · exact prime_6529681
  · decide

theorem prime_29862026661364392414151 : Nat.Prime 29862026661364392414151 := by
  apply certify 75 29862026661364392414151 6 [2, 3, 3, 5, 5, 7, 11, 601, 1433974960509031]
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
    · exact prime_601
    · exact prime_1433974960509031
  · decide

theorem prime_30565331238697380911287 : Nat.Prime 30565331238697380911287 := by
  apply certify 75 30565331238697380911287 3 [2, 3, 3, 17, 257, 96260677, 4037621879]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_257
    · exact prime_96260677
    · exact prime_4037621879
  · decide

theorem prime_32162897391990009207671 : Nat.Prime 32162897391990009207671 := by
  apply certify 75 32162897391990009207671 11 [2, 5, 53, 24998269, 2427556566431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_53
    · exact prime_24998269
    · exact prime_2427556566431
  · decide

theorem prime_33154936488329278814623 : Nat.Prime 33154936488329278814623 := by
  apply certify 75 33154936488329278814623 3 [2, 3, 3, 17, 167, 648799195497813761]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_167
    · exact prime_648799195497813761
  · decide

theorem prime_34157919689153287450711 : Nat.Prime 34157919689153287450711 := by
  apply certify 75 34157919689153287450711 15 [2, 3, 5, 7, 23, 468803, 15085298221079]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_468803
    · exact prime_15085298221079
  · decide

theorem prime_34756987531944711676231 : Nat.Prime 34756987531944711676231 := by
  apply certify 75 34756987531944711676231 6 [2, 3, 3, 5, 7, 61, 137, 331, 19944501354863]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_61
    · exact prime_137
    · exact prime_331
    · exact prime_19944501354863
  · decide

theorem prime_34852345924505065791031 : Nat.Prime 34852345924505065791031 := by
  apply certify 75 34852345924505065791031 3 [2, 3, 3, 5, 7, 7, 67, 97, 1216037280617917]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_67
    · exact prime_97
    · exact prime_1216037280617917
  · decide

theorem prime_35919898436759261487919 : Nat.Prime 35919898436759261487919 := by
  apply certify 75 35919898436759261487919 3 [2, 3, 67, 33577, 2661136527562567]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_67
    · exact prime_33577
    · exact prime_2661136527562567
  · decide

theorem prime_37050138679083334473751 : Nat.Prime 37050138679083334473751 := by
  apply certify 75 37050138679083334473751 3 [2, 3, 5, 5, 5, 5, 31, 4024021, 79202089243]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_31
    · exact prime_4024021
    · exact prime_79202089243
  · decide

theorem prime_39501148906998164996251 : Nat.Prime 39501148906998164996251 := by
  apply certify 76 39501148906998164996251 3 [2, 3, 5, 5, 5, 5, 23, 71, 6450483593712703]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_23
    · exact prime_71
    · exact prime_6450483593712703
  · decide

end OrdowskiPrimes.Supplement
