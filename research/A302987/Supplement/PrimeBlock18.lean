import PrimeBlock17

namespace OrdowskiPrimes.Supplement
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_4869110125148505587468040810151 : Nat.Prime 4869110125148505587468040810151 := by
  apply certify 102 4869110125148505587468040810151 3 [2, 3, 3, 5, 5, 11, 41, 53, 71, 191, 2557, 88651, 147257895307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_41
    · exact prime_53
    · exact prime_71
    · exact prime_191
    · exact prime_2557
    · exact prime_88651
    · exact prime_147257895307
  · decide

theorem prime_4984892801798341410077225648887 : Nat.Prime 4984892801798341410077225648887 := by
  apply certify 102 4984892801798341410077225648887 3 [2, 3, 3, 7, 13, 53, 2778109, 130581307, 158283543323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_53
    · exact prime_2778109
    · exact prime_130581307
    · exact prime_158283543323
  · decide

theorem prime_5456874026656899479533323988951 : Nat.Prime 5456874026656899479533323988951 := by
  apply certify 103 5456874026656899479533323988951 6 [2, 3, 5, 5, 7, 7, 11, 67, 151153, 6664573008926679137]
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
    · exact prime_67
    · exact prime_151153
    · exact prime_6664573008926679137
  · decide

theorem prime_5533163286456845427287351178151 : Nat.Prime 5533163286456845427287351178151 := by
  apply certify 103 5533163286456845427287351178151 3 [2, 3, 3, 5, 5, 89, 173851, 7761967, 43987, 2327542597]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_89
    · exact prime_173851
    · exact prime_7761967
    · exact prime_43987
    · exact prime_2327542597
  · decide

theorem prime_5622257086782461698234671868951 : Nat.Prime 5622257086782461698234671868951 := by
  apply certify 103 5622257086782461698234671868951 6 [2, 3, 3, 5, 5, 7, 7, 13, 19, 269, 99173, 38695407322011421]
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
    · exact prime_19
    · exact prime_269
    · exact prime_99173
    · exact prime_38695407322011421
  · decide

theorem prime_5645992929369352844983882746151 : Nat.Prime 5645992929369352844983882746151 := by
  apply certify 103 5645992929369352844983882746151 3 [2, 3, 5, 5, 7, 7, 7, 29, 148226597, 25528824325967999]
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
    · exact prime_29
    · exact prime_148226597
    · exact prime_25528824325967999
  · decide

theorem prime_5716836330389123438415570510151 : Nat.Prime 5716836330389123438415570510151 := by
  apply certify 103 5716836330389123438415570510151 3 [2, 3, 3, 3, 5, 5, 7, 7, 29, 2980079928266022070224709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_29
    · exact prime_2980079928266022070224709
  · decide

theorem prime_6072289287648104253268431370567 : Nat.Prime 6072289287648104253268431370567 := by
  apply certify 103 6072289287648104253268431370567 3 [2, 3, 3, 3, 7, 7, 13, 17, 19, 149, 1087, 51832747, 65102355239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_19
    · exact prime_149
    · exact prime_1087
    · exact prime_51832747
    · exact prime_65102355239
  · decide

theorem prime_6423860467702001985189386070151 : Nat.Prime 6423860467702001985189386070151 := by
  apply certify 103 6423860467702001985189386070151 6 [2, 3, 3, 3, 3, 5, 5, 7, 10323689, 21948665651907320981]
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
    · exact prime_10323689
    · exact prime_21948665651907320981
  · decide

theorem prime_6460161270868408962159728892151 : Nat.Prime 6460161270868408962159728892151 := by
  apply certify 103 6460161270868408962159728892151 3 [2, 3, 5, 5, 7, 19, 103, 127, 24754805256656697788197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_103
    · exact prime_127
    · exact prime_24754805256656697788197
  · decide

theorem prime_6573554208210093245988800485351 : Nat.Prime 6573554208210093245988800485351 := by
  apply certify 103 6573554208210093245988800485351 3 [2, 3, 5, 5, 7, 7, 13, 3519757, 19545954161548827041]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_3519757
    · exact prime_19545954161548827041
  · decide

theorem prime_6586067349551508662642656098151 : Nat.Prime 6586067349551508662642656098151 := by
  apply certify 103 6586067349551508662642656098151 3 [2, 3, 3, 5, 5, 7, 7, 13, 22975989358281907073583311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_22975989358281907073583311
  · decide

theorem prime_6833768447106286552461377301751 : Nat.Prime 6833768447106286552461377301751 := by
  apply certify 103 6833768447106286552461377301751 7 [2, 3, 3, 3, 5, 5, 5, 7, 11, 53, 131939, 13799, 3402991, 40041311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_53
    · exact prime_131939
    · exact prime_13799
    · exact prime_3402991
    · exact prime_40041311
  · decide

theorem prime_6900439106749193429055293985751 : Nat.Prime 6900439106749193429055293985751 := by
  apply certify 103 6900439106749193429055293985751 12 [2, 3, 3, 5, 5, 5, 7, 19, 410087, 56229803597367295237]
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
    · exact prime_410087
    · exact prime_56229803597367295237
  · decide

theorem prime_6914606833204487832412093791311 : Nat.Prime 6914606833204487832412093791311 := by
  apply certify 103 6914606833204487832412093791311 11 [2, 5, 7, 11, 17, 47, 11239059917761630337291897]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_47
    · exact prime_11239059917761630337291897
  · decide

theorem prime_7126158142616305210575433468039 : Nat.Prime 7126158142616305210575433468039 := by
  apply certify 103 7126158142616305210575433468039 3 [2, 3, 3, 3, 3, 7, 11, 11, 2269, 22888774218277555792993]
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
    · exact prime_11
    · exact prime_2269
    · exact prime_22888774218277555792993
  · decide

theorem prime_7141919024767864126512703241431 : Nat.Prime 7141919024767864126512703241431 := by
  apply certify 103 7141919024767864126512703241431 17 [2, 3, 3, 5, 13, 29, 210489803264599591114432751]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_29
    · exact prime_210489803264599591114432751
  · decide

theorem prime_7145726270298128738117983611751 : Nat.Prime 7145726270298128738117983611751 := by
  apply certify 103 7145726270298128738117983611751 29 [2, 3, 5, 5, 5, 17, 31, 37, 39709, 40170359, 306321944221]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_17
    · exact prime_31
    · exact prime_37
    · exact prime_39709
    · exact prime_40170359
    · exact prime_306321944221
  · decide

theorem prime_7286334027870335055299279428951 : Nat.Prime 7286334027870335055299279428951 := by
  apply certify 103 7286334027870335055299279428951 15 [2, 3, 3, 5, 5, 7, 7, 17, 17, 1997, 563366897, 1016326502519]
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
    · exact prime_17
    · exact prime_17
    · exact prime_1997
    · exact prime_563366897
    · exact prime_1016326502519
  · decide

theorem prime_7374196643757330356881141749751 : Nat.Prime 7374196643757330356881141749751 := by
  apply certify 103 7374196643757330356881141749751 3 [2, 3, 3, 3, 5, 5, 5, 7, 7, 11, 1647911, 1229952738480730553]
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
    · exact prime_11
    · exact prime_1647911
    · exact prime_1229952738480730553
  · decide

theorem prime_7381946715978994004317961259751 : Nat.Prime 7381946715978994004317961259751 := by
  apply certify 103 7381946715978994004317961259751 3 [2, 3, 5, 5, 5, 7, 19, 29, 59, 229, 569, 50707, 6546246074393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_29
    · exact prime_59
    · exact prime_229
    · exact prime_569
    · exact prime_50707
    · exact prime_6546246074393
  · decide

theorem prime_7418962482276369172546235895751 : Nat.Prime 7418962482276369172546235895751 := by
  apply certify 103 7418962482276369172546235895751 3 [2, 3, 3, 5, 5, 5, 7, 7, 7, 11, 991, 203118239, 4341614654131]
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
    · exact prime_7
    · exact prime_11
    · exact prime_991
    · exact prime_203118239
    · exact prime_4341614654131
  · decide

theorem prime_7478382320663547651873656709751 : Nat.Prime 7478382320663547651873656709751 := by
  apply certify 103 7478382320663547651873656709751 7 [2, 3, 5, 5, 5, 7, 7, 13, 23, 428149, 360157471, 4413587797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_428149
    · exact prime_360157471
    · exact prime_4413587797
  · decide

theorem prime_7528594931585920697347055697751 : Nat.Prime 7528594931585920697347055697751 := by
  apply certify 103 7528594931585920697347055697751 3 [2, 3, 3, 5, 5, 5, 7, 7, 20627, 3310543236688949152613]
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
    · exact prime_7
    · exact prime_20627
    · exact prime_3310543236688949152613
  · decide

theorem prime_7578711316793648581415904096631 : Nat.Prime 7578711316793648581415904096631 := by
  apply certify 103 7578711316793648581415904096631 3 [2, 3, 3, 5, 11, 13, 17, 29, 53527, 47017, 474615677997827]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_17
    · exact prime_29
    · exact prime_53527
    · exact prime_47017
    · exact prime_474615677997827
  · decide

theorem prime_7596191222745147861766812501751 : Nat.Prime 7596191222745147861766812501751 := by
  apply certify 103 7596191222745147861766812501751 3 [2, 3, 3, 5, 5, 5, 7, 7, 19, 19, 257, 742637654055870282551]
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
    · exact prime_19
    · exact prime_19
    · exact prime_257
    · exact prime_742637654055870282551
  · decide

theorem prime_7692490760988369693008496615751 : Nat.Prime 7692490760988369693008496615751 := by
  apply certify 103 7692490760988369693008496615751 3 [2, 3, 3, 5, 5, 5, 7, 7, 1798801, 38788703603025839143]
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
    · exact prime_7
    · exact prime_1798801
    · exact prime_38788703603025839143
  · decide

theorem prime_8142130545834009906606668831911 : Nat.Prime 8142130545834009906606668831911 := by
  apply certify 103 8142130545834009906606668831911 6 [2, 3, 3, 3, 5, 7, 7, 19, 32391019397040259007067943]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_32391019397040259007067943
  · decide

theorem prime_8188674803761532288846529318967 : Nat.Prime 8188674803761532288846529318967 := by
  apply certify 103 8188674803761532288846529318967 5 [2, 3, 3, 3, 3, 7, 7, 11, 19, 1567, 3149830958511320097269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_1567
    · exact prime_3149830958511320097269
  · decide

theorem prime_8261047563764301621913956061159 : Nat.Prime 8261047563764301621913956061159 := by
  apply certify 103 8261047563764301621913956061159 3 [2, 3, 3, 7, 7, 13, 19, 47, 2783593, 289845118605166987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_47
    · exact prime_2783593
    · exact prime_289845118605166987
  · decide

theorem prime_8612864766209329524491788480951 : Nat.Prime 8612864766209329524491788480951 := by
  apply certify 103 8612864766209329524491788480951 3 [2, 3, 3, 3, 5, 5, 7, 2524579, 291173, 1239868862082113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_2524579
    · exact prime_291173
    · exact prime_1239868862082113
  · decide

theorem prime_8841600477796512027976608661351 : Nat.Prime 8841600477796512027976608661351 := by
  apply certify 103 8841600477796512027976608661351 7 [2, 3, 5, 5, 7, 11, 23, 23, 20875781, 7446259, 9309199987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_23
    · exact prime_20875781
    · exact prime_7446259
    · exact prime_9309199987
  · decide

theorem prime_8949616470963041598302381335351 : Nat.Prime 8949616470963041598302381335351 := by
  apply certify 103 8949616470963041598302381335351 6 [2, 3, 3, 5, 5, 7, 13, 1240181, 176224158224299716413]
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
    · exact prime_1240181
    · exact prime_176224158224299716413
  · decide

theorem prime_9234696397259851301718957975751 : Nat.Prime 9234696397259851301718957975751 := by
  apply certify 103 9234696397259851301718957975751 6 [2, 3, 3, 5, 5, 5, 7, 41, 14300729999628108868322041]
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
    · exact prime_14300729999628108868322041
  · decide

theorem prime_9374303226397111921043614919431 : Nat.Prime 9374303226397111921043614919431 := by
  apply certify 103 9374303226397111921043614919431 12 [2, 3, 3, 3, 5, 7, 11, 11, 13, 17, 19, 47, 30918581, 6717822682279]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact prime_19
    · exact prime_47
    · exact prime_30918581
    · exact prime_6717822682279
  · decide

theorem prime_9467848927075914899839873822951 : Nat.Prime 9467848927075914899839873822951 := by
  apply certify 103 9467848927075914899839873822951 3 [2, 3, 3, 5, 5, 7, 31, 96956978259865999998360203]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_31
    · exact prime_96956978259865999998360203
  · decide

theorem prime_9544945685103023626156982468551 : Nat.Prime 9544945685103023626156982468551 := by
  apply certify 103 9544945685103023626156982468551 15 [2, 3, 5, 5, 13, 19, 257623365319919666023130431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_19
    · exact prime_257623365319919666023130431
  · decide

theorem prime_9789552688382549146909337008951 : Nat.Prime 9789552688382549146909337008951 := by
  apply certify 103 9789552688382549146909337008951 19 [2, 3, 3, 3, 3, 3, 5, 5, 7, 10789, 10668597660334525564811]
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
    · exact prime_10789
    · exact prime_10668597660334525564811
  · decide

theorem prime_9834934525865948358237852951751 : Nat.Prime 9834934525865948358237852951751 := by
  apply certify 103 9834934525865948358237852951751 3 [2, 3, 3, 3, 5, 5, 5, 7, 7, 13, 2287327059914169046627793]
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
    · exact prime_7
    · exact prime_13
    · exact prime_2287327059914169046627793
  · decide

theorem prime_9878255167598238855567486291751 : Nat.Prime 9878255167598238855567486291751 := by
  apply certify 103 9878255167598238855567486291751 3 [2, 3, 3, 5, 5, 5, 7, 7, 85469, 411011, 2550583667270993]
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
    · exact prime_7
    · exact prime_85469
    · exact prime_411011
    · exact prime_2550583667270993
  · decide

theorem prime_9898142350660534200756243032407 : Nat.Prime 9898142350660534200756243032407 := by
  apply certify 103 9898142350660534200756243032407 6 [2, 3, 3, 7, 13, 13, 13, 29, 43, 379, 491, 154086978002706631]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_13
    · exact prime_29
    · exact prime_43
    · exact prime_379
    · exact prime_491
    · exact prime_154086978002706631
  · decide

theorem prime_9995185316621389391347967060551 : Nat.Prime 9995185316621389391347967060551 := by
  apply certify 103 9995185316621389391347967060551 6 [2, 3, 5, 5, 7, 7, 7, 7, 11, 11, 233, 13907, 10169, 6960724389323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_233
    · exact prime_13907
    · exact prime_10169
    · exact prime_6960724389323
  · decide

theorem prime_9998741240775264613027968616951 : Nat.Prime 9998741240775264613027968616951 := by
  apply certify 103 9998741240775264613027968616951 6 [2, 3, 3, 5, 5, 7, 13, 1811, 134825789767662744940571]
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
    · exact prime_1811
    · exact prime_134825789767662744940571
  · decide

theorem prime_10368050649990636240530437972087 : Nat.Prime 10368050649990636240530437972087 := by
  apply certify 104 10368050649990636240530437972087 3 [2, 3, 3, 3, 11, 19, 3632957, 252869707772917995493]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_19
    · exact prime_3632957
    · exact prime_252869707772917995493
  · decide

theorem prime_10615805092792332324456383136151 : Nat.Prime 10615805092792332324456383136151 := by
  apply certify 104 10615805092792332324456383136151 6 [2, 3, 3, 5, 5, 7, 7, 31, 163, 186485953, 510915313595767]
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
    · exact prime_31
    · exact prime_163
    · exact prime_186485953
    · exact prime_510915313595767
  · decide

theorem prime_10666739594435452939196938797751 : Nat.Prime 10666739594435452939196938797751 := by
  apply certify 104 10666739594435452939196938797751 7 [2, 3, 3, 5, 5, 5, 7, 23, 1553, 18960589814474183521903]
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
    · exact prime_1553
    · exact prime_18960589814474183521903
  · decide

theorem prime_10817562533290563562071931567351 : Nat.Prime 10817562533290563562071931567351 := by
  apply certify 104 10817562533290563562071931567351 3 [2, 3, 3, 5, 5, 7, 11, 23, 79, 171819024163969493854687]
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
    · exact prime_23
    · exact prime_79
    · exact prime_171819024163969493854687
  · decide

theorem prime_10873409863928054384520331462711 : Nat.Prime 10873409863928054384520331462711 := by
  apply certify 104 10873409863928054384520331462711 3 [2, 3, 3, 5, 7, 11, 13, 120694970184571588239763919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_120694970184571588239763919
  · decide

theorem prime_11033976234966795761745282214951 : Nat.Prime 11033976234966795761745282214951 := by
  apply certify 104 11033976234966795761745282214951 7 [2, 3, 3, 3, 3, 3, 5, 5, 7, 7, 11, 9649, 174616265074492631963]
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
    · exact prime_7
    · exact prime_11
    · exact prime_9649
    · exact prime_174616265074492631963
  · decide

theorem prime_11190266784419409479660953695751 : Nat.Prime 11190266784419409479660953695751 := by
  apply certify 104 11190266784419409479660953695751 3 [2, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 151, 6217, 4004425917888738907]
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
    · exact prime_151
    · exact prime_6217
    · exact prime_4004425917888738907
  · decide

theorem prime_11342414691833804028041452822711 : Nat.Prime 11342414691833804028041452822711 := by
  apply certify 104 11342414691833804028041452822711 3 [2, 3, 3, 5, 7, 71, 89, 233, 293, 102417797101, 407490647]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_71
    · exact prime_89
    · exact prime_233
    · exact prime_293
    · exact prime_102417797101
    · exact prime_407490647
  · decide

theorem prime_11497457683692045865386538071751 : Nat.Prime 11497457683692045865386538071751 := by
  apply certify 104 11497457683692045865386538071751 3 [2, 3, 3, 3, 5, 5, 5, 7, 7, 37, 3137, 40833193, 7334531579057]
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
    · exact prime_37
    · exact prime_3137
    · exact prime_40833193
    · exact prime_7334531579057
  · decide

theorem prime_11653082671957464875423278162087 : Nat.Prime 11653082671957464875423278162087 := by
  apply certify 104 11653082671957464875423278162087 3 [2, 3, 3, 7, 37, 797, 14769739, 212342739540648791]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_37
    · exact prime_797
    · exact prime_14769739
    · exact prime_212342739540648791
  · decide

theorem prime_11822486400832998624966884686231 : Nat.Prime 11822486400832998624966884686231 := by
  apply certify 104 11822486400832998624966884686231 6 [2, 3, 3, 3, 3, 3, 3, 5, 7, 19, 983, 9419, 1316956223950128407]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_983
    · exact prime_9419
    · exact prime_1316956223950128407
  · decide

theorem prime_11961260834658291447858353596951 : Nat.Prime 11961260834658291447858353596951 := by
  apply certify 104 11961260834658291447858353596951 14 [2, 3, 3, 5, 5, 7, 23, 91121, 202361, 8953509052974931]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_91121
    · exact prime_202361
    · exact prime_8953509052974931
  · decide

theorem prime_12035858011329829197529013853751 : Nat.Prime 12035858011329829197529013853751 := by
  apply certify 104 12035858011329829197529013853751 6 [2, 3, 5, 5, 5, 5, 7, 23, 127, 1494707, 105017124488482909]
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
    · exact prime_23
    · exact prime_127
    · exact prime_1494707
    · exact prime_105017124488482909
  · decide

theorem prime_12062718145887495508092428694487 : Nat.Prime 12062718145887495508092428694487 := by
  apply certify 104 12062718145887495508092428694487 3 [2, 3, 3, 11, 11, 61, 67, 89, 38859991, 391823035545299]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_61
    · exact prime_67
    · exact prime_89
    · exact prime_38859991
    · exact prime_391823035545299
  · decide

theorem prime_12344716922546291591533463073551 : Nat.Prime 12344716922546291591533463073551 := by
  apply certify 104 12344716922546291591533463073551 14 [2, 5, 5, 11, 13, 13, 29, 4579665345679468602523961]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_13
    · exact prime_29
    · exact prime_4579665345679468602523961
  · decide

theorem prime_12401019848208712809400678470151 : Nat.Prime 12401019848208712809400678470151 := by
  apply certify 104 12401019848208712809400678470151 12 [2, 3, 3, 5, 5, 31, 47, 348553, 54264588247384760827]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_31
    · exact prime_47
    · exact prime_348553
    · exact prime_54264588247384760827
  · decide

theorem prime_12407510545871105114471654781751 : Nat.Prime 12407510545871105114471654781751 := by
  apply certify 104 12407510545871105114471654781751 6 [2, 3, 3, 5, 5, 5, 7, 73, 10791485580231446066076673]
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
    · exact prime_73
    · exact prime_10791485580231446066076673
  · decide

theorem prime_12498362459630264343254249631511 : Nat.Prime 12498362459630264343254249631511 := by
  apply certify 104 12498362459630264343254249631511 7 [2, 3, 3, 3, 3, 5, 7, 11, 13, 13, 390097, 615019, 4942304775769]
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
    · exact prime_11
    · exact prime_13
    · exact prime_13
    · exact prime_390097
    · exact prime_615019
    · exact prime_4942304775769
  · decide

theorem prime_12791694305672561304582609014551 : Nat.Prime 12791694305672561304582609014551 := by
  apply certify 104 12791694305672561304582609014551 3 [2, 3, 3, 5, 5, 7, 23, 10379716872449, 17009994567691]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_10379716872449
    · exact prime_17009994567691
  · decide

theorem prime_12957029160182437439847612100423 : Nat.Prime 12957029160182437439847612100423 := by
  apply certify 104 12957029160182437439847612100423 6 [2, 3, 7, 17, 41, 15083, 29345102892646156050541]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_41
    · exact prime_15083
    · exact prime_29345102892646156050541
  · decide

theorem prime_13044912256196011913932595211751 : Nat.Prime 13044912256196011913932595211751 := by
  apply certify 104 13044912256196011913932595211751 30 [2, 3, 3, 3, 3, 3, 5, 5, 5, 7, 11, 10079, 48437, 5712279811035899]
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
    · exact prime_11
    · exact prime_10079
    · exact prime_48437
    · exact prime_5712279811035899
  · decide

theorem prime_13221064349303316212246357427751 : Nat.Prime 13221064349303316212246357427751 := by
  apply certify 104 13221064349303316212246357427751 6 [2, 3, 3, 5, 5, 5, 7, 7, 36929, 3247284004822471118599]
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
    · exact prime_7
    · exact prime_36929
    · exact prime_3247284004822471118599
  · decide

theorem prime_13737517074710528159525655370951 : Nat.Prime 13737517074710528159525655370951 := by
  apply certify 104 13737517074710528159525655370951 15 [2, 3, 3, 3, 5, 5, 7, 11, 20250878213, 6525892113109697]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_20250878213
    · exact prime_6525892113109697
  · decide

theorem prime_13747248280100747490071244230071 : Nat.Prime 13747248280100747490071244230071 := by
  apply certify 104 13747248280100747490071244230071 7 [2, 3, 3, 3, 5, 7, 7, 13, 31, 151, 233, 4093, 17905080295741237]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_31
    · exact prime_151
    · exact prime_233
    · exact prime_4093
    · exact prime_17905080295741237
  · decide

theorem prime_14130570671051322816434756140471 : Nat.Prime 14130570671051322816434756140471 := by
  apply certify 104 14130570671051322816434756140471 3 [2, 3, 3, 3, 5, 7, 17, 19, 53, 3698063, 19519481, 6050300339]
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
    · exact prime_19
    · exact prime_53
    · exact prime_3698063
    · exact prime_19519481
    · exact prime_6050300339
  · decide

theorem prime_14293829840957306468115176308231 : Nat.Prime 14293829840957306468115176308231 := by
  apply certify 104 14293829840957306468115176308231 7 [2, 3, 3, 3, 5, 7, 7, 17, 23, 200639, 13771988507175261149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_23
    · exact prime_200639
    · exact prime_13771988507175261149
  · decide

theorem prime_14310593915105505053996071126951 : Nat.Prime 14310593915105505053996071126951 := by
  apply certify 104 14310593915105505053996071126951 6 [2, 3, 5, 5, 13, 13, 19, 43, 59, 197, 6143, 14891, 649882767419]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_19
    · exact prime_43
    · exact prime_59
    · exact prime_197
    · exact prime_6143
    · exact prime_14891
    · exact prime_649882767419
  · decide

theorem prime_14316239014952619135384193702951 : Nat.Prime 14316239014952619135384193702951 := by
  apply certify 104 14316239014952619135384193702951 3 [2, 3, 3, 5, 5, 7, 31, 107, 331, 337, 12283298914025568307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_31
    · exact prime_107
    · exact prime_331
    · exact prime_337
    · exact prime_12283298914025568307
  · decide

theorem prime_14385541591692418785972480769351 : Nat.Prime 14385541591692418785972480769351 := by
  apply certify 104 14385541591692418785972480769351 11 [2, 3, 5, 5, 7, 7, 13, 150555118699031070496833917]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_150555118699031070496833917
  · decide

theorem prime_14392540835986462090579852089751 : Nat.Prime 14392540835986462090579852089751 := by
  apply certify 104 14392540835986462090579852089751 6 [2, 3, 3, 3, 5, 5, 5, 7, 7, 79, 113, 4874522537676332483179]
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
    · exact prime_79
    · exact prime_113
    · exact prime_4874522537676332483179
  · decide

theorem prime_15197029379438745948813832269751 : Nat.Prime 15197029379438745948813832269751 := by
  apply certify 104 15197029379438745948813832269751 3 [2, 3, 5, 5, 5, 7, 7, 311, 409, 3251005188439528751443]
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
    · exact prime_311
    · exact prime_409
    · exact prime_3251005188439528751443
  · decide

theorem prime_15829689691669461195278303107111 : Nat.Prime 15829689691669461195278303107111 := by
  apply certify 104 15829689691669461195278303107111 6 [2, 3, 3, 3, 5, 7, 7, 11, 17, 1123, 5697590005598274891157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_1123
    · exact prime_5697590005598274891157
  · decide

theorem prime_16110070130851760549329500206551 : Nat.Prime 16110070130851760549329500206551 := by
  apply certify 104 16110070130851760549329500206551 3 [2, 3, 5, 5, 7, 7, 11, 13, 19, 234743, 983771, 3493283132473]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_19
    · exact prime_234743
    · exact prime_983771
    · exact prime_3493283132473
  · decide

theorem prime_16306992193736361238115517825751 : Nat.Prime 16306992193736361238115517825751 := by
  apply certify 104 16306992193736361238115517825751 7 [2, 3, 3, 3, 3, 5, 5, 5, 7, 23, 23, 97, 7393, 303251308329602401]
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
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_23
    · exact prime_97
    · exact prime_7393
    · exact prime_303251308329602401
  · decide

theorem prime_16676351792010836375723411901751 : Nat.Prime 16676351792010836375723411901751 := by
  apply certify 104 16676351792010836375723411901751 3 [2, 3, 3, 5, 5, 5, 13, 23, 431, 393002083, 146344100383249]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_23
    · exact prime_431
    · exact prime_393002083
    · exact prime_146344100383249
  · decide

theorem prime_16816040553955731439603606442551 : Nat.Prime 16816040553955731439603606442551 := by
  apply certify 104 16816040553955731439603606442551 6 [2, 3, 3, 3, 5, 5, 7, 11, 2411, 110587, 606733486991166917]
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
    · exact prime_2411
    · exact prime_110587
    · exact prime_606733486991166917
  · decide

theorem prime_16879642099596946322500718974951 : Nat.Prime 16879642099596946322500718974951 := by
  apply certify 104 16879642099596946322500718974951 7 [2, 3, 3, 3, 5, 5, 7, 7, 11, 131, 3709, 52905373, 902428475449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_131
    · exact prime_3709
    · exact prime_52905373
    · exact prime_902428475449
  · decide

theorem prime_17049907067324271595193794146631 : Nat.Prime 17049907067324271595193794146631 := by
  apply certify 104 17049907067324271595193794146631 11 [2, 3, 5, 7, 7, 11, 23, 45844174846936816958924993]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_45844174846936816958924993
  · decide

theorem prime_17060404094771152370042925670807 : Nat.Prime 17060404094771152370042925670807 := by
  apply certify 104 17060404094771152370042925670807 3 [2, 3, 3, 7, 7, 7, 13, 1187, 17683579, 95923, 105568827347]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_1187
    · exact prime_17683579
    · exact prime_95923
    · exact prime_105568827347
  · decide

theorem prime_18513778263354575821352538358183 : Nat.Prime 18513778263354575821352538358183 := by
  apply certify 104 18513778263354575821352538358183 3 [2, 3, 3, 3, 3, 7, 19, 47, 559748737, 32661597472331753]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_47
    · exact prime_559748737
    · exact prime_32661597472331753
  · decide

theorem prime_18638985981135594318212280201751 : Nat.Prime 18638985981135594318212280201751 := by
  apply certify 104 18638985981135594318212280201751 6 [2, 3, 3, 5, 5, 5, 7, 7, 6121, 19211, 1437710127651036917]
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
    · exact prime_7
    · exact prime_6121
    · exact prime_19211
    · exact prime_1437710127651036917
  · decide

theorem prime_18905453857499820624735454251751 : Nat.Prime 18905453857499820624735454251751 := by
  apply certify 104 18905453857499820624735454251751 3 [2, 3, 5, 5, 5, 7, 11, 23, 14233355059288402503094639]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_14233355059288402503094639
  · decide

theorem prime_19177488485384588276595749130151 : Nat.Prime 19177488485384588276595749130151 := by
  apply certify 104 19177488485384588276595749130151 3 [2, 3, 3, 5, 5, 7, 13, 17, 1171, 2372521, 9915667218485771]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_1171
    · exact prime_2372521
    · exact prime_9915667218485771
  · decide

theorem prime_19244103389267414116036886967751 : Nat.Prime 19244103389267414116036886967751 := by
  apply certify 104 19244103389267414116036886967751 3 [2, 3, 5, 5, 5, 7, 13, 23, 283, 617, 15443, 4546361012651713]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_283
    · exact prime_617
    · exact prime_15443
    · exact prime_4546361012651713
  · decide

theorem prime_21381628951506183015912933188359 : Nat.Prime 21381628951506183015912933188359 := by
  apply certify 105 21381628951506183015912933188359 3 [2, 3, 3, 3, 3, 3, 7, 7, 11, 461, 31013, 1540697, 3705559684987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_461
    · exact prime_31013
    · exact prime_1540697
    · exact prime_3705559684987
  · decide

theorem prime_21612382968801722975234156367751 : Nat.Prime 21612382968801722975234156367751 := by
  apply certify 105 21612382968801722975234156367751 23 [2, 3, 5, 5, 5, 7, 7, 13, 41, 233, 1136675819, 4166060379323]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_41
    · exact prime_233
    · exact prime_1136675819
    · exact prime_4166060379323
  · decide

theorem prime_21793300763308785012130830303751 : Nat.Prime 21793300763308785012130830303751 := by
  apply certify 105 21793300763308785012130830303751 3 [2, 3, 3, 3, 5, 5, 5, 5, 7, 7, 7, 37, 523, 2153, 45186392720248721]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_37
    · exact prime_523
    · exact prime_2153
    · exact prime_45186392720248721
  · decide

theorem prime_22165860136205523007376922176551 : Nat.Prime 22165860136205523007376922176551 := by
  apply certify 105 22165860136205523007376922176551 6 [2, 3, 3, 3, 3, 3, 3, 5, 5, 7, 7, 750535871, 16535583404724941]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_750535871
    · exact prime_16535583404724941
  · decide

theorem prime_22398810310900586687102489337751 : Nat.Prime 22398810310900586687102489337751 := by
  apply certify 105 22398810310900586687102489337751 3 [2, 3, 3, 5, 5, 5, 7, 11, 17, 383, 2171749, 9143119226462113]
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
    · exact prime_11
    · exact prime_17
    · exact prime_383
    · exact prime_2171749
    · exact prime_9143119226462113
  · decide

theorem prime_23050528773672679272113172081751 : Nat.Prime 23050528773672679272113172081751 := by
  apply certify 105 23050528773672679272113172081751 6 [2, 3, 3, 5, 5, 5, 7, 7, 23, 29, 313455908422287893768941]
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
    · exact prime_7
    · exact prime_23
    · exact prime_29
    · exact prime_313455908422287893768941
  · decide

theorem prime_23531302065968183092136068538071 : Nat.Prime 23531302065968183092136068538071 := by
  apply certify 105 23531302065968183092136068538071 7 [2, 3, 5, 7, 7, 19, 293, 592763, 4850944606631470961]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_293
    · exact prime_592763
    · exact prime_4850944606631470961
  · decide

theorem prime_23584118931970353484147484382151 : Nat.Prime 23584118931970353484147484382151 := by
  apply certify 105 23584118931970353484147484382151 3 [2, 3, 3, 5, 5, 7, 23, 15664177, 562103, 36970709184197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_15664177
    · exact prime_562103
    · exact prime_36970709184197
  · decide

theorem prime_23676386104682641095478000204951 : Nat.Prime 23676386104682641095478000204951 := by
  apply certify 105 23676386104682641095478000204951 3 [2, 3, 3, 3, 3, 3, 5, 5, 11, 1117, 6679, 57669382517, 411752773]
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
    · exact prime_11
    · exact prime_1117
    · exact prime_6679
    · exact prime_57669382517
    · exact prime_411752773
  · decide

theorem prime_23690096123059818768171962136871 : Nat.Prime 23690096123059818768171962136871 := by
  apply certify 105 23690096123059818768171962136871 3 [2, 3, 3, 5, 7, 7, 17, 43, 7348705721997269843804797]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_43
    · exact prime_7348705721997269843804797
  · decide

theorem prime_25160371317309711831143655181351 : Nat.Prime 25160371317309711831143655181351 := by
  apply certify 105 25160371317309711831143655181351 6 [2, 3, 5, 5, 7, 19, 63728339, 19789806456465004807]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_63728339
    · exact prime_19789806456465004807
  · decide

theorem prime_25270523283618226299930318991351 : Nat.Prime 25270523283618226299930318991351 := by
  apply certify 105 25270523283618226299930318991351 3 [2, 3, 3, 3, 5, 5, 7, 7, 7, 17, 17, 1327043, 1729591, 82273522451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_17
    · exact prime_1327043
    · exact prime_1729591
    · exact prime_82273522451
  · decide

theorem prime_26522168562156481155416257363351 : Nat.Prime 26522168562156481155416257363351 := by
  apply certify 105 26522168562156481155416257363351 3 [2, 3, 3, 3, 5, 5, 7, 11, 28309, 9012805705304392955497]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_28309
    · exact prime_9012805705304392955497
  · decide

theorem prime_27541891410426239895183236501863 : Nat.Prime 27541891410426239895183236501863 := by
  apply certify 105 27541891410426239895183236501863 3 [2, 3, 3, 3, 3, 3, 7, 11, 43, 499, 143519, 4968239, 48104520133]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_43
    · exact prime_499
    · exact prime_143519
    · exact prime_4968239
    · exact prime_48104520133
  · decide

theorem prime_27953337396260329102191622895911 : Nat.Prime 27953337396260329102191622895911 := by
  apply certify 105 27953337396260329102191622895911 3 [2, 3, 3, 3, 3, 3, 5, 11, 17, 19, 3237667049610927426100429]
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
    · exact prime_11
    · exact prime_17
    · exact prime_19
    · exact prime_3237667049610927426100429
  · decide

theorem prime_28295408317600251674735614430167 : Nat.Prime 28295408317600251674735614430167 := by
  apply certify 105 28295408317600251674735614430167 3 [2, 3, 3, 7, 7, 11, 23, 79, 83, 3391, 7589, 48193, 117973, 132173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_79
    · exact prime_83
    · exact prime_3391
    · exact prime_7589
    · exact prime_48193
    · exact prime_117973
    · exact prime_132173
  · decide

theorem prime_28564219635160476652377195662551 : Nat.Prime 28564219635160476652377195662551 := by
  apply certify 105 28564219635160476652377195662551 3 [2, 3, 3, 5, 5, 7, 13, 13, 96233, 44203, 12613898591091367]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_96233
    · exact prime_44203
    · exact prime_12613898591091367
  · decide

theorem prime_29086820411803201024773943516279 : Nat.Prime 29086820411803201024773943516279 := by
  apply certify 105 29086820411803201024773943516279 3 [2, 3, 7, 7, 13, 19, 37, 19183, 564330749533209281101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_37
    · exact prime_19183
    · exact prime_564330749533209281101
  · decide

theorem prime_29656772054233012075058768575207 : Nat.Prime 29656772054233012075058768575207 := by
  apply certify 105 29656772054233012075058768575207 7 [2, 3, 3, 7, 13, 13, 11037899, 126177004717924743151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_11037899
    · exact prime_126177004717924743151
  · decide

theorem prime_29780085433464604974836228840167 : Nat.Prime 29780085433464604974836228840167 := by
  apply certify 105 29780085433464604974836228840167 3 [2, 3, 7, 13, 23, 37, 643, 5701, 25841, 55817, 12121766551]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_37
    · exact prime_643
    · exact prime_5701
    · exact prime_25841
    · exact prime_55817
    · exact prime_12121766551
  · decide

theorem prime_30360831735463434899986016463751 : Nat.Prime 30360831735463434899986016463751 := by
  apply certify 105 30360831735463434899986016463751 3 [2, 3, 3, 3, 5, 5, 5, 5, 11, 19, 23, 337, 71353, 1928351, 4035873449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_19
    · exact prime_23
    · exact prime_337
    · exact prime_71353
    · exact prime_1928351
    · exact prime_4035873449
  · decide

theorem prime_30575104483043219097929053627351 : Nat.Prime 30575104483043219097929053627351 := by
  apply certify 105 30575104483043219097929053627351 6 [2, 3, 3, 3, 5, 5, 7, 11, 479, 607, 1011624297117054776381]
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
    · exact prime_479
    · exact prime_607
    · exact prime_1011624297117054776381
  · decide

theorem prime_30676719957666620724177228307351 : Nat.Prime 30676719957666620724177228307351 := by
  apply certify 105 30676719957666620724177228307351 7 [2, 3, 3, 3, 5, 5, 19, 1195973487628328293340242819]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_19
    · exact prime_1195973487628328293340242819
  · decide

theorem prime_30727144603880315920810819941751 : Nat.Prime 30727144603880315920810819941751 := by
  apply certify 105 30727144603880315920810819941751 3 [2, 3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 227, 82129, 1291915875837131683]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_227
    · exact prime_82129
    · exact prime_1291915875837131683
  · decide

theorem prime_33099710146985703968666538110311 : Nat.Prime 33099710146985703968666538110311 := by
  apply certify 105 33099710146985703968666538110311 15 [2, 3, 5, 7, 13, 23, 2851, 43609, 2751379, 1541025922049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_2851
    · exact prime_43609
    · exact prime_2751379
    · exact prime_1541025922049
  · decide

theorem prime_34357203108882369023126687709751 : Nat.Prime 34357203108882369023126687709751 := by
  apply certify 105 34357203108882369023126687709751 6 [2, 3, 3, 5, 5, 5, 7, 13, 227, 46440287, 15917437001694769]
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
    · exact prime_227
    · exact prime_46440287
    · exact prime_15917437001694769
  · decide

theorem prime_35070234980489936558210717514151 : Nat.Prime 35070234980489936558210717514151 := by
  apply certify 105 35070234980489936558210717514151 3 [2, 3, 5, 5, 17, 29, 563, 842349073662174806274479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_17
    · exact prime_29
    · exact prime_563
    · exact prime_842349073662174806274479
  · decide

theorem prime_35180158513280447045817143763751 : Nat.Prime 35180158513280447045817143763751 := by
  apply certify 105 35180158513280447045817143763751 6 [2, 3, 3, 3, 5, 5, 5, 5, 7, 11, 11, 113933, 624089, 17307906622987]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_113933
    · exact prime_624089
    · exact prime_17307906622987
  · decide

theorem prime_35282157827079453576755523556951 : Nat.Prime 35282157827079453576755523556951 := by
  apply certify 105 35282157827079453576755523556951 11 [2, 3, 3, 5, 5, 7, 7, 2251, 157268459, 4519906158854131]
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
    · exact prime_2251
    · exact prime_157268459
    · exact prime_4519906158854131
  · decide

theorem prime_36098369557119535384721859638167 : Nat.Prime 36098369557119535384721859638167 := by
  apply certify 105 36098369557119535384721859638167 3 [2, 3, 3, 3, 3, 3, 7, 11, 120413, 8011008925903910720081]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_120413
    · exact prime_8011008925903910720081
  · decide

theorem prime_36458171395636159461956029291927 : Nat.Prime 36458171395636159461956029291927 := by
  apply certify 105 36458171395636159461956029291927 7 [2, 3, 3, 7, 7, 11, 13, 31, 35081, 12659, 20996997733907449]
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
    · exact prime_31
    · exact prime_35081
    · exact prime_12659
    · exact prime_20996997733907449
  · decide

theorem prime_36505729090811258679854285398567 : Nat.Prime 36505729090811258679854285398567 := by
  apply certify 105 36505729090811258679854285398567 3 [2, 3, 3, 3, 7, 11, 13, 769, 5897, 996109, 149509523604317]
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
    · exact prime_769
    · exact prime_5897
    · exact prime_996109
    · exact prime_149509523604317
  · decide

theorem prime_36898138838683846374948188739751 : Nat.Prime 36898138838683846374948188739751 := by
  apply certify 105 36898138838683846374948188739751 6 [2, 3, 5, 5, 5, 7, 23, 37, 185599, 38327, 1161007802886073]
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
    · exact prime_37
    · exact prime_185599
    · exact prime_38327
    · exact prime_1161007802886073
  · decide

theorem prime_37134878503468123485403045233751 : Nat.Prime 37134878503468123485403045233751 := by
  apply certify 105 37134878503468123485403045233751 3 [2, 3, 3, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7, 204390253, 137271716267519]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_204390253
    · exact prime_137271716267519
  · decide

theorem prime_39107100715384055161023776085751 : Nat.Prime 39107100715384055161023776085751 := by
  apply certify 105 39107100715384055161023776085751 6 [2, 3, 3, 5, 5, 5, 7, 7, 1089197, 325664624176170418859]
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
    · exact prime_7
    · exact prime_1089197
    · exact prime_325664624176170418859
  · decide

theorem prime_39380739187884800395579042800151 : Nat.Prime 39380739187884800395579042800151 := by
  apply certify 105 39380739187884800395579042800151 6 [2, 3, 3, 3, 5, 5, 7, 7, 17, 37, 2539, 3251, 21354589, 5369483129]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_37
    · exact prime_2539
    · exact prime_3251
    · exact prime_21354589
    · exact prime_5369483129
  · decide

theorem prime_39493838476955994897359732257351 : Nat.Prime 39493838476955994897359732257351 := by
  apply certify 105 39493838476955994897359732257351 3 [2, 3, 3, 5, 5, 7, 11, 11, 199021, 40423, 12879706776860983]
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
    · exact prime_11
    · exact prime_199021
    · exact prime_40423
    · exact prime_12879706776860983
  · decide

theorem prime_39977550620496264824385944324551 : Nat.Prime 39977550620496264824385944324551 := by
  apply certify 105 39977550620496264824385944324551 3 [2, 3, 5, 5, 7, 7, 7, 31, 12553, 1996740285117682540153]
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
    · exact prime_31
    · exact prime_12553
    · exact prime_1996740285117682540153
  · decide

theorem prime_40402749448047739622642383807351 : Nat.Prime 40402749448047739622642383807351 := by
  apply certify 105 40402749448047739622642383807351 7 [2, 3, 3, 5, 5, 7, 11, 19, 197, 914015143, 340827369927871]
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
    · exact prime_19
    · exact prime_197
    · exact prime_914015143
    · exact prime_340827369927871
  · decide

theorem prime_40870445233868880482610661720951 : Nat.Prime 40870445233868880482610661720951 := by
  apply certify 106 40870445233868880482610661720951 7 [2, 3, 3, 5, 5, 7, 7, 17, 41, 71, 1667, 2574757, 8726453942603]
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
    · exact prime_17
    · exact prime_41
    · exact prime_71
    · exact prime_1667
    · exact prime_2574757
    · exact prime_8726453942603
  · decide

theorem prime_41636183847322836457626184783351 : Nat.Prime 41636183847322836457626184783351 := by
  apply certify 106 41636183847322836457626184783351 3 [2, 3, 3, 3, 5, 5, 7, 7, 17, 134161, 179633, 142949, 10747281301]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_134161
    · exact prime_179633
    · exact prime_142949
    · exact prime_10747281301
  · decide

theorem prime_42366279960362698787679681169351 : Nat.Prime 42366279960362698787679681169351 := by
  apply certify 106 42366279960362698787679681169351 3 [2, 3, 3, 3, 5, 5, 7, 7, 271, 10181, 232129723931981860819]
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
    · exact prime_7
    · exact prime_271
    · exact prime_10181
    · exact prime_232129723931981860819
  · decide

theorem prime_43669877160181743965715925022551 : Nat.Prime 43669877160181743965715925022551 := by
  apply certify 106 43669877160181743965715925022551 6 [2, 3, 3, 5, 5, 7, 11, 31, 53, 223, 3439824654006425650363]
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
    · exact prime_31
    · exact prime_53
    · exact prime_223
    · exact prime_3439824654006425650363
  · decide

theorem prime_43908391267934764272409203861751 : Nat.Prime 43908391267934764272409203861751 := by
  apply certify 106 43908391267934764272409203861751 6 [2, 3, 5, 5, 5, 7, 11, 53, 56731, 78291299, 3229875108541]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_53
    · exact prime_56731
    · exact prime_78291299
    · exact prime_3229875108541
  · decide

theorem prime_44368751658609498708273813448231 : Nat.Prime 44368751658609498708273813448231 := by
  apply certify 106 44368751658609498708273813448231 7 [2, 3, 3, 3, 5, 7, 13, 239, 4603, 1641470860204328187667]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_239
    · exact prime_4603
    · exact prime_1641470860204328187667
  · decide

theorem prime_44406554694916723332815977584631 : Nat.Prime 44406554694916723332815977584631 := by
  apply certify 106 44406554694916723332815977584631 3 [2, 3, 5, 7, 11, 17, 17, 67, 463, 6151, 348606705147395467]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_17
    · exact prime_67
    · exact prime_463
    · exact prime_6151
    · exact prime_348606705147395467
  · decide

theorem prime_45505679062642602829188697059751 : Nat.Prime 45505679062642602829188697059751 := by
  apply certify 106 45505679062642602829188697059751 3 [2, 3, 3, 5, 5, 5, 7, 7, 89, 4637639589558215784268511]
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
    · exact prime_7
    · exact prime_89
    · exact prime_4637639589558215784268511
  · decide

theorem prime_45547150282552078736358129888199 : Nat.Prime 45547150282552078736358129888199 := by
  apply certify 106 45547150282552078736358129888199 3 [2, 3, 7, 7, 17, 23, 43, 16193321, 569026826634225229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_23
    · exact prime_43
    · exact prime_16193321
    · exact prime_569026826634225229
  · decide

theorem prime_45601377004109754809033505279751 : Nat.Prime 45601377004109754809033505279751 := by
  apply certify 106 45601377004109754809033505279751 7 [2, 3, 3, 3, 5, 5, 5, 7, 11, 13309, 304735423, 21632917480523]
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
    · exact prime_11
    · exact prime_13309
    · exact prime_304735423
    · exact prime_21632917480523
  · decide

theorem prime_46568403326004511716597903805351 : Nat.Prime 46568403326004511716597903805351 := by
  apply certify 106 46568403326004511716597903805351 3 [2, 3, 3, 5, 5, 7, 7, 11, 16411, 11699169232779008522987]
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
    · exact prime_11
    · exact prime_16411
    · exact prime_11699169232779008522987
  · decide

theorem prime_47178862608512595920479187188951 : Nat.Prime 47178862608512595920479187188951 := by
  apply certify 106 47178862608512595920479187188951 11 [2, 3, 3, 5, 5, 11, 13, 29, 49260269, 513220668978191117]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_29
    · exact prime_49260269
    · exact prime_513220668978191117
  · decide

theorem prime_47282039956897692306385676077351 : Nat.Prime 47282039956897692306385676077351 := by
  apply certify 106 47282039956897692306385676077351 7 [2, 3, 3, 5, 5, 7, 11, 661, 393727, 11711551, 447694640707]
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
    · exact prime_661
    · exact prime_393727
    · exact prime_11711551
    · exact prime_447694640707
  · decide

theorem prime_48355940182932674423215442882551 : Nat.Prime 48355940182932674423215442882551 := by
  apply certify 106 48355940182932674423215442882551 6 [2, 3, 3, 3, 3, 5, 5, 13, 17, 41, 317, 3343, 1243434861420981181]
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
    · exact prime_13
    · exact prime_17
    · exact prime_41
    · exact prime_317
    · exact prime_3343
    · exact prime_1243434861420981181
  · decide

theorem prime_49864709617570853475257386333351 : Nat.Prime 49864709617570853475257386333351 := by
  apply certify 106 49864709617570853475257386333351 13 [2, 3, 3, 5, 5, 7, 7, 11, 23, 181, 49383925008066074992259]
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
    · exact prime_11
    · exact prime_23
    · exact prime_181
    · exact prime_49383925008066074992259
  · decide

theorem prime_50755539552520018681464185044951 : Nat.Prime 50755539552520018681464185044951 := by
  apply certify 106 50755539552520018681464185044951 7 [2, 3, 5, 5, 7, 7, 13, 107, 4964425295022913939608287]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_107
    · exact prime_4964425295022913939608287
  · decide

theorem prime_50840215608171331119042118995751 : Nat.Prime 50840215608171331119042118995751 := by
  apply certify 106 50840215608171331119042118995751 3 [2, 3, 3, 3, 5, 5, 5, 7, 7, 23, 929, 122470609, 58739751295307]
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
    · exact prime_23
    · exact prime_929
    · exact prime_122470609
    · exact prime_58739751295307
  · decide

theorem prime_52527116763151680413898360264151 : Nat.Prime 52527116763151680413898360264151 := by
  apply certify 106 52527116763151680413898360264151 11 [2, 3, 3, 3, 3, 3, 3, 5, 5, 7, 43, 157, 2459, 12401132662693447529]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_43
    · exact prime_157
    · exact prime_2459
    · exact prime_12401132662693447529
  · decide

theorem prime_53339319652385033917684794663751 : Nat.Prime 53339319652385033917684794663751 := by
  apply certify 106 53339319652385033917684794663751 6 [2, 3, 3, 3, 5, 5, 5, 5, 7, 11, 59, 67187, 5177805211820509133]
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
    · exact prime_7
    · exact prime_11
    · exact prime_59
    · exact prime_67187
    · exact prime_5177805211820509133
  · decide

theorem prime_53602103642512065587816084102791 : Nat.Prime 53602103642512065587816084102791 := by
  apply certify 106 53602103642512065587816084102791 6 [2, 3, 3, 5, 7, 7, 23, 528464001207848423423208953]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_23
    · exact prime_528464001207848423423208953
  · decide

theorem prime_54140316283252505466426601193951 : Nat.Prime 54140316283252505466426601193951 := by
  apply certify 106 54140316283252505466426601193951 14 [2, 5, 5, 7, 7, 13, 17, 23, 28723, 13554133, 11166910963643]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_23
    · exact prime_28723
    · exact prime_13554133
    · exact prime_11166910963643
  · decide

theorem prime_54148807578171723089816936142631 : Nat.Prime 54148807578171723089816936142631 := by
  apply certify 106 54148807578171723089816936142631 12 [2, 3, 3, 5, 7, 7, 23, 131, 78665312339069, 51804549919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_23
    · exact prime_131
    · exact prime_78665312339069
    · exact prime_51804549919
  · decide

theorem prime_54805162187138080460348962430551 : Nat.Prime 54805162187138080460348962430551 := by
  apply certify 106 54805162187138080460348962430551 3 [2, 3, 3, 5, 5, 7, 7, 17, 19, 1751557, 4393251604091939861]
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
    · exact prime_17
    · exact prime_19
    · exact prime_1751557
    · exact prime_4393251604091939861
  · decide

theorem prime_55456543352749306245924705387031 : Nat.Prime 55456543352749306245924705387031 := by
  apply certify 106 55456543352749306245924705387031 3 [2, 3, 3, 3, 3, 3, 3, 5, 7, 19, 317453, 488119, 369120766001297]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_317453
    · exact prime_488119
    · exact prime_369120766001297
  · decide

theorem prime_55688200375723835013607208336551 : Nat.Prime 55688200375723835013607208336551 := by
  apply certify 106 55688200375723835013607208336551 6 [2, 3, 3, 3, 3, 3, 5, 5, 7, 7, 13, 11047, 1775491, 366846723019433]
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
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_11047
    · exact prime_1775491
    · exact prime_366846723019433
  · decide

theorem prime_56014094692657818014303345952151 : Nat.Prime 56014094692657818014303345952151 := by
  apply certify 106 56014094692657818014303345952151 7 [2, 3, 3, 5, 5, 7, 11, 11, 43, 6298417, 542627164123385311]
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
    · exact prime_11
    · exact prime_43
    · exact prime_6298417
    · exact prime_542627164123385311
  · decide

theorem prime_56939933068372690297371756526951 : Nat.Prime 56939933068372690297371756526951 := by
  apply certify 106 56939933068372690297371756526951 3 [2, 3, 3, 5, 5, 7, 7, 11, 3361, 4063403, 45031891, 381713113]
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
    · exact prime_3361
    · exact prime_4063403
    · exact prime_45031891
    · exact prime_381713113
  · decide

theorem prime_57438415514130475061434509391591 : Nat.Prime 57438415514130475061434509391591 := by
  apply certify 106 57438415514130475061434509391591 12 [2, 3, 3, 5, 7, 19, 23, 29, 7194199330676826381475241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_23
    · exact prime_29
    · exact prime_7194199330676826381475241
  · decide

theorem prime_57895672753418611160350982703751 : Nat.Prime 57895672753418611160350982703751 := by
  apply certify 106 57895672753418611160350982703751 11 [2, 3, 5, 5, 5, 5, 7, 7, 13, 2203, 357270583, 30793825821817]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_2203
    · exact prime_357270583
    · exact prime_30793825821817
  · decide

theorem prime_58476745926009183394803510746551 : Nat.Prime 58476745926009183394803510746551 := by
  apply certify 106 58476745926009183394803510746551 3 [2, 3, 3, 3, 5, 5, 7, 7, 843076277, 1063823, 985637240507]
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
    · exact prime_7
    · exact prime_843076277
    · exact prime_1063823
    · exact prime_985637240507
  · decide

theorem prime_59592695441878940370392432256391 : Nat.Prime 59592695441878940370392432256391 := by
  apply certify 106 59592695441878940370392432256391 6 [2, 3, 3, 5, 7, 131, 90239, 8001785594681139671117]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_131
    · exact prime_90239
    · exact prime_8001785594681139671117
  · decide

theorem prime_60681093098056122549321584830711 : Nat.Prime 60681093098056122549321584830711 := by
  apply certify 106 60681093098056122549321584830711 3 [2, 3, 3, 3, 5, 7, 11, 13, 23, 318249133, 30673299038810447]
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
    · exact prime_13
    · exact prime_23
    · exact prime_318249133
    · exact prime_30673299038810447
  · decide

theorem prime_61483921190746291061400838381351 : Nat.Prime 61483921190746291061400838381351 := by
  apply certify 106 61483921190746291061400838381351 3 [2, 3, 5, 5, 7, 7, 11, 23, 102611, 322225404016534123727]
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
    · exact prime_23
    · exact prime_102611
    · exact prime_322225404016534123727
  · decide

theorem prime_63867300500827640042654189730151 : Nat.Prime 63867300500827640042654189730151 := by
  apply certify 106 63867300500827640042654189730151 12 [2, 3, 5, 5, 7, 7, 13, 668417587659106646181624173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_668417587659106646181624173
  · decide

theorem prime_64174440739079778299511776246791 : Nat.Prime 64174440739079778299511776246791 := by
  apply certify 106 64174440739079778299511776246791 7 [2, 3, 3, 5, 7, 7, 11, 13, 317, 5417, 459521, 128962666586557]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_317
    · exact prime_5417
    · exact prime_459521
    · exact prime_128962666586557
  · decide

theorem prime_64690506539525803518260118979351 : Nat.Prime 64690506539525803518260118979351 := by
  apply certify 106 64690506539525803518260118979351 6 [2, 3, 5, 5, 7, 31, 107, 733, 25339719699427527575927]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_31
    · exact prime_107
    · exact prime_733
    · exact prime_25339719699427527575927
  · decide

theorem prime_64797494776822075027514157462151 : Nat.Prime 64797494776822075027514157462151 := by
  apply certify 106 64797494776822075027514157462151 6 [2, 3, 3, 5, 5, 7, 13, 211, 3677, 26953, 75669543295778567]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_211
    · exact prime_3677
    · exact prime_26953
    · exact prime_75669543295778567
  · decide

theorem prime_66370152404505626496430096464343 : Nat.Prime 66370152404505626496430096464343 := by
  apply certify 106 66370152404505626496430096464343 5 [2, 3, 3, 7, 13, 23, 1761696459216054215013805183]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_1761696459216054215013805183
  · decide

theorem prime_68741569784007574879318669354951 : Nat.Prime 68741569784007574879318669354951 := by
  apply certify 106 68741569784007574879318669354951 3 [2, 3, 3, 3, 3, 5, 5, 7, 53, 23473, 1949045213404259291513]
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
    · exact prime_53
    · exact prime_23473
    · exact prime_1949045213404259291513
  · decide

theorem prime_68822934234835294792997601019831 : Nat.Prime 68822934234835294792997601019831 := by
  apply certify 106 68822934234835294792997601019831 3 [2, 3, 3, 3, 5, 7, 11, 19, 49279, 2948066221, 1199294862937]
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
    · exact prime_19
    · exact prime_49279
    · exact prime_2948066221
    · exact prime_1199294862937
  · decide

theorem prime_69216121219177897088571298014151 : Nat.Prime 69216121219177897088571298014151 := by
  apply certify 106 69216121219177897088571298014151 7 [2, 3, 5, 5, 13, 107, 198338993, 1672556376586537847]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_107
    · exact prime_198338993
    · exact prime_1672556376586537847
  · decide

theorem prime_69506244944669615908651886971639 : Nat.Prime 69506244944669615908651886971639 := by
  apply certify 106 69506244944669615908651886971639 7 [2, 3, 3, 3, 3, 3, 7, 13, 13, 109, 30259, 7129, 5141538931489049]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_109
    · exact prime_30259
    · exact prime_7129
    · exact prime_5141538931489049
  · decide

theorem prime_70996088906199823818631104840727 : Nat.Prime 70996088906199823818631104840727 := by
  apply certify 106 70996088906199823818631104840727 6 [2, 3, 3, 7, 7, 127, 1741, 364051938050083034661649]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_127
    · exact prime_1741
    · exact prime_364051938050083034661649
  · decide

theorem prime_71048702969476636952569348036711 : Nat.Prime 71048702969476636952569348036711 := by
  apply certify 106 71048702969476636952569348036711 6 [2, 3, 3, 5, 7, 7, 7, 11, 13, 13, 1117, 1108375613084754483311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_13
    · exact prime_1117
    · exact prime_1108375613084754483311
  · decide

theorem prime_71998246641401447982633737057431 : Nat.Prime 71998246641401447982633737057431 := by
  apply certify 106 71998246641401447982633737057431 3 [2, 3, 3, 3, 5, 7, 13, 19, 29, 991, 406309, 13207939414529971]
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
    · exact prime_19
    · exact prime_29
    · exact prime_991
    · exact prime_406309
    · exact prime_13207939414529971
  · decide

theorem prime_76048707216442397139444925311031 : Nat.Prime 76048707216442397139444925311031 := by
  apply certify 106 76048707216442397139444925311031 3 [2, 3, 3, 5, 7, 7, 19, 19, 373, 644424749, 198730717927439]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_19
    · exact prime_373
    · exact prime_644424749
    · exact prime_198730717927439
  · decide

theorem prime_76532426680821580801041906339991 : Nat.Prime 76532426680821580801041906339991 := by
  apply certify 106 76532426680821580801041906339991 3 [2, 3, 3, 5, 7, 11, 11, 71, 1111169, 49562519, 256760213273]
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
    · exact prime_71
    · exact prime_1111169
    · exact prime_49562519
    · exact prime_256760213273
  · decide

theorem prime_77070561747612798052033697308231 : Nat.Prime 77070561747612798052033697308231 := by
  apply certify 106 77070561747612798052033697308231 6 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 7, 13, 599, 101719, 1951949, 1339968857]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_599
    · exact prime_101719
    · exact prime_1951949
    · exact prime_1339968857
  · decide

theorem prime_78940493078686721685980628521671 : Nat.Prime 78940493078686721685980628521671 := by
  apply certify 106 78940493078686721685980628521671 3 [2, 3, 3, 3, 3, 5, 7, 11, 13, 37838797, 2573021516084468731]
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
    · exact prime_13
    · exact prime_37838797
    · exact prime_2573021516084468731
  · decide

theorem prime_79086628652866006257893975469751 : Nat.Prime 79086628652866006257893975469751 := by
  apply certify 106 79086628652866006257893975469751 3 [2, 3, 3, 5, 5, 5, 7, 23, 37, 71, 83106424054567389985973]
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
    · exact prime_37
    · exact prime_71
    · exact prime_83106424054567389985973
  · decide

theorem prime_80046978196642497105330193629751 : Nat.Prime 80046978196642497105330193629751 := by
  apply certify 106 80046978196642497105330193629751 7 [2, 3, 3, 5, 5, 5, 7, 139, 463, 797549, 99017331400234441]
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
    · exact prime_139
    · exact prime_463
    · exact prime_797549
    · exact prime_99017331400234441
  · decide

theorem prime_80314497889086750231664087521751 : Nat.Prime 80314497889086750231664087521751 := by
  apply certify 106 80314497889086750231664087521751 3 [2, 3, 3, 5, 5, 5, 7, 7, 139, 5240835764961043425286813]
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
    · exact prime_7
    · exact prime_139
    · exact prime_5240835764961043425286813
  · decide

theorem prime_81186797944042913904357560862151 : Nat.Prime 81186797944042913904357560862151 := by
  apply certify 107 81186797944042913904357560862151 3 [2, 3, 3, 5, 5, 7, 7, 13, 47, 670931, 8981683562507842603]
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
    · exact prime_13
    · exact prime_47
    · exact prime_670931
    · exact prime_8981683562507842603
  · decide

theorem prime_82215670261012162594121492713351 : Nat.Prime 82215670261012162594121492713351 := by
  apply certify 107 82215670261012162594121492713351 3 [2, 3, 3, 3, 3, 5, 5, 7, 7, 13, 569, 1029517, 54401936279401307]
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
    · exact prime_569
    · exact prime_1029517
    · exact prime_54401936279401307
  · decide

theorem prime_83109425031928154743485311798551 : Nat.Prime 83109425031928154743485311798551 := by
  apply certify 107 83109425031928154743485311798551 6 [2, 3, 3, 3, 3, 3, 5, 5, 7, 11, 173, 513496126089028368175657]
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
    · exact prime_7
    · exact prime_11
    · exact prime_173
    · exact prime_513496126089028368175657
  · decide

theorem prime_83870388847708199845196091479191 : Nat.Prime 83870388847708199845196091479191 := by
  apply certify 107 83870388847708199845196091479191 3 [2, 3, 3, 5, 11, 13, 47, 61, 48337, 47024341637770447603]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_47
    · exact prime_61
    · exact prime_48337
    · exact prime_47024341637770447603
  · decide

theorem prime_84354707395959658641498428087527 : Nat.Prime 84354707395959658641498428087527 := by
  apply certify 107 84354707395959658641498428087527 5 [2, 3, 3, 11, 11, 19, 67, 127, 597646249, 400843758094573]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_11
    · exact prime_19
    · exact prime_67
    · exact prime_127
    · exact prime_597646249
    · exact prime_400843758094573
  · decide

theorem prime_84808919825598635937882524899351 : Nat.Prime 84808919825598635937882524899351 := by
  apply certify 107 84808919825598635937882524899351 12 [2, 3, 3, 5, 5, 7, 13, 23, 131, 1607, 2837, 150769426027351919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_131
    · exact prime_1607
    · exact prime_2837
    · exact prime_150769426027351919
  · decide

theorem prime_85828326381634878709324518488551 : Nat.Prime 85828326381634878709324518488551 := by
  apply certify 107 85828326381634878709324518488551 6 [2, 3, 5, 5, 7, 11, 11, 487, 1387161457746103592408113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_487
    · exact prime_1387161457746103592408113
  · decide

theorem prime_87363617814428849875519851968887 : Nat.Prime 87363617814428849875519851968887 := by
  apply certify 107 87363617814428849875519851968887 5 [2, 3, 7, 7, 11, 19, 19, 41, 43, 313, 2208559, 61401324200759]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_19
    · exact prime_41
    · exact prime_43
    · exact prime_313
    · exact prime_2208559
    · exact prime_61401324200759
  · decide

theorem prime_88583758729707969390129930283591 : Nat.Prime 88583758729707969390129930283591 := by
  apply certify 107 88583758729707969390129930283591 6 [2, 3, 3, 3, 3, 3, 3, 5, 7, 11, 31, 877, 1439, 2647, 1523911786692913]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_31
    · exact prime_877
    · exact prime_1439
    · exact prime_2647
    · exact prime_1523911786692913
  · decide

theorem prime_88785838525792769417074085651767 : Nat.Prime 88785838525792769417074085651767 := by
  apply certify 107 88785838525792769417074085651767 3 [2, 3, 7, 7, 13, 43, 3083, 175231039654191217514437]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_43
    · exact prime_3083
    · exact prime_175231039654191217514437
  · decide

theorem prime_92153340538091610074910903585751 : Nat.Prime 92153340538091610074910903585751 := by
  apply certify 107 92153340538091610074910903585751 3 [2, 3, 5, 5, 5, 7, 7, 13, 1103, 3319031, 52689437962069241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_1103
    · exact prime_3319031
    · exact prime_52689437962069241
  · decide

theorem prime_92685684468756121445694021922711 : Nat.Prime 92685684468756121445694021922711 := by
  apply certify 107 92685684468756121445694021922711 7 [2, 3, 3, 5, 7, 13, 43, 499, 8443, 62468772070988286559]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_43
    · exact prime_499
    · exact prime_8443
    · exact prime_62468772070988286559
  · decide

theorem prime_93646568768411809814777211566359 : Nat.Prime 93646568768411809814777211566359 := by
  apply certify 107 93646568768411809814777211566359 6 [2, 3, 3, 3, 3, 11, 29, 277, 331, 977, 2143, 9439775679842173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_29
    · exact prime_277
    · exact prime_331
    · exact prime_977
    · exact prime_2143
    · exact prime_9439775679842173
  · decide

theorem prime_94261664331804056034808789293751 : Nat.Prime 94261664331804056034808789293751 := by
  apply certify 107 94261664331804056034808789293751 6 [2, 3, 5, 5, 5, 5, 5, 7, 7, 11, 37, 557, 452572485476145883679]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_37
    · exact prime_557
    · exact prime_452572485476145883679
  · decide

theorem prime_96370726768915739036654659035751 : Nat.Prime 96370726768915739036654659035751 := by
  apply certify 107 96370726768915739036654659035751 3 [2, 3, 5, 5, 5, 7, 11, 11, 31, 4893716051283631744507733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_31
    · exact prime_4893716051283631744507733
  · decide

theorem prime_99237102832116371167432474263751 : Nat.Prime 99237102832116371167432474263751 := by
  apply certify 107 99237102832116371167432474263751 3 [2, 3, 3, 5, 5, 5, 5, 7, 47, 26811780569298580524804451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_47
    · exact prime_26811780569298580524804451
  · decide

theorem prime_102758151944981194840227245715751 : Nat.Prime 102758151944981194840227245715751 := by
  apply certify 107 102758151944981194840227245715751 3 [2, 3, 5, 5, 5, 7, 7, 11, 11, 61, 431, 11981, 73362377614203019]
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
    · exact prime_11
    · exact prime_61
    · exact prime_431
    · exact prime_11981
    · exact prime_73362377614203019
  · decide

theorem prime_103889862095183643478649383930951 : Nat.Prime 103889862095183643478649383930951 := by
  apply certify 107 103889862095183643478649383930951 21 [2, 3, 3, 5, 5, 13, 23, 631, 1123, 1089633262474444259893]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_23
    · exact prime_631
    · exact prime_1123
    · exact prime_1089633262474444259893
  · decide

theorem prime_104350248612652908454888748941207 : Nat.Prime 104350248612652908454888748941207 := by
  apply certify 107 104350248612652908454888748941207 3 [2, 3, 3, 11, 13, 43, 307, 1263840343, 2429886007375483]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_43
    · exact prime_307
    · exact prime_1263840343
    · exact prime_2429886007375483
  · decide

theorem prime_104362333059038738694867865065751 : Nat.Prime 104362333059038738694867865065751 := by
  apply certify 107 104362333059038738694867865065751 12 [2, 3, 5, 5, 5, 7, 11, 1807139966390281189521521473]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_1807139966390281189521521473
  · decide

theorem prime_104506639654212749176642630210231 : Nat.Prime 104506639654212749176642630210231 := by
  apply certify 107 104506639654212749176642630210231 3 [2, 3, 3, 3, 5, 7, 7, 11, 59, 139, 1321, 66285986590562324071]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_59
    · exact prime_139
    · exact prime_1321
    · exact prime_66285986590562324071
  · decide

theorem prime_105072222494498869679910873687271 : Nat.Prime 105072222494498869679910873687271 := by
  apply certify 107 105072222494498869679910873687271 3 [2, 3, 3, 5, 7, 11, 11, 17, 17, 587, 8125050235383639754643]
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
    · exact prime_17
    · exact prime_17
    · exact prime_587
    · exact prime_8125050235383639754643
  · decide

theorem prime_105956961784782039658036810389751 : Nat.Prime 105956961784782039658036810389751 := by
  apply certify 107 105956961784782039658036810389751 3 [2, 3, 5, 5, 5, 7, 7, 2883182633599511283211885997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_2883182633599511283211885997
  · decide

theorem prime_108364783852573513189255901541511 : Nat.Prime 108364783852573513189255901541511 := by
  apply certify 107 108364783852573513189255901541511 15 [2, 3, 3, 3, 3, 3, 5, 7, 11, 11, 23, 1979, 507979, 7426733, 306606449]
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
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_23
    · exact prime_1979
    · exact prime_507979
    · exact prime_7426733
    · exact prime_306606449
  · decide

theorem prime_108593159158422710537126696175751 : Nat.Prime 108593159158422710537126696175751 := by
  apply certify 107 108593159158422710537126696175751 7 [2, 3, 5, 5, 5, 7, 7, 7, 13, 5227, 6212283001127460839357]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_5227
    · exact prime_6212283001127460839357
  · decide

theorem prime_110413221244324699975888706508151 : Nat.Prime 110413221244324699975888706508151 := by
  apply certify 107 110413221244324699975888706508151 3 [2, 3, 3, 3, 3, 3, 5, 5, 7, 7, 61, 149, 20404812997419164915281]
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
    · exact prime_7
    · exact prime_61
    · exact prime_149
    · exact prime_20404812997419164915281
  · decide

theorem prime_110707531123162465821540279985687 : Nat.Prime 110707531123162465821540279985687 := by
  apply certify 107 110707531123162465821540279985687 5 [2, 3, 3, 7, 7, 7, 11, 43, 67, 583337, 969962788379602967]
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
    · exact prime_43
    · exact prime_67
    · exact prime_583337
    · exact prime_969962788379602967
  · decide

theorem prime_114729362979526931967302917015687 : Nat.Prime 114729362979526931967302917015687 := by
  apply certify 107 114729362979526931967302917015687 3 [2, 3, 7, 11, 59, 67, 62821136984857208546362901]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_59
    · exact prime_67
    · exact prime_62821136984857208546362901
  · decide

theorem prime_115877540589232401125044080645079 : Nat.Prime 115877540589232401125044080645079 := by
  apply certify 107 115877540589232401125044080645079 3 [2, 3, 3, 3, 3, 7, 7, 7, 11, 173, 1237, 885893768005050416903]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_173
    · exact prime_1237
    · exact prime_885893768005050416903
  · decide

theorem prime_117590663714820717828989301466951 : Nat.Prime 117590663714820717828989301466951 := by
  apply certify 107 117590663714820717828989301466951 3 [2, 3, 3, 3, 5, 5, 7, 7, 7, 197, 1289076606004227299230267]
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
    · exact prime_7
    · exact prime_7
    · exact prime_197
    · exact prime_1289076606004227299230267
  · decide

theorem prime_122157924293623434173125021142983 : Nat.Prime 122157924293623434173125021142983 := by
  apply certify 107 122157924293623434173125021142983 3 [2, 3, 3, 3, 3, 7, 11, 29, 37, 17257, 488228963, 1083246624701]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_29
    · exact prime_37
    · exact prime_17257
    · exact prime_488228963
    · exact prime_1083246624701
  · decide

theorem prime_123107157527722819288726492899751 : Nat.Prime 123107157527722819288726492899751 := by
  apply certify 107 123107157527722819288726492899751 3 [2, 3, 5, 5, 5, 7, 13, 13, 13, 5078273, 2101734723088052999]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_13
    · exact prime_5078273
    · exact prime_2101734723088052999
  · decide

theorem prime_125427667708170664431127125481351 : Nat.Prime 125427667708170664431127125481351 := by
  apply certify 107 125427667708170664431127125481351 12 [2, 3, 3, 5, 5, 7, 11, 31, 1907, 61231897929595806272267]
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
    · exact prime_31
    · exact prime_1907
    · exact prime_61231897929595806272267
  · decide

theorem prime_126184174125751680104892315339751 : Nat.Prime 126184174125751680104892315339751 := by
  apply certify 107 126184174125751680104892315339751 6 [2, 3, 5, 5, 5, 7, 7, 11, 13, 37, 648947830165981663663967]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_37
    · exact prime_648947830165981663663967
  · decide

theorem prime_127570341478632441678235460423911 : Nat.Prime 127570341478632441678235460423911 := by
  apply certify 107 127570341478632441678235460423911 7 [2, 3, 5, 7, 11, 13, 83, 51181886979940718589938359]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_83
    · exact prime_51181886979940718589938359
  · decide

theorem prime_127786180582567430148421045599751 : Nat.Prime 127786180582567430148421045599751 := by
  apply certify 107 127786180582567430148421045599751 6 [2, 3, 3, 5, 5, 5, 7, 7, 11, 13, 23, 71, 103, 83059, 8387, 69175531319]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_23
    · exact prime_71
    · exact prime_103
    · exact prime_83059
    · exact prime_8387
    · exact prime_69175531319
  · decide

theorem prime_130145413695135736156814051598151 : Nat.Prime 130145413695135736156814051598151 := by
  apply certify 107 130145413695135736156814051598151 3 [2, 3, 3, 3, 3, 3, 5, 5, 7, 7, 218603197606677981282966409]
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
    · exact prime_7
    · exact prime_218603197606677981282966409
  · decide

theorem prime_132901939007802885131699719584151 : Nat.Prime 132901939007802885131699719584151 := by
  apply certify 107 132901939007802885131699719584151 6 [2, 3, 3, 5, 5, 7, 23, 53, 83, 417002794592732067789733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_53
    · exact prime_83
    · exact prime_417002794592732067789733
  · decide

theorem prime_134104733505643591265978277024151 : Nat.Prime 134104733505643591265978277024151 := by
  apply certify 107 134104733505643591265978277024151 3 [2, 3, 5, 5, 7, 11, 13, 5279, 18313, 162457, 56868161015399]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_5279
    · exact prime_18313
    · exact prime_162457
    · exact prime_56868161015399
  · decide

theorem prime_136968300683602152813534702846631 : Nat.Prime 136968300683602152813534702846631 := by
  apply certify 107 136968300683602152813534702846631 6 [2, 3, 5, 7, 11, 13, 4561048973812925501616207221]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_4561048973812925501616207221
  · decide

theorem prime_137147464752053915554225947142951 : Nat.Prime 137147464752053915554225947142951 := by
  apply certify 107 137147464752053915554225947142951 3 [2, 3, 5, 5, 7, 7, 11, 11, 131, 953, 3697, 334119195914444867]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_131
    · exact prime_953
    · exact prime_3697
    · exact prime_334119195914444867
  · decide

theorem prime_137610830886622940004451756351351 : Nat.Prime 137610830886622940004451756351351 := by
  apply certify 107 137610830886622940004451756351351 3 [2, 3, 5, 5, 7, 11, 17, 79, 211, 42044787797431183165129]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_79
    · exact prime_211
    · exact prime_42044787797431183165129
  · decide

theorem prime_138077136140719862287884148971751 : Nat.Prime 138077136140719862287884148971751 := by
  apply certify 107 138077136140719862287884148971751 3 [2, 3, 3, 5, 5, 5, 7, 7, 4291403, 291839365309429778069]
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
    · exact prime_7
    · exact prime_4291403
    · exact prime_291839365309429778069
  · decide

theorem prime_140116109884045783867161711926551 : Nat.Prime 140116109884045783867161711926551 := by
  apply certify 107 140116109884045783867161711926551 7 [2, 3, 3, 3, 3, 5, 5, 7, 17, 29, 53, 151, 9689, 28906349, 4472631047]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_29
    · exact prime_53
    · exact prime_151
    · exact prime_9689
    · exact prime_28906349
    · exact prime_4472631047
  · decide

theorem prime_140135175523219037695158763883431 : Nat.Prime 140135175523219037695158763883431 := by
  apply certify 107 140135175523219037695158763883431 3 [2, 3, 3, 3, 5, 7, 7, 19, 547, 2467, 413120970531964364911]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_547
    · exact prime_2467
    · exact prime_413120970531964364911
  · decide

theorem prime_140273899087632458447776738659751 : Nat.Prime 140273899087632458447776738659751 := by
  apply certify 107 140273899087632458447776738659751 3 [2, 3, 3, 3, 5, 5, 5, 11, 47, 40195973662191405816398521]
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
    · exact prime_11
    · exact prime_47
    · exact prime_40195973662191405816398521
  · decide

theorem prime_143490741164202415778005733472007 : Nat.Prime 143490741164202415778005733472007 := by
  apply certify 107 143490741164202415778005733472007 3 [2, 3, 3, 7, 19, 43, 420892877, 3311766442254222209]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_43
    · exact prime_420892877
    · exact prime_3311766442254222209
  · decide

theorem prime_150787135627712679474989416629551 : Nat.Prime 150787135627712679474989416629551 := by
  apply certify 107 150787135627712679474989416629551 7 [2, 5, 5, 7, 7, 7, 13, 19, 35596165207613857125149471]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_35596165207613857125149471
  · decide

theorem prime_151328274773829842803656538352071 : Nat.Prime 151328274773829842803656538352071 := by
  apply certify 107 151328274773829842803656538352071 12 [2, 3, 3, 3, 3, 5, 11, 13, 1777, 735210323775732316083977]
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
    · exact prime_13
    · exact prime_1777
    · exact prime_735210323775732316083977
  · decide

theorem prime_151457406911914703565159286567399 : Nat.Prime 151457406911914703565159286567399 := by
  apply certify 107 151457406911914703565159286567399 3 [2, 3, 3, 7, 11, 11, 41, 433, 3261911, 171550007438596811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_41
    · exact prime_433
    · exact prime_3261911
    · exact prime_171550007438596811
  · decide

theorem prime_151510728509879819255928071313751 : Nat.Prime 151510728509879819255928071313751 := by
  apply certify 107 151510728509879819255928071313751 7 [2, 3, 3, 3, 3, 5, 5, 5, 5, 7, 7, 6159367, 23107187, 214570055551]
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
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_6159367
    · exact prime_23107187
    · exact prime_214570055551
  · decide

theorem prime_155128385327273183843328389677831 : Nat.Prime 155128385327273183843328389677831 := by
  apply certify 107 155128385327273183843328389677831 3 [2, 3, 3, 5, 7, 7, 11, 19, 283, 2351, 13589221, 18615417046999]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_283
    · exact prime_2351
    · exact prime_13589221
    · exact prime_18615417046999
  · decide

theorem prime_157223073785973192545395929848551 : Nat.Prime 157223073785973192545395929848551 := by
  apply certify 107 157223073785973192545395929848551 3 [2, 3, 3, 3, 5, 5, 7, 17, 23, 167, 223, 457, 743, 1777, 1893624835847]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_23
    · exact prime_167
    · exact prime_223
    · exact prime_457
    · exact prime_743
    · exact prime_1777
    · exact prime_1893624835847
  · decide

theorem prime_157450687973540656188679314123751 : Nat.Prime 157450687973540656188679314123751 := by
  apply certify 107 157450687973540656188679314123751 3 [2, 3, 3, 5, 5, 5, 5, 7, 1999373815537024205570530973]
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
    · exact prime_7
    · exact prime_1999373815537024205570530973
  · decide

theorem prime_158658227363440895307286112608951 : Nat.Prime 158658227363440895307286112608951 := by
  apply certify 107 158658227363440895307286112608951 3 [2, 3, 3, 5, 5, 7, 11, 23, 31, 39119, 164165572132599351649]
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
    · exact prime_23
    · exact prime_31
    · exact prime_39119
    · exact prime_164165572132599351649
  · decide

theorem prime_162241821445193490536908766115751 : Nat.Prime 162241821445193490536908766115751 := by
  apply certify 107 162241821445193490536908766115751 3 [2, 3, 3, 3, 3, 3, 5, 5, 5, 7, 599, 16693, 5879, 104047, 62376966793]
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
    · exact prime_5
    · exact prime_7
    · exact prime_599
    · exact prime_16693
    · exact prime_5879
    · exact prime_104047
    · exact prime_62376966793
  · decide

theorem prime_166147044687168891857329638723751 : Nat.Prime 166147044687168891857329638723751 := by
  apply certify 108 166147044687168891857329638723751 6 [2, 3, 3, 3, 5, 5, 5, 5, 7, 11, 23, 3203, 6221, 139502869972403549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_23
    · exact prime_3203
    · exact prime_6221
    · exact prime_139502869972403549
  · decide

theorem prime_170394126196632412413420611359831 : Nat.Prime 170394126196632412413420611359831 := by
  apply certify 108 170394126196632412413420611359831 6 [2, 3, 3, 3, 5, 7, 11, 13, 59, 78607, 81309593, 1671867122281]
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
    · exact prime_59
    · exact prime_78607
    · exact prime_81309593
    · exact prime_1671867122281
  · decide

theorem prime_175353803229302668086479487573751 : Nat.Prime 175353803229302668086479487573751 := by
  apply certify 108 175353803229302668086479487573751 3 [2, 3, 3, 5, 5, 5, 5, 7, 7, 15455821, 20581380787045851919]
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
    · exact prime_7
    · exact prime_7
    · exact prime_15455821
    · exact prime_20581380787045851919
  · decide

theorem prime_175715781750383813698171205974951 : Nat.Prime 175715781750383813698171205974951 := by
  apply certify 108 175715781750383813698171205974951 12 [2, 3, 3, 3, 5, 5, 7, 11, 31, 97, 562150818365880649810283]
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
    · exact prime_31
    · exact prime_97
    · exact prime_562150818365880649810283
  · decide

theorem prime_175888349533359013086620495062471 : Nat.Prime 175888349533359013086620495062471 := by
  apply certify 108 175888349533359013086620495062471 3 [2, 3, 3, 3, 5, 7, 13, 13, 31, 67, 257, 262819, 3925203582106237]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_31
    · exact prime_67
    · exact prime_257
    · exact prime_262819
    · exact prime_3925203582106237
  · decide

theorem prime_177694494493483603333740936645127 : Nat.Prime 177694494493483603333740936645127 := by
  apply certify 108 177694494493483603333740936645127 3 [2, 3, 3, 3, 17, 17, 19, 67, 580633, 15404664738257936969]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_17
    · exact prime_17
    · exact prime_19
    · exact prime_67
    · exact prime_580633
    · exact prime_15404664738257936969
  · decide

theorem prime_180035709626400948454207905135991 : Nat.Prime 180035709626400948454207905135991 := by
  apply certify 108 180035709626400948454207905135991 7 [2, 3, 3, 3, 3, 5, 7, 7, 1999651, 2268419392048625869621]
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
    · exact prime_7
    · exact prime_1999651
    · exact prime_2268419392048625869621
  · decide

theorem prime_182367609592847046803710946402551 : Nat.Prime 182367609592847046803710946402551 := by
  apply certify 108 182367609592847046803710946402551 12 [2, 3, 5, 5, 7, 7, 13, 17, 10211, 155797, 70573348818238219]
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
    · exact prime_17
    · exact prime_10211
    · exact prime_155797
    · exact prime_70573348818238219
  · decide

theorem prime_182524534242716067326026910736391 : Nat.Prime 182524534242716067326026910736391 := by
  apply certify 108 182524534242716067326026910736391 3 [2, 3, 3, 5, 7, 11, 17, 73, 433, 49014924322634391276691]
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
    · exact prime_73
    · exact prime_433
    · exact prime_49014924322634391276691
  · decide

theorem prime_184185498137295625273418829208951 : Nat.Prime 184185498137295625273418829208951 := by
  apply certify 108 184185498137295625273418829208951 6 [2, 3, 5, 5, 7, 7, 7, 13, 50341, 329317, 16610806257115691]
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
    · exact prime_13
    · exact prime_50341
    · exact prime_329317
    · exact prime_16610806257115691
  · decide

theorem prime_186262737841947636487613617408711 : Nat.Prime 186262737841947636487613617408711 := by
  apply certify 108 186262737841947636487613617408711 11 [2, 3, 3, 5, 7, 11, 17, 23, 397, 3337416223, 51881809033807]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_23
    · exact prime_397
    · exact prime_3337416223
    · exact prime_51881809033807
  · decide

theorem prime_186546575436834314018957572116199 : Nat.Prime 186546575436834314018957572116199 := by
  apply certify 108 186546575436834314018957572116199 6 [2, 3, 3, 3, 7, 7, 29, 67, 69677, 520757096437633146283]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_29
    · exact prime_67
    · exact prime_69677
    · exact prime_520757096437633146283
  · decide

theorem prime_188134514415579909256858733555287 : Nat.Prime 188134514415579909256858733555287 := by
  apply certify 108 188134514415579909256858733555287 3 [2, 3, 3, 3, 7, 67, 3449, 2271673, 948119030285132093]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_67
    · exact prime_3449
    · exact prime_2271673
    · exact prime_948119030285132093
  · decide

theorem prime_193311859885158235256837264973511 : Nat.Prime 193311859885158235256837264973511 := by
  apply certify 108 193311859885158235256837264973511 17 [2, 3, 3, 3, 3, 5, 7, 11, 13, 103406573, 283896647, 8121401741]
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
    · exact prime_13
    · exact prime_103406573
    · exact prime_283896647
    · exact prime_8121401741
  · decide

theorem prime_196120536489350192214818844923431 : Nat.Prime 196120536489350192214818844923431 := by
  apply certify 108 196120536489350192214818844923431 3 [2, 3, 3, 5, 7, 47, 419, 1382201, 11436666036278793077]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_47
    · exact prime_419
    · exact prime_1382201
    · exact prime_11436666036278793077
  · decide

theorem prime_196635360186550270110205283757751 : Nat.Prime 196635360186550270110205283757751 := by
  apply certify 108 196635360186550270110205283757751 3 [2, 3, 3, 5, 5, 5, 7, 151681, 82309483546055362893577]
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
    · exact prime_151681
    · exact prime_82309483546055362893577
  · decide

theorem prime_198813951413532958985786051103511 : Nat.Prime 198813951413532958985786051103511 := by
  apply certify 108 198813951413532958985786051103511 11 [2, 3, 3, 5, 7, 11, 11, 193, 15823, 45053, 18956191392147011]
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
    · exact prime_193
    · exact prime_15823
    · exact prime_45053
    · exact prime_18956191392147011
  · decide

theorem prime_199177823728904601184327580588551 : Nat.Prime 199177823728904601184327580588551 := by
  apply certify 108 199177823728904601184327580588551 6 [2, 3, 3, 5, 5, 7, 7, 13, 37, 829, 2393, 4409, 4789, 448337584483]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_37
    · exact prime_829
    · exact prime_2393
    · exact prime_4409
    · exact prime_4789
    · exact prime_448337584483
  · decide

theorem prime_199226029073249258711468934153751 : Nat.Prime 199226029073249258711468934153751 := by
  apply certify 108 199226029073249258711468934153751 3 [2, 3, 3, 3, 5, 5, 5, 5, 7, 11, 11, 11, 633572335947429457777997]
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
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_11
    · exact prime_633572335947429457777997
  · decide

theorem prime_200248382710427049237237308142967 : Nat.Prime 200248382710427049237237308142967 := by
  apply certify 108 200248382710427049237237308142967 3 [2, 3, 3, 7, 17, 19, 61759025333, 79670128260403099]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_19
    · exact prime_61759025333
    · exact prime_79670128260403099
  · decide

theorem prime_205261113031395769952840118219751 : Nat.Prime 205261113031395769952840118219751 := by
  apply certify 108 205261113031395769952840118219751 6 [2, 3, 3, 5, 5, 5, 7, 7, 17, 19, 5764021061937638773483853]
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
    · exact prime_7
    · exact prime_17
    · exact prime_19
    · exact prime_5764021061937638773483853
  · decide

theorem prime_209690883120718603341023492516311 : Nat.Prime 209690883120718603341023492516311 := by
  apply certify 108 209690883120718603341023492516311 7 [2, 3, 3, 5, 7, 7, 11, 11, 13, 1637, 18465605678832094726591]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_13
    · exact prime_1637
    · exact prime_18465605678832094726591
  · decide

theorem prime_210487591594833326105177665351351 : Nat.Prime 210487591594833326105177665351351 := by
  apply certify 108 210487591594833326105177665351351 3 [2, 3, 3, 5, 5, 7, 13, 5140112126857956681445120033]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_5140112126857956681445120033
  · decide

theorem prime_212008282636472453945068193313751 : Nat.Prime 212008282636472453945068193313751 := by
  apply certify 108 212008282636472453945068193313751 6 [2, 3, 5, 5, 5, 5, 17, 17, 43, 417379, 150436697, 72455420017]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_17
    · exact prime_17
    · exact prime_43
    · exact prime_417379
    · exact prime_150436697
    · exact prime_72455420017
  · decide

theorem prime_212194862370136415463282319641751 : Nat.Prime 212194862370136415463282319641751 := by
  apply certify 108 212194862370136415463282319641751 11 [2, 3, 3, 3, 5, 5, 5, 7, 653, 217588544993, 31607041191007]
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
    · exact prime_653
    · exact prime_217588544993
    · exact prime_31607041191007
  · decide

theorem prime_214512350866033276765383555903751 : Nat.Prime 214512350866033276765383555903751 := by
  apply certify 108 214512350866033276765383555903751 3 [2, 3, 3, 5, 5, 5, 5, 7, 7, 13, 98370421, 737773, 412451664007]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact prime_98370421
    · exact prime_737773
    · exact prime_412451664007
  · decide

theorem prime_214558872243525748378652644671751 : Nat.Prime 214558872243525748378652644671751 := by
  apply certify 108 214558872243525748378652644671751 23 [2, 3, 3, 5, 5, 5, 7, 23, 23, 25751957541155909428229681]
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
    · exact prime_23
    · exact prime_25751957541155909428229681
  · decide

theorem prime_215509262172128142180209614856791 : Nat.Prime 215509262172128142180209614856791 := by
  apply certify 108 215509262172128142180209614856791 3 [2, 3, 3, 3, 5, 7, 23, 9805561, 505596261591354580037]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_23
    · exact prime_9805561
    · exact prime_505596261591354580037
  · decide

theorem prime_224832816766157702228056868808151 : Nat.Prime 224832816766157702228056868808151 := by
  apply certify 108 224832816766157702228056868808151 6 [2, 3, 3, 5, 5, 7, 31, 2302435399551026136488037571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_31
    · exact prime_2302435399551026136488037571
  · decide

theorem prime_228491464422817503001636751845351 : Nat.Prime 228491464422817503001636751845351 := by
  apply certify 108 228491464422817503001636751845351 6 [2, 3, 3, 3, 3, 3, 3, 5, 5, 11, 13, 233, 239, 463, 1700206209584241701]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_233
    · exact prime_239
    · exact prime_463
    · exact prime_1700206209584241701
  · decide

theorem prime_229269549172096535137234558148791 : Nat.Prime 229269549172096535137234558148791 := by
  apply certify 108 229269549172096535137234558148791 7 [2, 3, 3, 5, 7, 7, 11, 11, 13, 163, 7159, 28322989939054660559]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_13
    · exact prime_163
    · exact prime_7159
    · exact prime_28322989939054660559
  · decide

theorem prime_232269452301819869484533729690311 : Nat.Prime 232269452301819869484533729690311 := by
  apply certify 108 232269452301819869484533729690311 7 [2, 3, 3, 5, 7, 13, 41, 43, 131, 229, 653, 13721, 59848071170429]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_41
    · exact prime_43
    · exact prime_131
    · exact prime_229
    · exact prime_653
    · exact prime_13721
    · exact prime_59848071170429
  · decide

theorem prime_237487936120703776893653975203927 : Nat.Prime 237487936120703776893653975203927 := by
  apply certify 108 237487936120703776893653975203927 6 [2, 3, 11, 13, 29, 19603103651, 486890646236022593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_13
    · exact prime_29
    · exact prime_19603103651
    · exact prime_486890646236022593
  · decide

theorem prime_237895629178093414632940317865111 : Nat.Prime 237895629178093414632940317865111 := by
  apply certify 108 237895629178093414632940317865111 7 [2, 3, 3, 5, 7, 7, 13, 19, 43, 1663, 781567, 3907725072738131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_43
    · exact prime_1663
    · exact prime_781567
    · exact prime_3907725072738131
  · decide

theorem prime_238310949233390961640239659676727 : Nat.Prime 238310949233390961640239659676727 := by
  apply certify 108 238310949233390961640239659676727 5 [2, 3, 3, 3, 7, 13, 19, 3111659, 820282121383881954179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_3111659
    · exact prime_820282121383881954179
  · decide

theorem prime_238406584727853061913393533821751 : Nat.Prime 238406584727853061913393533821751 := by
  apply certify 108 238406584727853061913393533821751 7 [2, 3, 5, 5, 5, 7, 7, 7, 11, 17, 2861, 18371, 94291078102528199]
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
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_2861
    · exact prime_18371
    · exact prime_94291078102528199
  · decide

theorem prime_239086588633587197215347687459751 : Nat.Prime 239086588633587197215347687459751 := by
  apply certify 108 239086588633587197215347687459751 6 [2, 3, 3, 5, 5, 5, 7, 7, 41, 52892337510887052091222319]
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
    · exact prime_7
    · exact prime_41
    · exact prime_52892337510887052091222319
  · decide

theorem prime_242821006317947928147270553819351 : Nat.Prime 242821006317947928147270553819351 := by
  apply certify 108 242821006317947928147270553819351 11 [2, 3, 3, 3, 5, 5, 7, 7, 13, 19, 19, 503, 577, 1979, 38851, 35052101267]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_19
    · exact prime_503
    · exact prime_577
    · exact prime_1979
    · exact prime_38851
    · exact prime_35052101267
  · decide

theorem prime_243063785329232244549508966700071 : Nat.Prime 243063785329232244549508966700071 := by
  apply certify 108 243063785329232244549508966700071 17 [2, 3, 3, 5, 7, 11, 13, 19, 63589, 203999, 10946619824851847]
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
    · exact prime_19
    · exact prime_63589
    · exact prime_203999
    · exact prime_10946619824851847
  · decide

theorem prime_247002371631087441104340580176391 : Nat.Prime 247002371631087441104340580176391 := by
  apply certify 108 247002371631087441104340580176391 3 [2, 3, 5, 7, 17, 23, 4051, 922357, 29056697, 27707512331]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_23
    · exact prime_4051
    · exact prime_922357
    · exact prime_29056697
    · exact prime_27707512331
  · decide

theorem prime_248808875845935676479095200903591 : Nat.Prime 248808875845935676479095200903591 := by
  apply certify 108 248808875845935676479095200903591 3 [2, 3, 5, 7, 11, 13, 47, 31393, 2525273, 2223676075571891]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_47
    · exact prime_31393
    · exact prime_2525273
    · exact prime_2223676075571891
  · decide

theorem prime_255621475594863202207440592719031 : Nat.Prime 255621475594863202207440592719031 := by
  apply certify 108 255621475594863202207440592719031 6 [2, 3, 5, 7, 7, 11, 23, 9661, 71143855871602430402653]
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
    · exact prime_9661
    · exact prime_71143855871602430402653
  · decide

theorem prime_256733904789970462621638554170951 : Nat.Prime 256733904789970462621638554170951 := by
  apply certify 108 256733904789970462621638554170951 13 [2, 3, 3, 3, 3, 5, 5, 7, 7, 7, 11, 71, 2569529, 92093615990781257]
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
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_71
    · exact prime_2569529
    · exact prime_92093615990781257
  · decide

theorem prime_265776409786556525624523490352311 : Nat.Prime 265776409786556525624523490352311 := by
  apply certify 108 265776409786556525624523490352311 3 [2, 3, 3, 3, 5, 7, 11, 19, 22013, 30565331238697380911287]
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
    · exact prime_19
    · exact prime_22013
    · exact prime_30565331238697380911287
  · decide

theorem prime_271146509414768471832972457863751 : Nat.Prime 271146509414768471832972457863751 := by
  apply certify 108 271146509414768471832972457863751 3 [2, 3, 3, 3, 3, 3, 5, 5, 5, 5, 7, 127523343640102749833261591]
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
    · exact prime_5
    · exact prime_7
    · exact prime_127523343640102749833261591
  · decide

theorem prime_280574778263757318117816829539751 : Nat.Prime 280574778263757318117816829539751 := by
  apply certify 108 280574778263757318117816829539751 14 [2, 3, 3, 3, 5, 5, 5, 7, 11, 13, 14723, 2820424418131141155079]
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
    · exact prime_11
    · exact prime_13
    · exact prime_14723
    · exact prime_2820424418131141155079
  · decide

theorem prime_283428704526844594745834972112151 : Nat.Prime 283428704526844594745834972112151 := by
  apply certify 108 283428704526844594745834972112151 12 [2, 3, 3, 5, 5, 7, 19, 5378437, 880488303439697223587]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_5378437
    · exact prime_880488303439697223587
  · decide

theorem prime_285185264295160962890996736054151 : Nat.Prime 285185264295160962890996736054151 := by
  apply certify 108 285185264295160962890996736054151 11 [2, 3, 3, 5, 5, 7, 7, 131, 13071577751, 7552994727909623]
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
    · exact prime_131
    · exact prime_13071577751
    · exact prime_7552994727909623
  · decide

theorem prime_287602806043544326564196171150311 : Nat.Prime 287602806043544326564196171150311 := by
  apply certify 108 287602806043544326564196171150311 7 [2, 3, 5, 7, 7, 13, 15049859028966212797707805921]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_15049859028966212797707805921
  · decide

theorem prime_288120916094040859848498617149351 : Nat.Prime 288120916094040859848498617149351 := by
  apply certify 108 288120916094040859848498617149351 6 [2, 3, 3, 3, 5, 5, 13, 13, 59, 8999, 2378526806641367276189]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_59
    · exact prime_8999
    · exact prime_2378526806641367276189
  · decide

theorem prime_296682121034655730099608632258167 : Nat.Prime 296682121034655730099608632258167 := by
  apply certify 108 296682121034655730099608632258167 3 [2, 3, 7, 7, 7, 7, 43, 2687, 26393, 24297569, 277945892813]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_43
    · exact prime_2687
    · exact prime_26393
    · exact prime_24297569
    · exact prime_277945892813
  · decide

theorem prime_296897904612308632100505035332951 : Nat.Prime 296897904612308632100505035332951 := by
  apply certify 108 296897904612308632100505035332951 6 [2, 3, 3, 5, 5, 7, 11, 13151, 10139, 64261371870497632267]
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
    · exact prime_13151
    · exact prime_10139
    · exact prime_64261371870497632267
  · decide

theorem prime_297793015819567149598357757109751 : Nat.Prime 297793015819567149598357757109751 := by
  apply certify 108 297793015819567149598357757109751 3 [2, 3, 3, 3, 3, 5, 5, 5, 67, 3461, 105977, 8300129, 72096903889]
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
    · exact prime_5
    · exact prime_67
    · exact prime_3461
    · exact prime_105977
    · exact prime_8300129
    · exact prime_72096903889
  · decide

theorem prime_304248224832162800574779949304751 : Nat.Prime 304248224832162800574779949304751 := by
  apply certify 108 304248224832162800574779949304751 11 [2, 5, 5, 5, 7, 11, 13, 859, 2099, 758258399, 889264867541]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_859
    · exact prime_2099
    · exact prime_758258399
    · exact prime_889264867541
  · decide

theorem prime_309612556723570043437090305843751 : Nat.Prime 309612556723570043437090305843751 := by
  apply certify 108 309612556723570043437090305843751 6 [2, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 7, 11, 19, 769997, 36193360718800619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_769997
    · exact prime_36193360718800619
  · decide

theorem prime_311612998568213596637939574277351 : Nat.Prime 311612998568213596637939574277351 := by
  apply certify 108 311612998568213596637939574277351 6 [2, 3, 3, 3, 3, 3, 5, 5, 7, 13, 19, 14833522484664348270388201]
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
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_14833522484664348270388201
  · decide

theorem prime_311618707768916258992218592877671 : Nat.Prime 311618707768916258992218592877671 := by
  apply certify 108 311618707768916258992218592877671 3 [2, 3, 5, 7, 7, 23, 9216761543002551286371446107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_23
    · exact prime_9216761543002551286371446107
  · decide

theorem prime_314041651846466823570575397678391 : Nat.Prime 314041651846466823570575397678391 := by
  apply certify 108 314041651846466823570575397678391 13 [2, 3, 3, 3, 3, 5, 7, 349, 1039, 2711, 4789, 11764916929632193]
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
    · exact prime_349
    · exact prime_1039
    · exact prime_2711
    · exact prime_4789
    · exact prime_11764916929632193
  · decide

theorem prime_314378442207538414239435821403751 : Nat.Prime 314378442207538414239435821403751 := by
  apply certify 108 314378442207538414239435821403751 6 [2, 3, 3, 3, 5, 5, 5, 5, 7, 7, 17, 140191, 235483, 338730486151301]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_140191
    · exact prime_235483
    · exact prime_338730486151301
  · decide

theorem prime_315345939798941196174763274964151 : Nat.Prime 315345939798941196174763274964151 := by
  apply certify 108 315345939798941196174763274964151 3 [2, 3, 3, 3, 3, 5, 5, 7, 7, 13, 43, 79, 743, 48429326283706984309]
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
    · exact prime_7
    · exact prime_13
    · exact prime_43
    · exact prime_79
    · exact prime_743
    · exact prime_48429326283706984309
  · decide

theorem prime_323020879154946719597381585524471 : Nat.Prime 323020879154946719597381585524471 := by
  apply certify 108 323020879154946719597381585524471 14 [2, 3, 3, 5, 7, 11, 13, 13, 13, 21216185468374276584518807]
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
    · exact prime_13
    · exact prime_21216185468374276584518807
  · decide

theorem prime_328425679394292645502271029232551 : Nat.Prime 328425679394292645502271029232551 := by
  apply certify 109 328425679394292645502271029232551 3 [2, 3, 3, 3, 3, 3, 5, 5, 7, 23, 43, 59, 379, 6907, 25280509349232617]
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
    · exact prime_23
    · exact prime_43
    · exact prime_59
    · exact prime_379
    · exact prime_6907
    · exact prime_25280509349232617
  · decide

theorem prime_333178402902520607381160138757831 : Nat.Prime 333178402902520607381160138757831 := by
  apply certify 109 333178402902520607381160138757831 7 [2, 3, 5, 7, 11, 13, 3391, 3271852524773178334308571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_3391
    · exact prime_3271852524773178334308571
  · decide

theorem prime_339662967096186492750046596658951 : Nat.Prime 339662967096186492750046596658951 := by
  apply certify 109 339662967096186492750046596658951 3 [2, 3, 3, 5, 5, 7, 19, 251, 1297, 18959, 2301163, 399583491793]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_251
    · exact prime_1297
    · exact prime_18959
    · exact prime_2301163
    · exact prime_399583491793
  · decide

theorem prime_343539372440283010330266258093751 : Nat.Prime 343539372440283010330266258093751 := by
  apply certify 109 343539372440283010330266258093751 3 [2, 3, 5, 5, 5, 5, 5, 5, 13, 13, 163, 92382019, 1439936972745521]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_13
    · exact prime_13
    · exact prime_163
    · exact prime_92382019
    · exact prime_1439936972745521
  · decide

theorem prime_346526811151820622977463208567351 : Nat.Prime 346526811151820622977463208567351 := by
  apply certify 109 346526811151820622977463208567351 12 [2, 3, 3, 5, 5, 7, 7, 13, 577, 343303, 6102832975988827889]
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
    · exact prime_13
    · exact prime_577
    · exact prime_343303
    · exact prime_6102832975988827889
  · decide

theorem prime_358329679285254007080774899136151 : Nat.Prime 358329679285254007080774899136151 := by
  apply certify 109 358329679285254007080774899136151 3 [2, 3, 3, 5, 5, 7, 19, 1931, 9883, 30763, 10198090730606341]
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
    · exact prime_1931
    · exact prime_9883
    · exact prime_30763
    · exact prime_10198090730606341
  · decide

theorem prime_363233924900978180692292141787751 : Nat.Prime 363233924900978180692292141787751 := by
  apply certify 109 363233924900978180692292141787751 7 [2, 3, 5, 5, 5, 7, 13, 23, 231396034337300959192414169]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_231396034337300959192414169
  · decide

theorem prime_365580329299664657673715697751751 : Nat.Prime 365580329299664657673715697751751 := by
  apply certify 109 365580329299664657673715697751751 7 [2, 3, 3, 3, 3, 5, 5, 5, 7, 7, 113, 251, 1483, 8759279735112384407]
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
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_113
    · exact prime_251
    · exact prime_1483
    · exact prime_8759279735112384407
  · decide

theorem prime_367713349560235529475530724677431 : Nat.Prime 367713349560235529475530724677431 := by
  apply certify 109 367713349560235529475530724677431 3 [2, 3, 3, 3, 3, 3, 3, 5, 11, 13, 17, 19, 7879, 5813, 1540621, 15476618309]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_17
    · exact prime_19
    · exact prime_7879
    · exact prime_5813
    · exact prime_1540621
    · exact prime_15476618309
  · decide

theorem prime_378239221676500997754637474572151 : Nat.Prime 378239221676500997754637474572151 := by
  apply certify 109 378239221676500997754637474572151 3 [2, 3, 3, 5, 5, 7, 7, 7, 7, 7, 31, 673, 1277, 124081493, 15128267027]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_31
    · exact prime_673
    · exact prime_1277
    · exact prime_124081493
    · exact prime_15128267027
  · decide

theorem prime_378600337071844939962629605456951 : Nat.Prime 378600337071844939962629605456951 := by
  apply certify 109 378600337071844939962629605456951 15 [2, 3, 5, 5, 19, 37, 41, 87569033311786869273989431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_19
    · exact prime_37
    · exact prime_41
    · exact prime_87569033311786869273989431
  · decide

theorem prime_378674289295896287488446593364151 : Nat.Prime 378674289295896287488446593364151 := by
  apply certify 109 378674289295896287488446593364151 6 [2, 3, 3, 3, 5, 5, 7, 13, 11827, 260624993428628820541897]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_11827
    · exact prime_260624993428628820541897
  · decide

theorem prime_382029884359811921084245324953751 : Nat.Prime 382029884359811921084245324953751 := by
  apply certify 109 382029884359811921084245324953751 6 [2, 3, 3, 5, 5, 5, 5, 7, 13, 79, 4723634989997829042323863]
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
    · exact prime_7
    · exact prime_13
    · exact prime_79
    · exact prime_4723634989997829042323863
  · decide

theorem prime_386460940917956711216890348122871 : Nat.Prime 386460940917956711216890348122871 := by
  apply certify 109 386460940917956711216890348122871 3 [2, 3, 5, 7, 7, 11, 31, 1151, 669820707389255116880431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_31
    · exact prime_1151
    · exact prime_669820707389255116880431
  · decide

theorem prime_388238831296154121338195155334551 : Nat.Prime 388238831296154121338195155334551 := by
  apply certify 109 388238831296154121338195155334551 3 [2, 3, 3, 5, 5, 7, 7, 11, 1314577541, 1217619189037018301]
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
    · exact prime_11
    · exact prime_1314577541
    · exact prime_1217619189037018301
  · decide

theorem prime_390265532679334301763932541955111 : Nat.Prime 390265532679334301763932541955111 := by
  apply certify 109 390265532679334301763932541955111 15 [2, 3, 5, 7, 11, 11, 23, 23, 43, 251, 11657, 230765502786261299]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_23
    · exact prime_23
    · exact prime_43
    · exact prime_251
    · exact prime_11657
    · exact prime_230765502786261299
  · decide

theorem prime_397224211775864938949756056161511 : Nat.Prime 397224211775864938949756056161511 := by
  apply certify 109 397224211775864938949756056161511 7 [2, 3, 3, 5, 7, 67, 149, 331, 659863, 47575403, 6078128041]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_67
    · exact prime_149
    · exact prime_331
    · exact prime_659863
    · exact prime_47575403
    · exact prime_6078128041
  · decide

theorem prime_408309992003264981499622536059431 : Nat.Prime 408309992003264981499622536059431 := by
  apply certify 109 408309992003264981499622536059431 3 [2, 3, 3, 3, 5, 7, 11, 17, 647, 661, 3167, 88817, 9603658179277]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_647
    · exact prime_661
    · exact prime_3167
    · exact prime_88817
    · exact prime_9603658179277
  · decide

theorem prime_415685271324547499660372971333351 : Nat.Prime 415685271324547499660372971333351 := by
  apply certify 109 415685271324547499660372971333351 3 [2, 3, 3, 3, 3, 5, 5, 7, 11, 11, 13, 5479, 13933, 304286887, 401285693]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact prime_13
    · exact prime_5479
    · exact prime_13933
    · exact prime_304286887
    · exact prime_401285693
  · decide

theorem prime_423774272532231005813617205812951 : Nat.Prime 423774272532231005813617205812951 := by
  apply certify 109 423774272532231005813617205812951 6 [2, 3, 3, 5, 5, 7, 11, 11, 277, 4013829253501123152511729]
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
    · exact prime_11
    · exact prime_277
    · exact prime_4013829253501123152511729
  · decide

theorem prime_441678865578226622616895700425351 : Nat.Prime 441678865578226622616895700425351 := by
  apply certify 109 441678865578226622616895700425351 3 [2, 3, 5, 5, 7, 7, 11, 13, 13, 11135737, 29077, 99832357747391]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_13
    · exact prime_11135737
    · exact prime_29077
    · exact prime_99832357747391
  · decide

theorem prime_455243438715977957723693422603351 : Nat.Prime 455243438715977957723693422603351 := by
  apply certify 109 455243438715977957723693422603351 6 [2, 3, 5, 5, 7, 11, 11, 17, 193, 1092100976394273104802527]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_17
    · exact prime_193
    · exact prime_1092100976394273104802527
  · decide

theorem prime_462120942649229855185121206197031 : Nat.Prime 462120942649229855185121206197031 := by
  apply certify 109 462120942649229855185121206197031 6 [2, 3, 3, 3, 5, 7, 7, 23, 37, 1993, 20594864909855535209327]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_23
    · exact prime_37
    · exact prime_1993
    · exact prime_20594864909855535209327
  · decide

theorem prime_470502671911563160914727310559751 : Nat.Prime 470502671911563160914727310559751 := by
  apply certify 109 470502671911563160914727310559751 3 [2, 3, 5, 5, 5, 7, 7, 13, 984830291808609441998382649]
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
    · exact prime_13
    · exact prime_984830291808609441998382649
  · decide

theorem prime_474059238970238759727190173968551 : Nat.Prime 474059238970238759727190173968551 := by
  apply certify 109 474059238970238759727190173968551 6 [2, 3, 3, 3, 5, 5, 7, 7, 13, 551263723437686795426699429]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_551263723437686795426699429
  · decide

theorem prime_474468349952067831131871019551751 : Nat.Prime 474468349952067831131871019551751 := by
  apply certify 109 474468349952067831131871019551751 3 [2, 3, 3, 5, 5, 5, 7, 31469, 1280901527, 747356822701603]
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
    · exact prime_31469
    · exact prime_1280901527
    · exact prime_747356822701603
  · decide

theorem prime_481843867022926333822981951413751 : Nat.Prime 481843867022926333822981951413751 := by
  apply certify 109 481843867022926333822981951413751 6 [2, 3, 3, 5, 5, 5, 5, 7, 7, 47, 241883, 76887285562804597591]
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
    · exact prime_47
    · exact prime_241883
    · exact prime_76887285562804597591
  · decide

theorem prime_482254571417865486550657329063511 : Nat.Prime 482254571417865486550657329063511 := by
  apply certify 109 482254571417865486550657329063511 3 [2, 3, 3, 3, 3, 3, 3, 5, 11, 13, 29, 277, 20411, 2821439470910134891]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_13
    · exact prime_29
    · exact prime_277
    · exact prime_20411
    · exact prime_2821439470910134891
  · decide

theorem prime_485040676021041639461157636208951 : Nat.Prime 485040676021041639461157636208951 := by
  apply certify 109 485040676021041639461157636208951 3 [2, 3, 5, 5, 7, 7, 13, 83, 293, 208738114580703917124731]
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
    · exact prime_293
    · exact prime_208738114580703917124731
  · decide

theorem prime_495116838489163444632638472249751 : Nat.Prime 495116838489163444632638472249751 := by
  apply certify 109 495116838489163444632638472249751 3 [2, 3, 5, 5, 5, 7, 7, 17, 919, 8599, 100285460118148399421]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_17
    · exact prime_919
    · exact prime_8599
    · exact prime_100285460118148399421
  · decide

theorem prime_506937430271753093968102123397191 : Nat.Prime 506937430271753093968102123397191 := by
  apply certify 109 506937430271753093968102123397191 6 [2, 3, 3, 5, 13, 23, 23, 839, 2239, 219490279, 1986467574037]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_23
    · exact prime_23
    · exact prime_839
    · exact prime_2239
    · exact prime_219490279
    · exact prime_1986467574037
  · decide

theorem prime_511261078012188211239918751023751 : Nat.Prime 511261078012188211239918751023751 := by
  apply certify 109 511261078012188211239918751023751 3 [2, 3, 3, 3, 5, 5, 5, 5, 7, 7, 13, 23780967638220278445952381]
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
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_23780967638220278445952381
  · decide

theorem prime_515927454960347586846293265957751 : Nat.Prime 515927454960347586846293265957751 := by
  apply certify 109 515927454960347586846293265957751 11 [2, 3, 5, 5, 5, 7, 13, 17, 17333, 218804527, 117248426226101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_17
    · exact prime_17333
    · exact prime_218804527
    · exact prime_117248426226101
  · decide

theorem prime_531382746385004920140082317092551 : Nat.Prime 531382746385004920140082317092551 := by
  apply certify 109 531382746385004920140082317092551 3 [2, 3, 3, 5, 5, 7, 7, 17, 19, 23, 101, 5827499, 5511437863163041]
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
    · exact prime_17
    · exact prime_19
    · exact prime_23
    · exact prime_101
    · exact prime_5827499
    · exact prime_5511437863163041
  · decide

theorem prime_535443583916174065004390883715351 : Nat.Prime 535443583916174065004390883715351 := by
  apply certify 109 535443583916174065004390883715351 7 [2, 3, 3, 5, 5, 7, 7, 11, 11, 13, 31, 59, 443, 677, 53609, 825443, 635983]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_11
    · exact prime_11
    · exact prime_13
    · exact prime_31
    · exact prime_59
    · exact prime_443
    · exact prime_677
    · exact prime_53609
    · exact prime_825443
    · exact prime_635983
  · decide

theorem prime_544893593521862995537794693163831 : Nat.Prime 544893593521862995537794693163831 := by
  apply certify 109 544893593521862995537794693163831 11 [2, 3, 3, 3, 5, 7, 11, 19, 19, 199, 201049, 1814658957668646007]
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
    · exact prime_19
    · exact prime_19
    · exact prime_199
    · exact prime_201049
    · exact prime_1814658957668646007
  · decide

theorem prime_547287214258369452551385302385751 : Nat.Prime 547287214258369452551385302385751 := by
  apply certify 109 547287214258369452551385302385751 7 [2, 3, 3, 5, 5, 5, 7, 7, 23, 113, 113, 139, 121601009648168192011]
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
    · exact prime_23
    · exact prime_113
    · exact prime_113
    · exact prime_139
    · exact prime_121601009648168192011
  · decide

theorem prime_552136539448622521147879952157751 : Nat.Prime 552136539448622521147879952157751 := by
  apply certify 109 552136539448622521147879952157751 3 [2, 3, 5, 5, 5, 7, 19, 577, 9593073488723933249899097]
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
    · exact prime_577
    · exact prime_9593073488723933249899097
  · decide

theorem prime_552162072371057172105427620213031 : Nat.Prime 552162072371057172105427620213031 := by
  apply certify 109 552162072371057172105427620213031 6 [2, 3, 3, 3, 3, 5, 7, 7, 7, 13, 29, 41, 367, 350345192047806004639]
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
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_29
    · exact prime_41
    · exact prime_367
    · exact prime_350345192047806004639
  · decide

theorem prime_558252015360575907735739018794151 : Nat.Prime 558252015360575907735739018794151 := by
  apply certify 109 558252015360575907735739018794151 3 [2, 3, 3, 3, 5, 5, 7, 11, 13, 22091, 1329541, 14065181587097759]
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
    · exact prime_11
    · exact prime_13
    · exact prime_22091
    · exact prime_1329541
    · exact prime_14065181587097759
  · decide

theorem prime_593017051311864320240574703635751 : Nat.Prime 593017051311864320240574703635751 := by
  apply certify 109 593017051311864320240574703635751 6 [2, 3, 3, 5, 5, 5, 7, 37651876273769163189877758961]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_37651876273769163189877758961
  · decide

theorem prime_632701538747311871711934416483191 : Nat.Prime 632701538747311871711934416483191 := by
  apply certify 109 632701538747311871711934416483191 3 [2, 3, 3, 3, 3, 3, 5, 7, 19, 1957676718794863305522864001]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_1957676718794863305522864001
  · decide

theorem prime_636433348898065456195225231580551 : Nat.Prime 636433348898065456195225231580551 := by
  apply certify 109 636433348898065456195225231580551 3 [2, 3, 3, 3, 5, 5, 7, 67, 25447, 39501148906998164996251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_67
    · exact prime_25447
    · exact prime_39501148906998164996251
  · decide

theorem prime_649746101150246352114042254646391 : Nat.Prime 649746101150246352114042254646391 := by
  apply certify 110 649746101150246352114042254646391 6 [2, 3, 3, 5, 7, 13, 13, 29, 43, 691693, 7075165350572926147]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_13
    · exact prime_29
    · exact prime_43
    · exact prime_691693
    · exact prime_7075165350572926147
  · decide

theorem prime_652574142382821979760579090478871 : Nat.Prime 652574142382821979760579090478871 := by
  apply certify 110 652574142382821979760579090478871 3 [2, 3, 3, 5, 7, 37, 1621, 17270486553782706115666537]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_37
    · exact prime_1621
    · exact prime_17270486553782706115666537
  · decide

theorem prime_665871608847519637831586415777751 : Nat.Prime 665871608847519637831586415777751 := by
  apply certify 110 665871608847519637831586415777751 6 [2, 3, 3, 3, 5, 5, 5, 7, 7, 2013217260309961112113639957]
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
    · exact prime_7
    · exact prime_2013217260309961112113639957
  · decide

theorem prime_667158550040874394235082024156007 : Nat.Prime 667158550040874394235082024156007 := by
  apply certify 110 667158550040874394235082024156007 3 [2, 3, 3, 3, 7, 7, 19, 15937, 872731, 14050051, 67907968627]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_19
    · exact prime_15937
    · exact prime_872731
    · exact prime_14050051
    · exact prime_67907968627
  · decide

theorem prime_673794177719436930050058978054151 : Nat.Prime 673794177719436930050058978054151 := by
  apply certify 110 673794177719436930050058978054151 3 [2, 3, 5, 5, 7, 7, 13, 67, 105249916464683947616713759]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_67
    · exact prime_105249916464683947616713759
  · decide

theorem prime_675230749006285068384889656717751 : Nat.Prime 675230749006285068384889656717751 := by
  apply certify 110 675230749006285068384889656717751 12 [2, 3, 3, 5, 5, 5, 7, 193, 15629, 267493, 53133782221835177]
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
    · exact prime_193
    · exact prime_15629
    · exact prime_267493
    · exact prime_53133782221835177
  · decide

theorem prime_676482973974513093393992102304007 : Nat.Prime 676482973974513093393992102304007 := by
  apply certify 110 676482973974513093393992102304007 3 [2, 3, 3, 3, 3, 7, 7, 13, 100999, 64906075386996421342201]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_100999
    · exact prime_64906075386996421342201
  · decide

theorem prime_687353698531016711566431451323751 : Nat.Prime 687353698531016711566431451323751 := by
  apply certify 110 687353698531016711566431451323751 3 [2, 3, 3, 5, 5, 5, 5, 7, 7, 13, 23, 109, 1657, 23089337754377793277]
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
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_23
    · exact prime_109
    · exact prime_1657
    · exact prime_23089337754377793277
  · decide

theorem prime_694327313972032094877628233230551 : Nat.Prime 694327313972032094877628233230551 := by
  apply certify 110 694327313972032094877628233230551 3 [2, 3, 3, 5, 5, 7, 7, 19, 167, 28789, 1667647, 9649447, 21421627]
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
    · exact prime_19
    · exact prime_167
    · exact prime_28789
    · exact prime_1667647
    · exact prime_9649447
    · exact prime_21421627
  · decide

theorem prime_697324676104004109138990836331551 : Nat.Prime 697324676104004109138990836331551 := by
  apply certify 110 697324676104004109138990836331551 14 [2, 5, 5, 7, 7, 7, 359, 1787, 8248363, 7683943146737423]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_359
    · exact prime_1787
    · exact prime_8248363
    · exact prime_7683943146737423
  · decide

theorem prime_697849654381665058105406741685127 : Nat.Prime 697849654381665058105406741685127 := by
  apply certify 110 697849654381665058105406741685127 3 [2, 3, 7, 23, 79, 941, 9717801564436138131705899]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_23
    · exact prime_79
    · exact prime_941
    · exact prime_9717801564436138131705899
  · decide

theorem prime_698565267126256361975869146832951 : Nat.Prime 698565267126256361975869146832951 := by
  apply certify 110 698565267126256361975869146832951 6 [2, 3, 5, 5, 7, 7, 7, 11, 286873, 4302681995284735999757]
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
    · exact prime_286873
    · exact prime_4302681995284735999757
  · decide

end OrdowskiPrimes.Supplement
