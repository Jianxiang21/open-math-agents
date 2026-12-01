import PrimeBlock18

namespace OrdowskiPrimes.Supplement
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_699750729224200735551301139673751 : Nat.Prime 699750729224200735551301139673751 := by
  apply certify 110 699750729224200735551301139673751 6 [2, 3, 3, 3, 5, 5, 5, 5, 7, 7, 7, 11, 17, 323246518451167242331877]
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
    · exact prime_7
    · exact prime_11
    · exact prime_17
    · exact prime_323246518451167242331877
  · decide

theorem prime_708081027754722995901551935479751 : Nat.Prime 708081027754722995901551935479751 := by
  apply certify 110 708081027754722995901551935479751 3 [2, 3, 3, 5, 5, 5, 7, 7, 13, 178501, 2767708542509377648343]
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
    · exact prime_13
    · exact prime_178501
    · exact prime_2767708542509377648343
  · decide

theorem prime_716947553718606611184047217289351 : Nat.Prime 716947553718606611184047217289351 := by
  apply certify 110 716947553718606611184047217289351 3 [2, 3, 3, 3, 3, 5, 5, 7, 31, 83, 107, 2162838019, 42470440451729]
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
    · exact prime_31
    · exact prime_83
    · exact prime_107
    · exact prime_2162838019
    · exact prime_42470440451729
  · decide

theorem prime_729667507344253252315941069873751 : Nat.Prime 729667507344253252315941069873751 := by
  apply certify 110 729667507344253252315941069873751 6 [2, 3, 5, 5, 5, 5, 19, 43, 89, 353, 641, 5971549, 1980441147733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_19
    · exact prime_43
    · exact prime_89
    · exact prime_353
    · exact prime_641
    · exact prime_5971549
    · exact prime_1980441147733
  · decide

theorem prime_752998298567685908400406319653351 : Nat.Prime 752998298567685908400406319653351 := by
  apply certify 110 752998298567685908400406319653351 12 [2, 3, 3, 5, 5, 7, 7, 13, 93719, 804449, 1630261, 21372668389]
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
    · exact prime_93719
    · exact prime_804449
    · exact prime_1630261
    · exact prime_21372668389
  · decide

theorem prime_774906637916968983498721908183751 : Nat.Prime 774906637916968983498721908183751 := by
  apply certify 110 774906637916968983498721908183751 6 [2, 3, 3, 5, 5, 5, 5, 7, 7, 23, 1657, 11959, 7099871, 434415297773]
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
    · exact prime_23
    · exact prime_1657
    · exact prime_11959
    · exact prime_7099871
    · exact prime_434415297773
  · decide

theorem prime_784152002115463937078585691222967 : Nat.Prime 784152002115463937078585691222967 := by
  apply certify 110 784152002115463937078585691222967 3 [2, 3, 3, 3, 3, 3, 3, 7, 37, 500180803, 4151604252635576251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_37
    · exact prime_500180803
    · exact prime_4151604252635576251
  · decide

theorem prime_787476717634361776516896396163351 : Nat.Prime 787476717634361776516896396163351 := by
  apply certify 110 787476717634361776516896396163351 34 [2, 3, 5, 5, 7, 7, 7, 7, 13, 149, 1487, 2087, 363740169613435913]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_7
    · exact prime_13
    · exact prime_149
    · exact prime_1487
    · exact prime_2087
    · exact prime_363740169613435913
  · decide

theorem prime_788540754555705266021669358673351 : Nat.Prime 788540754555705266021669358673351 := by
  apply certify 110 788540754555705266021669358673351 3 [2, 3, 3, 5, 5, 7, 7, 13, 251, 563, 26893, 27847, 1231859, 21101407]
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
    · exact prime_251
    · exact prime_563
    · exact prime_26893
    · exact prime_27847
    · exact prime_1231859
    · exact prime_21101407
  · decide

end OrdowskiPrimes.Supplement
