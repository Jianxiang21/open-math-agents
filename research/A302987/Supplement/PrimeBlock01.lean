import PrimeBlock00

namespace OrdowskiPrimes.Supplement
open OrdowskiPrimes.Certificates
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem prime_2389 : Nat.Prime 2389 := by
  apply certify 12 2389 2 [2, 2, 3, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_199
  · decide

theorem prime_2393 : Nat.Prime 2393 := by
  apply certify 12 2393 3 [2, 2, 2, 13, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_23
  · decide

theorem prime_2399 : Nat.Prime 2399 := by
  apply certify 12 2399 11 [2, 11, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_109
  · decide

theorem prime_2411 : Nat.Prime 2411 := by
  apply certify 12 2411 6 [2, 5, 241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_241
  · decide

theorem prime_2417 : Nat.Prime 2417 := by
  apply certify 12 2417 3 [2, 2, 2, 2, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_151
  · decide

theorem prime_2423 : Nat.Prime 2423 := by
  apply certify 12 2423 5 [2, 7, 173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_173
  · decide

theorem prime_2437 : Nat.Prime 2437 := by
  apply certify 12 2437 2 [2, 2, 3, 7, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_29
  · decide

theorem prime_2441 : Nat.Prime 2441 := by
  apply certify 12 2441 6 [2, 2, 2, 5, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_61
  · decide

theorem prime_2447 : Nat.Prime 2447 := by
  apply certify 12 2447 5 [2, 1223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1223
  · decide

theorem prime_2459 : Nat.Prime 2459 := by
  apply certify 12 2459 2 [2, 1229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1229
  · decide

theorem prime_2467 : Nat.Prime 2467 := by
  apply certify 12 2467 2 [2, 3, 3, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_137
  · decide

theorem prime_2473 : Nat.Prime 2473 := by
  apply certify 12 2473 5 [2, 2, 2, 3, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_103
  · decide

theorem prime_2477 : Nat.Prime 2477 := by
  apply certify 12 2477 2 [2, 2, 619]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_619
  · decide

theorem prime_2503 : Nat.Prime 2503 := by
  apply certify 12 2503 3 [2, 3, 3, 139]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_139
  · decide

theorem prime_2521 : Nat.Prime 2521 := by
  apply certify 12 2521 17 [2, 2, 2, 3, 3, 5, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_7
  · decide

theorem prime_2531 : Nat.Prime 2531 := by
  apply certify 12 2531 2 [2, 5, 11, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_23
  · decide

theorem prime_2539 : Nat.Prime 2539 := by
  apply certify 12 2539 2 [2, 3, 3, 3, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_47
  · decide

theorem prime_2543 : Nat.Prime 2543 := by
  apply certify 12 2543 5 [2, 31, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_41
  · decide

theorem prime_2549 : Nat.Prime 2549 := by
  apply certify 12 2549 2 [2, 2, 7, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_13
  · decide

theorem prime_2551 : Nat.Prime 2551 := by
  apply certify 12 2551 6 [2, 3, 5, 5, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_17
  · decide

theorem prime_2557 : Nat.Prime 2557 := by
  apply certify 12 2557 2 [2, 2, 3, 3, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_71
  · decide

theorem prime_2579 : Nat.Prime 2579 := by
  apply certify 12 2579 2 [2, 1289]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1289
  · decide

theorem prime_2591 : Nat.Prime 2591 := by
  apply certify 12 2591 7 [2, 5, 7, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_37
  · decide

theorem prime_2593 : Nat.Prime 2593 := by
  apply certify 12 2593 7 [2, 2, 2, 2, 2, 3, 3, 3, 3]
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
    · exact prime_3
  · decide

theorem prime_2609 : Nat.Prime 2609 := by
  apply certify 12 2609 3 [2, 2, 2, 2, 163]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_163
  · decide

theorem prime_2621 : Nat.Prime 2621 := by
  apply certify 12 2621 2 [2, 2, 5, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_131
  · decide

theorem prime_2633 : Nat.Prime 2633 := by
  apply certify 12 2633 3 [2, 2, 2, 7, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_47
  · decide

theorem prime_2647 : Nat.Prime 2647 := by
  apply certify 12 2647 3 [2, 3, 3, 3, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
  · decide

theorem prime_2657 : Nat.Prime 2657 := by
  apply certify 12 2657 3 [2, 2, 2, 2, 2, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_83
  · decide

theorem prime_2659 : Nat.Prime 2659 := by
  apply certify 12 2659 2 [2, 3, 443]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_443
  · decide

theorem prime_2663 : Nat.Prime 2663 := by
  apply certify 12 2663 5 [2, 11, 11, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_11
    · exact prime_11
  · decide

theorem prime_2671 : Nat.Prime 2671 := by
  apply certify 12 2671 7 [2, 3, 5, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_89
  · decide

theorem prime_2677 : Nat.Prime 2677 := by
  apply certify 12 2677 2 [2, 2, 3, 223]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_223
  · decide

theorem prime_2683 : Nat.Prime 2683 := by
  apply certify 12 2683 2 [2, 3, 3, 149]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_149
  · decide

theorem prime_2687 : Nat.Prime 2687 := by
  apply certify 12 2687 5 [2, 17, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_79
  · decide

theorem prime_2689 : Nat.Prime 2689 := by
  apply certify 12 2689 19 [2, 2, 2, 2, 2, 2, 2, 3, 7]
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
    · exact prime_7
  · decide

theorem prime_2693 : Nat.Prime 2693 := by
  apply certify 12 2693 2 [2, 2, 673]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_673
  · decide

theorem prime_2699 : Nat.Prime 2699 := by
  apply certify 12 2699 2 [2, 19, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_71
  · decide

theorem prime_2711 : Nat.Prime 2711 := by
  apply certify 12 2711 7 [2, 5, 271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_271
  · decide

theorem prime_2713 : Nat.Prime 2713 := by
  apply certify 12 2713 5 [2, 2, 2, 3, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_113
  · decide

theorem prime_2719 : Nat.Prime 2719 := by
  apply certify 12 2719 3 [2, 3, 3, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_151
  · decide

theorem prime_2729 : Nat.Prime 2729 := by
  apply certify 12 2729 3 [2, 2, 2, 11, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_31
  · decide

theorem prime_2731 : Nat.Prime 2731 := by
  apply certify 12 2731 3 [2, 3, 5, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
  · decide

theorem prime_2741 : Nat.Prime 2741 := by
  apply certify 12 2741 2 [2, 2, 5, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_137
  · decide

theorem prime_2749 : Nat.Prime 2749 := by
  apply certify 12 2749 6 [2, 2, 3, 229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_229
  · decide

theorem prime_2753 : Nat.Prime 2753 := by
  apply certify 12 2753 3 [2, 2, 2, 2, 2, 2, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_43
  · decide

theorem prime_2767 : Nat.Prime 2767 := by
  apply certify 12 2767 3 [2, 3, 461]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_461
  · decide

theorem prime_2777 : Nat.Prime 2777 := by
  apply certify 12 2777 3 [2, 2, 2, 347]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_347
  · decide

theorem prime_2791 : Nat.Prime 2791 := by
  apply certify 12 2791 6 [2, 3, 3, 5, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_31
  · decide

theorem prime_2797 : Nat.Prime 2797 := by
  apply certify 12 2797 2 [2, 2, 3, 233]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_233
  · decide

theorem prime_2801 : Nat.Prime 2801 := by
  apply certify 12 2801 3 [2, 2, 2, 2, 5, 5, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
  · decide

theorem prime_2803 : Nat.Prime 2803 := by
  apply certify 12 2803 2 [2, 3, 467]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_467
  · decide

theorem prime_2819 : Nat.Prime 2819 := by
  apply certify 12 2819 2 [2, 1409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1409
  · decide

theorem prime_2833 : Nat.Prime 2833 := by
  apply certify 12 2833 5 [2, 2, 2, 2, 3, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_59
  · decide

theorem prime_2837 : Nat.Prime 2837 := by
  apply certify 12 2837 2 [2, 2, 709]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_709
  · decide

theorem prime_2851 : Nat.Prime 2851 := by
  apply certify 12 2851 2 [2, 3, 5, 5, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_19
  · decide

theorem prime_2857 : Nat.Prime 2857 := by
  apply certify 12 2857 11 [2, 2, 2, 3, 7, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
  · decide

theorem prime_2861 : Nat.Prime 2861 := by
  apply certify 12 2861 2 [2, 2, 5, 11, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_13
  · decide

theorem prime_2879 : Nat.Prime 2879 := by
  apply certify 12 2879 7 [2, 1439]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1439
  · decide

theorem prime_2887 : Nat.Prime 2887 := by
  apply certify 12 2887 5 [2, 3, 13, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_37
  · decide

theorem prime_2903 : Nat.Prime 2903 := by
  apply certify 12 2903 5 [2, 1451]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1451
  · decide

theorem prime_2909 : Nat.Prime 2909 := by
  apply certify 12 2909 2 [2, 2, 727]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_727
  · decide

theorem prime_2927 : Nat.Prime 2927 := by
  apply certify 12 2927 5 [2, 7, 11, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_19
  · decide

theorem prime_2939 : Nat.Prime 2939 := by
  apply certify 12 2939 2 [2, 13, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_113
  · decide

theorem prime_2953 : Nat.Prime 2953 := by
  apply certify 12 2953 13 [2, 2, 2, 3, 3, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_41
  · decide

theorem prime_2957 : Nat.Prime 2957 := by
  apply certify 12 2957 2 [2, 2, 739]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_739
  · decide

theorem prime_2971 : Nat.Prime 2971 := by
  apply certify 12 2971 10 [2, 3, 3, 3, 5, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_11
  · decide

theorem prime_2999 : Nat.Prime 2999 := by
  apply certify 12 2999 17 [2, 1499]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1499
  · decide

theorem prime_3019 : Nat.Prime 3019 := by
  apply certify 12 3019 2 [2, 3, 503]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_503
  · decide

theorem prime_3023 : Nat.Prime 3023 := by
  apply certify 12 3023 5 [2, 1511]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1511
  · decide

theorem prime_3037 : Nat.Prime 3037 := by
  apply certify 12 3037 2 [2, 2, 3, 11, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_23
  · decide

theorem prime_3041 : Nat.Prime 3041 := by
  apply certify 12 3041 3 [2, 2, 2, 2, 2, 5, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_19
  · decide

theorem prime_3049 : Nat.Prime 3049 := by
  apply certify 12 3049 11 [2, 2, 2, 3, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_127
  · decide

theorem prime_3067 : Nat.Prime 3067 := by
  apply certify 12 3067 2 [2, 3, 7, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_73
  · decide

theorem prime_3079 : Nat.Prime 3079 := by
  apply certify 12 3079 6 [2, 3, 3, 3, 3, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_19
  · decide

theorem prime_3083 : Nat.Prime 3083 := by
  apply certify 12 3083 2 [2, 23, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_67
  · decide

theorem prime_3109 : Nat.Prime 3109 := by
  apply certify 12 3109 6 [2, 2, 3, 7, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_37
  · decide

theorem prime_3121 : Nat.Prime 3121 := by
  apply certify 12 3121 7 [2, 2, 2, 2, 3, 5, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
  · decide

theorem prime_3137 : Nat.Prime 3137 := by
  apply certify 12 3137 3 [2, 2, 2, 2, 2, 2, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
  · decide

theorem prime_3163 : Nat.Prime 3163 := by
  apply certify 12 3163 3 [2, 3, 17, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_31
  · decide

theorem prime_3167 : Nat.Prime 3167 := by
  apply certify 12 3167 5 [2, 1583]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1583
  · decide

theorem prime_3169 : Nat.Prime 3169 := by
  apply certify 12 3169 7 [2, 2, 2, 2, 2, 3, 3, 11]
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
    · exact prime_11
  · decide

theorem prime_3181 : Nat.Prime 3181 := by
  apply certify 12 3181 7 [2, 2, 3, 5, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_53
  · decide

theorem prime_3187 : Nat.Prime 3187 := by
  apply certify 12 3187 2 [2, 3, 3, 3, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_59
  · decide

theorem prime_3191 : Nat.Prime 3191 := by
  apply certify 12 3191 11 [2, 5, 11, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_29
  · decide

theorem prime_3203 : Nat.Prime 3203 := by
  apply certify 12 3203 2 [2, 1601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1601
  · decide

theorem prime_3209 : Nat.Prime 3209 := by
  apply certify 12 3209 3 [2, 2, 2, 401]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_401
  · decide

theorem prime_3217 : Nat.Prime 3217 := by
  apply certify 12 3217 5 [2, 2, 2, 2, 3, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_67
  · decide

theorem prime_3221 : Nat.Prime 3221 := by
  apply certify 12 3221 10 [2, 2, 5, 7, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_23
  · decide

theorem prime_3229 : Nat.Prime 3229 := by
  apply certify 12 3229 6 [2, 2, 3, 269]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_269
  · decide

theorem prime_3251 : Nat.Prime 3251 := by
  apply certify 12 3251 6 [2, 5, 5, 5, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_5
    · exact prime_13
  · decide

theorem prime_3253 : Nat.Prime 3253 := by
  apply certify 12 3253 2 [2, 2, 3, 271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_271
  · decide

theorem prime_3257 : Nat.Prime 3257 := by
  apply certify 12 3257 3 [2, 2, 2, 11, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_37
  · decide

theorem prime_3259 : Nat.Prime 3259 := by
  apply certify 12 3259 3 [2, 3, 3, 181]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_181
  · decide

theorem prime_3299 : Nat.Prime 3299 := by
  apply certify 12 3299 2 [2, 17, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_97
  · decide

theorem prime_3307 : Nat.Prime 3307 := by
  apply certify 12 3307 2 [2, 3, 19, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_29
  · decide

theorem prime_3319 : Nat.Prime 3319 := by
  apply certify 12 3319 6 [2, 3, 7, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_79
  · decide

theorem prime_3323 : Nat.Prime 3323 := by
  apply certify 12 3323 2 [2, 11, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_151
  · decide

theorem prime_3329 : Nat.Prime 3329 := by
  apply certify 12 3329 3 [2, 2, 2, 2, 2, 2, 2, 2, 13]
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
    · exact prime_13
  · decide

theorem prime_3331 : Nat.Prime 3331 := by
  apply certify 12 3331 3 [2, 3, 3, 5, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_37
  · decide

theorem prime_3343 : Nat.Prime 3343 := by
  apply certify 12 3343 5 [2, 3, 557]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_557
  · decide

theorem prime_3347 : Nat.Prime 3347 := by
  apply certify 12 3347 2 [2, 7, 239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_239
  · decide

theorem prime_3361 : Nat.Prime 3361 := by
  apply certify 12 3361 22 [2, 2, 2, 2, 2, 3, 5, 7]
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
    · exact prime_7
  · decide

theorem prime_3371 : Nat.Prime 3371 := by
  apply certify 12 3371 2 [2, 5, 337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_337
  · decide

theorem prime_3373 : Nat.Prime 3373 := by
  apply certify 12 3373 5 [2, 2, 3, 281]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_281
  · decide

theorem prime_3391 : Nat.Prime 3391 := by
  apply certify 12 3391 3 [2, 3, 5, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_113
  · decide

theorem prime_3407 : Nat.Prime 3407 := by
  apply certify 12 3407 5 [2, 13, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_131
  · decide

theorem prime_3413 : Nat.Prime 3413 := by
  apply certify 12 3413 2 [2, 2, 853]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_853
  · decide

theorem prime_3449 : Nat.Prime 3449 := by
  apply certify 12 3449 3 [2, 2, 2, 431]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_431
  · decide

theorem prime_3457 : Nat.Prime 3457 := by
  apply certify 12 3457 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3]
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
    · exact prime_3
    · exact prime_3
  · decide

theorem prime_3461 : Nat.Prime 3461 := by
  apply certify 12 3461 2 [2, 2, 5, 173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_173
  · decide

theorem prime_3467 : Nat.Prime 3467 := by
  apply certify 12 3467 2 [2, 1733]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1733
  · decide

theorem prime_3469 : Nat.Prime 3469 := by
  apply certify 12 3469 2 [2, 2, 3, 17, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_17
  · decide

theorem prime_3491 : Nat.Prime 3491 := by
  apply certify 12 3491 2 [2, 5, 349]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_349
  · decide

theorem prime_3499 : Nat.Prime 3499 := by
  apply certify 12 3499 2 [2, 3, 11, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_53
  · decide

theorem prime_3511 : Nat.Prime 3511 := by
  apply certify 12 3511 7 [2, 3, 3, 3, 5, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_13
  · decide

theorem prime_3517 : Nat.Prime 3517 := by
  apply certify 12 3517 2 [2, 2, 3, 293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_293
  · decide

theorem prime_3529 : Nat.Prime 3529 := by
  apply certify 12 3529 17 [2, 2, 2, 3, 3, 7, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_7
  · decide

theorem prime_3533 : Nat.Prime 3533 := by
  apply certify 12 3533 2 [2, 2, 883]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_883
  · decide

theorem prime_3539 : Nat.Prime 3539 := by
  apply certify 12 3539 2 [2, 29, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_61
  · decide

theorem prime_3541 : Nat.Prime 3541 := by
  apply certify 12 3541 7 [2, 2, 3, 5, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_59
  · decide

theorem prime_3547 : Nat.Prime 3547 := by
  apply certify 12 3547 2 [2, 3, 3, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_197
  · decide

theorem prime_3557 : Nat.Prime 3557 := by
  apply certify 12 3557 2 [2, 2, 7, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_127
  · decide

theorem prime_3559 : Nat.Prime 3559 := by
  apply certify 12 3559 3 [2, 3, 593]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_593
  · decide

theorem prime_3571 : Nat.Prime 3571 := by
  apply certify 12 3571 2 [2, 3, 5, 7, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_17
  · decide

theorem prime_3581 : Nat.Prime 3581 := by
  apply certify 12 3581 2 [2, 2, 5, 179]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_179
  · decide

theorem prime_3583 : Nat.Prime 3583 := by
  apply certify 12 3583 3 [2, 3, 3, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_199
  · decide

theorem prime_3593 : Nat.Prime 3593 := by
  apply certify 12 3593 3 [2, 2, 2, 449]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_449
  · decide

theorem prime_3607 : Nat.Prime 3607 := by
  apply certify 12 3607 5 [2, 3, 601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_601
  · decide

theorem prime_3613 : Nat.Prime 3613 := by
  apply certify 12 3613 2 [2, 2, 3, 7, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_43
  · decide

theorem prime_3623 : Nat.Prime 3623 := by
  apply certify 12 3623 5 [2, 1811]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1811
  · decide

theorem prime_3631 : Nat.Prime 3631 := by
  apply certify 12 3631 15 [2, 3, 5, 11, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_11
  · decide

theorem prime_3637 : Nat.Prime 3637 := by
  apply certify 12 3637 2 [2, 2, 3, 3, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_101
  · decide

theorem prime_3643 : Nat.Prime 3643 := by
  apply certify 12 3643 2 [2, 3, 607]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_607
  · decide

theorem prime_3659 : Nat.Prime 3659 := by
  apply certify 12 3659 2 [2, 31, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_59
  · decide

theorem prime_3671 : Nat.Prime 3671 := by
  apply certify 12 3671 13 [2, 5, 367]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_367
  · decide

theorem prime_3673 : Nat.Prime 3673 := by
  apply certify 12 3673 5 [2, 2, 2, 3, 3, 3, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_17
  · decide

theorem prime_3677 : Nat.Prime 3677 := by
  apply certify 12 3677 2 [2, 2, 919]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_919
  · decide

theorem prime_3691 : Nat.Prime 3691 := by
  apply certify 12 3691 2 [2, 3, 3, 5, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_41
  · decide

theorem prime_3697 : Nat.Prime 3697 := by
  apply certify 12 3697 5 [2, 2, 2, 2, 3, 7, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
  · decide

theorem prime_3709 : Nat.Prime 3709 := by
  apply certify 12 3709 2 [2, 2, 3, 3, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_103
  · decide

theorem prime_3719 : Nat.Prime 3719 := by
  apply certify 12 3719 7 [2, 11, 13, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_13
    · exact prime_13
  · decide

theorem prime_3733 : Nat.Prime 3733 := by
  apply certify 12 3733 2 [2, 2, 3, 311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_311
  · decide

theorem prime_3739 : Nat.Prime 3739 := by
  apply certify 12 3739 7 [2, 3, 7, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_89
  · decide

theorem prime_3761 : Nat.Prime 3761 := by
  apply certify 12 3761 3 [2, 2, 2, 2, 5, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_47
  · decide

theorem prime_3769 : Nat.Prime 3769 := by
  apply certify 12 3769 7 [2, 2, 2, 3, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_157
  · decide

theorem prime_3779 : Nat.Prime 3779 := by
  apply certify 12 3779 2 [2, 1889]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1889
  · decide

theorem prime_3793 : Nat.Prime 3793 := by
  apply certify 12 3793 5 [2, 2, 2, 2, 3, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_79
  · decide

theorem prime_3797 : Nat.Prime 3797 := by
  apply certify 12 3797 2 [2, 2, 13, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_73
  · decide

theorem prime_3803 : Nat.Prime 3803 := by
  apply certify 12 3803 2 [2, 1901]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1901
  · decide

theorem prime_3823 : Nat.Prime 3823 := by
  apply certify 12 3823 3 [2, 3, 7, 7, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_13
  · decide

theorem prime_3833 : Nat.Prime 3833 := by
  apply certify 12 3833 3 [2, 2, 2, 479]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_479
  · decide

theorem prime_3847 : Nat.Prime 3847 := by
  apply certify 12 3847 5 [2, 3, 641]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_641
  · decide

theorem prime_3851 : Nat.Prime 3851 := by
  apply certify 12 3851 2 [2, 5, 5, 7, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_7
    · exact prime_11
  · decide

theorem prime_3853 : Nat.Prime 3853 := by
  apply certify 12 3853 2 [2, 2, 3, 3, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_107
  · decide

theorem prime_3863 : Nat.Prime 3863 := by
  apply certify 12 3863 5 [2, 1931]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1931
  · decide

theorem prime_3877 : Nat.Prime 3877 := by
  apply certify 12 3877 2 [2, 2, 3, 17, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_19
  · decide

theorem prime_3881 : Nat.Prime 3881 := by
  apply certify 12 3881 13 [2, 2, 2, 5, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_97
  · decide

theorem prime_3907 : Nat.Prime 3907 := by
  apply certify 12 3907 2 [2, 3, 3, 7, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_31
  · decide

theorem prime_3911 : Nat.Prime 3911 := by
  apply certify 12 3911 13 [2, 5, 17, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_23
  · decide

theorem prime_3919 : Nat.Prime 3919 := by
  apply certify 12 3919 3 [2, 3, 653]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_653
  · decide

theorem prime_3923 : Nat.Prime 3923 := by
  apply certify 12 3923 2 [2, 37, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_53
  · decide

theorem prime_3929 : Nat.Prime 3929 := by
  apply certify 12 3929 3 [2, 2, 2, 491]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_491
  · decide

theorem prime_3931 : Nat.Prime 3931 := by
  apply certify 12 3931 2 [2, 3, 5, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_131
  · decide

theorem prime_3943 : Nat.Prime 3943 := by
  apply certify 12 3943 3 [2, 3, 3, 3, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_73
  · decide

theorem prime_3947 : Nat.Prime 3947 := by
  apply certify 12 3947 2 [2, 1973]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_1973
  · decide

theorem prime_3967 : Nat.Prime 3967 := by
  apply certify 12 3967 6 [2, 3, 661]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_661
  · decide

theorem prime_3989 : Nat.Prime 3989 := by
  apply certify 12 3989 2 [2, 2, 997]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_997
  · decide

theorem prime_4001 : Nat.Prime 4001 := by
  apply certify 12 4001 3 [2, 2, 2, 2, 2, 5, 5, 5]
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
    · exact prime_5
  · decide

theorem prime_4003 : Nat.Prime 4003 := by
  apply certify 12 4003 2 [2, 3, 23, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_29
  · decide

theorem prime_4007 : Nat.Prime 4007 := by
  apply certify 12 4007 5 [2, 2003]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2003
  · decide

theorem prime_4013 : Nat.Prime 4013 := by
  apply certify 12 4013 2 [2, 2, 17, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_59
  · decide

theorem prime_4019 : Nat.Prime 4019 := by
  apply certify 12 4019 2 [2, 7, 7, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_41
  · decide

theorem prime_4027 : Nat.Prime 4027 := by
  apply certify 12 4027 3 [2, 3, 11, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_61
  · decide

theorem prime_4049 : Nat.Prime 4049 := by
  apply certify 12 4049 3 [2, 2, 2, 2, 11, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_23
  · decide

theorem prime_4051 : Nat.Prime 4051 := by
  apply certify 12 4051 10 [2, 3, 3, 3, 3, 5, 5]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
  · decide

theorem prime_4073 : Nat.Prime 4073 := by
  apply certify 12 4073 3 [2, 2, 2, 509]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_509
  · decide

theorem prime_4079 : Nat.Prime 4079 := by
  apply certify 12 4079 11 [2, 2039]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2039
  · decide

theorem prime_4091 : Nat.Prime 4091 := by
  apply certify 12 4091 2 [2, 5, 409]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_409
  · decide

theorem prime_4093 : Nat.Prime 4093 := by
  apply certify 12 4093 2 [2, 2, 3, 11, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_31
  · decide

theorem prime_4099 : Nat.Prime 4099 := by
  apply certify 13 4099 2 [2, 3, 683]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_683
  · decide

theorem prime_4127 : Nat.Prime 4127 := by
  apply certify 13 4127 5 [2, 2063]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2063
  · decide

theorem prime_4129 : Nat.Prime 4129 := by
  apply certify 13 4129 13 [2, 2, 2, 2, 2, 3, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_43
  · decide

theorem prime_4153 : Nat.Prime 4153 := by
  apply certify 13 4153 5 [2, 2, 2, 3, 173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_173
  · decide

theorem prime_4157 : Nat.Prime 4157 := by
  apply certify 13 4157 2 [2, 2, 1039]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1039
  · decide

theorem prime_4159 : Nat.Prime 4159 := by
  apply certify 13 4159 3 [2, 3, 3, 3, 7, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_11
  · decide

theorem prime_4177 : Nat.Prime 4177 := by
  apply certify 13 4177 5 [2, 2, 2, 2, 3, 3, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_29
  · decide

theorem prime_4201 : Nat.Prime 4201 := by
  apply certify 13 4201 11 [2, 2, 2, 3, 5, 5, 7]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_7
  · decide

theorem prime_4211 : Nat.Prime 4211 := by
  apply certify 13 4211 6 [2, 5, 421]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_421
  · decide

theorem prime_4217 : Nat.Prime 4217 := by
  apply certify 13 4217 3 [2, 2, 2, 17, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_31
  · decide

theorem prime_4219 : Nat.Prime 4219 := by
  apply certify 13 4219 2 [2, 3, 19, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_37
  · decide

theorem prime_4229 : Nat.Prime 4229 := by
  apply certify 13 4229 2 [2, 2, 7, 151]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_151
  · decide

theorem prime_4241 : Nat.Prime 4241 := by
  apply certify 13 4241 3 [2, 2, 2, 2, 5, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_53
  · decide

theorem prime_4243 : Nat.Prime 4243 := by
  apply certify 13 4243 2 [2, 3, 7, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_101
  · decide

theorem prime_4261 : Nat.Prime 4261 := by
  apply certify 13 4261 2 [2, 2, 3, 5, 71]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_71
  · decide

theorem prime_4271 : Nat.Prime 4271 := by
  apply certify 13 4271 7 [2, 5, 7, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_61
  · decide

theorem prime_4273 : Nat.Prime 4273 := by
  apply certify 13 4273 5 [2, 2, 2, 2, 3, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_89
  · decide

theorem prime_4283 : Nat.Prime 4283 := by
  apply certify 13 4283 2 [2, 2141]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2141
  · decide

theorem prime_4289 : Nat.Prime 4289 := by
  apply certify 13 4289 3 [2, 2, 2, 2, 2, 2, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_67
  · decide

theorem prime_4327 : Nat.Prime 4327 := by
  apply certify 13 4327 3 [2, 3, 7, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_103
  · decide

theorem prime_4337 : Nat.Prime 4337 := by
  apply certify 13 4337 3 [2, 2, 2, 2, 271]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_271
  · decide

theorem prime_4339 : Nat.Prime 4339 := by
  apply certify 13 4339 10 [2, 3, 3, 241]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_241
  · decide

theorem prime_4357 : Nat.Prime 4357 := by
  apply certify 13 4357 2 [2, 2, 3, 3, 11, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_11
  · decide

theorem prime_4363 : Nat.Prime 4363 := by
  apply certify 13 4363 2 [2, 3, 727]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_727
  · decide

theorem prime_4373 : Nat.Prime 4373 := by
  apply certify 13 4373 2 [2, 2, 1093]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1093
  · decide

theorem prime_4391 : Nat.Prime 4391 := by
  apply certify 13 4391 14 [2, 5, 439]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_439
  · decide

theorem prime_4397 : Nat.Prime 4397 := by
  apply certify 13 4397 2 [2, 2, 7, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_157
  · decide

theorem prime_4409 : Nat.Prime 4409 := by
  apply certify 13 4409 3 [2, 2, 2, 19, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_19
    · exact prime_29
  · decide

theorem prime_4421 : Nat.Prime 4421 := by
  apply certify 13 4421 3 [2, 2, 5, 13, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_17
  · decide

theorem prime_4451 : Nat.Prime 4451 := by
  apply certify 13 4451 2 [2, 5, 5, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_89
  · decide

theorem prime_4457 : Nat.Prime 4457 := by
  apply certify 13 4457 3 [2, 2, 2, 557]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_557
  · decide

theorem prime_4463 : Nat.Prime 4463 := by
  apply certify 13 4463 5 [2, 23, 97]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_97
  · decide

theorem prime_4481 : Nat.Prime 4481 := by
  apply certify 13 4481 3 [2, 2, 2, 2, 2, 2, 2, 5, 7]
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
    · exact prime_5
    · exact prime_7
  · decide

theorem prime_4483 : Nat.Prime 4483 := by
  apply certify 13 4483 2 [2, 3, 3, 3, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_83
  · decide

theorem prime_4493 : Nat.Prime 4493 := by
  apply certify 13 4493 2 [2, 2, 1123]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1123
  · decide

theorem prime_4507 : Nat.Prime 4507 := by
  apply certify 13 4507 2 [2, 3, 751]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_751
  · decide

theorem prime_4513 : Nat.Prime 4513 := by
  apply certify 13 4513 7 [2, 2, 2, 2, 2, 3, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_47
  · decide

theorem prime_4519 : Nat.Prime 4519 := by
  apply certify 13 4519 3 [2, 3, 3, 251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_251
  · decide

theorem prime_4523 : Nat.Prime 4523 := by
  apply certify 13 4523 5 [2, 7, 17, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_17
    · exact prime_19
  · decide

theorem prime_4547 : Nat.Prime 4547 := by
  apply certify 13 4547 2 [2, 2273]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2273
  · decide

theorem prime_4549 : Nat.Prime 4549 := by
  apply certify 13 4549 6 [2, 2, 3, 379]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_379
  · decide

theorem prime_4567 : Nat.Prime 4567 := by
  apply certify 13 4567 3 [2, 3, 761]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_761
  · decide

theorem prime_4603 : Nat.Prime 4603 := by
  apply certify 13 4603 2 [2, 3, 13, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_59
  · decide

theorem prime_4621 : Nat.Prime 4621 := by
  apply certify 13 4621 2 [2, 2, 3, 5, 7, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
  · decide

theorem prime_4643 : Nat.Prime 4643 := by
  apply certify 13 4643 5 [2, 11, 211]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_211
  · decide

theorem prime_4651 : Nat.Prime 4651 := by
  apply certify 13 4651 3 [2, 3, 5, 5, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_31
  · decide

theorem prime_4663 : Nat.Prime 4663 := by
  apply certify 13 4663 3 [2, 3, 3, 7, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_37
  · decide

theorem prime_4673 : Nat.Prime 4673 := by
  apply certify 13 4673 3 [2, 2, 2, 2, 2, 2, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_73
  · decide

theorem prime_4703 : Nat.Prime 4703 := by
  apply certify 13 4703 5 [2, 2351]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2351
  · decide

theorem prime_4723 : Nat.Prime 4723 := by
  apply certify 13 4723 2 [2, 3, 787]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_787
  · decide

theorem prime_4729 : Nat.Prime 4729 := by
  apply certify 13 4729 17 [2, 2, 2, 3, 197]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_197
  · decide

theorem prime_4733 : Nat.Prime 4733 := by
  apply certify 13 4733 5 [2, 2, 7, 13, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_13
  · decide

theorem prime_4759 : Nat.Prime 4759 := by
  apply certify 13 4759 3 [2, 3, 13, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_61
  · decide

theorem prime_4787 : Nat.Prime 4787 := by
  apply certify 13 4787 2 [2, 2393]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2393
  · decide

theorem prime_4789 : Nat.Prime 4789 := by
  apply certify 13 4789 2 [2, 2, 3, 3, 7, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_19
  · decide

theorem prime_4793 : Nat.Prime 4793 := by
  apply certify 13 4793 3 [2, 2, 2, 599]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_599
  · decide

theorem prime_4799 : Nat.Prime 4799 := by
  apply certify 13 4799 7 [2, 2399]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2399
  · decide

theorem prime_4801 : Nat.Prime 4801 := by
  apply certify 13 4801 7 [2, 2, 2, 2, 2, 2, 3, 5, 5]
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
    · exact prime_5
  · decide

theorem prime_4861 : Nat.Prime 4861 := by
  apply certify 13 4861 11 [2, 2, 3, 3, 3, 3, 3, 5]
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
    · exact prime_5
  · decide

theorem prime_4889 : Nat.Prime 4889 := by
  apply certify 13 4889 3 [2, 2, 2, 13, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_47
  · decide

theorem prime_4919 : Nat.Prime 4919 := by
  apply certify 13 4919 13 [2, 2459]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2459
  · decide

theorem prime_4931 : Nat.Prime 4931 := by
  apply certify 13 4931 6 [2, 5, 17, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_29
  · decide

theorem prime_4933 : Nat.Prime 4933 := by
  apply certify 13 4933 2 [2, 2, 3, 3, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_137
  · decide

theorem prime_4937 : Nat.Prime 4937 := by
  apply certify 13 4937 3 [2, 2, 2, 617]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_617
  · decide

theorem prime_4943 : Nat.Prime 4943 := by
  apply certify 13 4943 7 [2, 7, 353]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_353
  · decide

theorem prime_4951 : Nat.Prime 4951 := by
  apply certify 13 4951 6 [2, 3, 3, 5, 5, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_11
  · decide

theorem prime_4973 : Nat.Prime 4973 := by
  apply certify 13 4973 2 [2, 2, 11, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_113
  · decide

theorem prime_4993 : Nat.Prime 4993 := by
  apply certify 13 4993 5 [2, 2, 2, 2, 2, 2, 2, 3, 13]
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
    · exact prime_13
  · decide

theorem prime_4999 : Nat.Prime 4999 := by
  apply certify 13 4999 3 [2, 3, 7, 7, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_7
    · exact prime_17
  · decide

theorem prime_5021 : Nat.Prime 5021 := by
  apply certify 13 5021 3 [2, 2, 5, 251]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_251
  · decide

theorem prime_5023 : Nat.Prime 5023 := by
  apply certify 13 5023 3 [2, 3, 3, 3, 3, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_31
  · decide

theorem prime_5039 : Nat.Prime 5039 := by
  apply certify 13 5039 11 [2, 11, 229]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_229
  · decide

theorem prime_5051 : Nat.Prime 5051 := by
  apply certify 13 5051 2 [2, 5, 5, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_101
  · decide

theorem prime_5059 : Nat.Prime 5059 := by
  apply certify 13 5059 2 [2, 3, 3, 281]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_281
  · decide

theorem prime_5077 : Nat.Prime 5077 := by
  apply certify 13 5077 2 [2, 2, 3, 3, 3, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_47
  · decide

theorem prime_5099 : Nat.Prime 5099 := by
  apply certify 13 5099 2 [2, 2549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2549
  · decide

theorem prime_5107 : Nat.Prime 5107 := by
  apply certify 13 5107 2 [2, 3, 23, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_37
  · decide

theorem prime_5119 : Nat.Prime 5119 := by
  apply certify 13 5119 3 [2, 3, 853]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_853
  · decide

theorem prime_5147 : Nat.Prime 5147 := by
  apply certify 13 5147 2 [2, 31, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_83
  · decide

theorem prime_5167 : Nat.Prime 5167 := by
  apply certify 13 5167 6 [2, 3, 3, 7, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_41
  · decide

theorem prime_5171 : Nat.Prime 5171 := by
  apply certify 13 5171 2 [2, 5, 11, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_47
  · decide

theorem prime_5197 : Nat.Prime 5197 := by
  apply certify 13 5197 7 [2, 2, 3, 433]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_433
  · decide

theorem prime_5209 : Nat.Prime 5209 := by
  apply certify 13 5209 17 [2, 2, 2, 3, 7, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_31
  · decide

theorem prime_5227 : Nat.Prime 5227 := by
  apply certify 13 5227 2 [2, 3, 13, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_67
  · decide

theorem prime_5231 : Nat.Prime 5231 := by
  apply certify 13 5231 7 [2, 5, 523]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_523
  · decide

theorem prime_5233 : Nat.Prime 5233 := by
  apply certify 13 5233 10 [2, 2, 2, 2, 3, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_109
  · decide

theorem prime_5237 : Nat.Prime 5237 := by
  apply certify 13 5237 3 [2, 2, 7, 11, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_17
  · decide

theorem prime_5273 : Nat.Prime 5273 := by
  apply certify 13 5273 3 [2, 2, 2, 659]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_659
  · decide

theorem prime_5279 : Nat.Prime 5279 := by
  apply certify 13 5279 7 [2, 7, 13, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_13
    · exact prime_29
  · decide

theorem prime_5281 : Nat.Prime 5281 := by
  apply certify 13 5281 7 [2, 2, 2, 2, 2, 3, 5, 11]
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
    · exact prime_11
  · decide

theorem prime_5333 : Nat.Prime 5333 := by
  apply certify 13 5333 2 [2, 2, 31, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_31
    · exact prime_43
  · decide

theorem prime_5347 : Nat.Prime 5347 := by
  apply certify 13 5347 3 [2, 3, 3, 3, 3, 3, 11]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_11
  · decide

theorem prime_5351 : Nat.Prime 5351 := by
  apply certify 13 5351 11 [2, 5, 5, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_107
  · decide

theorem prime_5387 : Nat.Prime 5387 := by
  apply certify 13 5387 2 [2, 2693]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2693
  · decide

theorem prime_5393 : Nat.Prime 5393 := by
  apply certify 13 5393 3 [2, 2, 2, 2, 337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_337
  · decide

theorem prime_5413 : Nat.Prime 5413 := by
  apply certify 13 5413 5 [2, 2, 3, 11, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_41
  · decide

theorem prime_5417 : Nat.Prime 5417 := by
  apply certify 13 5417 3 [2, 2, 2, 677]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_677
  · decide

theorem prime_5419 : Nat.Prime 5419 := by
  apply certify 13 5419 3 [2, 3, 3, 7, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_43
  · decide

theorem prime_5441 : Nat.Prime 5441 := by
  apply certify 13 5441 3 [2, 2, 2, 2, 2, 2, 5, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_17
  · decide

theorem prime_5443 : Nat.Prime 5443 := by
  apply certify 13 5443 2 [2, 3, 907]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_907
  · decide

theorem prime_5449 : Nat.Prime 5449 := by
  apply certify 13 5449 7 [2, 2, 2, 3, 227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_227
  · decide

theorem prime_5477 : Nat.Prime 5477 := by
  apply certify 13 5477 2 [2, 2, 37, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_37
    · exact prime_37
  · decide

theorem prime_5479 : Nat.Prime 5479 := by
  apply certify 13 5479 3 [2, 3, 11, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_83
  · decide

theorem prime_5483 : Nat.Prime 5483 := by
  apply certify 13 5483 2 [2, 2741]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2741
  · decide

theorem prime_5503 : Nat.Prime 5503 := by
  apply certify 13 5503 3 [2, 3, 7, 131]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_131
  · decide

theorem prime_5507 : Nat.Prime 5507 := by
  apply certify 13 5507 2 [2, 2753]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2753
  · decide

theorem prime_5521 : Nat.Prime 5521 := by
  apply certify 13 5521 11 [2, 2, 2, 2, 3, 5, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
  · decide

theorem prime_5527 : Nat.Prime 5527 := by
  apply certify 13 5527 5 [2, 3, 3, 307]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_307
  · decide

theorem prime_5557 : Nat.Prime 5557 := by
  apply certify 13 5557 2 [2, 2, 3, 463]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_463
  · decide

theorem prime_5563 : Nat.Prime 5563 := by
  apply certify 13 5563 2 [2, 3, 3, 3, 103]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_103
  · decide

theorem prime_5569 : Nat.Prime 5569 := by
  apply certify 13 5569 13 [2, 2, 2, 2, 2, 2, 3, 29]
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
    · exact prime_29
  · decide

theorem prime_5573 : Nat.Prime 5573 := by
  apply certify 13 5573 2 [2, 2, 7, 199]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_199
  · decide

theorem prime_5581 : Nat.Prime 5581 := by
  apply certify 13 5581 6 [2, 2, 3, 3, 5, 31]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_31
  · decide

theorem prime_5591 : Nat.Prime 5591 := by
  apply certify 13 5591 11 [2, 5, 13, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_13
    · exact prime_43
  · decide

theorem prime_5639 : Nat.Prime 5639 := by
  apply certify 13 5639 7 [2, 2819]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2819
  · decide

theorem prime_5641 : Nat.Prime 5641 := by
  apply certify 13 5641 14 [2, 2, 2, 3, 5, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_47
  · decide

theorem prime_5651 : Nat.Prime 5651 := by
  apply certify 13 5651 2 [2, 5, 5, 113]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_113
  · decide

theorem prime_5653 : Nat.Prime 5653 := by
  apply certify 13 5653 5 [2, 2, 3, 3, 157]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_157
  · decide

theorem prime_5657 : Nat.Prime 5657 := by
  apply certify 13 5657 3 [2, 2, 2, 7, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_101
  · decide

theorem prime_5669 : Nat.Prime 5669 := by
  apply certify 13 5669 3 [2, 2, 13, 109]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_13
    · exact prime_109
  · decide

theorem prime_5683 : Nat.Prime 5683 := by
  apply certify 13 5683 2 [2, 3, 947]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_947
  · decide

theorem prime_5689 : Nat.Prime 5689 := by
  apply certify 13 5689 11 [2, 2, 2, 3, 3, 79]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_79
  · decide

theorem prime_5693 : Nat.Prime 5693 := by
  apply certify 13 5693 2 [2, 2, 1423]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1423
  · decide

theorem prime_5701 : Nat.Prime 5701 := by
  apply certify 13 5701 2 [2, 2, 3, 5, 5, 19]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_19
  · decide

theorem prime_5711 : Nat.Prime 5711 := by
  apply certify 13 5711 19 [2, 5, 571]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_571
  · decide

theorem prime_5737 : Nat.Prime 5737 := by
  apply certify 13 5737 5 [2, 2, 2, 3, 239]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_239
  · decide

theorem prime_5741 : Nat.Prime 5741 := by
  apply certify 13 5741 2 [2, 2, 5, 7, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_41
  · decide

theorem prime_5743 : Nat.Prime 5743 := by
  apply certify 13 5743 10 [2, 3, 3, 11, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_11
    · exact prime_29
  · decide

theorem prime_5779 : Nat.Prime 5779 := by
  apply certify 13 5779 2 [2, 3, 3, 3, 107]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_3
    · exact prime_107
  · decide

theorem prime_5783 : Nat.Prime 5783 := by
  apply certify 13 5783 7 [2, 7, 7, 59]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_59
  · decide

theorem prime_5791 : Nat.Prime 5791 := by
  apply certify 13 5791 6 [2, 3, 5, 193]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_193
  · decide

theorem prime_5801 : Nat.Prime 5801 := by
  apply certify 13 5801 3 [2, 2, 2, 5, 5, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_5
    · exact prime_29
  · decide

theorem prime_5807 : Nat.Prime 5807 := by
  apply certify 13 5807 5 [2, 2903]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2903
  · decide

theorem prime_5813 : Nat.Prime 5813 := by
  apply certify 13 5813 2 [2, 2, 1453]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1453
  · decide

theorem prime_5827 : Nat.Prime 5827 := by
  apply certify 13 5827 2 [2, 3, 971]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_971
  · decide

theorem prime_5843 : Nat.Prime 5843 := by
  apply certify 13 5843 2 [2, 23, 127]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_127
  · decide

theorem prime_5849 : Nat.Prime 5849 := by
  apply certify 13 5849 3 [2, 2, 2, 17, 43]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_43
  · decide

theorem prime_5851 : Nat.Prime 5851 := by
  apply certify 13 5851 2 [2, 3, 3, 5, 5, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_13
  · decide

theorem prime_5857 : Nat.Prime 5857 := by
  apply certify 13 5857 7 [2, 2, 2, 2, 2, 3, 61]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_61
  · decide

theorem prime_5861 : Nat.Prime 5861 := by
  apply certify 13 5861 3 [2, 2, 5, 293]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_293
  · decide

theorem prime_5867 : Nat.Prime 5867 := by
  apply certify 13 5867 5 [2, 7, 419]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_419
  · decide

theorem prime_5879 : Nat.Prime 5879 := by
  apply certify 13 5879 11 [2, 2939]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_2939
  · decide

theorem prime_5897 : Nat.Prime 5897 := by
  apply certify 13 5897 3 [2, 2, 2, 11, 67]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_67
  · decide

theorem prime_5903 : Nat.Prime 5903 := by
  apply certify 13 5903 5 [2, 13, 227]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_227
  · decide

theorem prime_5923 : Nat.Prime 5923 := by
  apply certify 13 5923 2 [2, 3, 3, 7, 47]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_7
    · exact prime_47
  · decide

theorem prime_5953 : Nat.Prime 5953 := by
  apply certify 13 5953 7 [2, 2, 2, 2, 2, 2, 3, 31]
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
    · exact prime_31
  · decide

theorem prime_5987 : Nat.Prime 5987 := by
  apply certify 13 5987 2 [2, 41, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_73
  · decide

theorem prime_6007 : Nat.Prime 6007 := by
  apply certify 13 6007 3 [2, 3, 7, 11, 13]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_13
  · decide

theorem prime_6011 : Nat.Prime 6011 := by
  apply certify 13 6011 2 [2, 5, 601]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_601
  · decide

theorem prime_6029 : Nat.Prime 6029 := by
  apply certify 13 6029 2 [2, 2, 11, 137]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_11
    · exact prime_137
  · decide

theorem prime_6043 : Nat.Prime 6043 := by
  apply certify 13 6043 5 [2, 3, 19, 53]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_53
  · decide

theorem prime_6047 : Nat.Prime 6047 := by
  apply certify 13 6047 5 [2, 3023]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact prime_2
    · exact prime_3023
  · decide

theorem prime_6053 : Nat.Prime 6053 := by
  apply certify 13 6053 2 [2, 2, 17, 89]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_89
  · decide

theorem prime_6067 : Nat.Prime 6067 := by
  apply certify 13 6067 2 [2, 3, 3, 337]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_337
  · decide

theorem prime_6073 : Nat.Prime 6073 := by
  apply certify 13 6073 10 [2, 2, 2, 3, 11, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_23
  · decide

theorem prime_6091 : Nat.Prime 6091 := by
  apply certify 13 6091 7 [2, 3, 5, 7, 29]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_29
  · decide

theorem prime_6113 : Nat.Prime 6113 := by
  apply certify 13 6113 3 [2, 2, 2, 2, 2, 191]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_191
  · decide

theorem prime_6121 : Nat.Prime 6121 := by
  apply certify 13 6121 7 [2, 2, 2, 3, 3, 5, 17]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_17
  · decide

theorem prime_6131 : Nat.Prime 6131 := by
  apply certify 13 6131 2 [2, 5, 613]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_613
  · decide

theorem prime_6133 : Nat.Prime 6133 := by
  apply certify 13 6133 5 [2, 2, 3, 7, 73]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_73
  · decide

theorem prime_6143 : Nat.Prime 6143 := by
  apply certify 13 6143 5 [2, 37, 83]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_83
  · decide

theorem prime_6151 : Nat.Prime 6151 := by
  apply certify 13 6151 3 [2, 3, 5, 5, 41]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_5
    · exact prime_41
  · decide

theorem prime_6197 : Nat.Prime 6197 := by
  apply certify 13 6197 2 [2, 2, 1549]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_1549
  · decide

theorem prime_6199 : Nat.Prime 6199 := by
  apply certify 13 6199 3 [2, 3, 1033]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1033
  · decide

theorem prime_6217 : Nat.Prime 6217 := by
  apply certify 13 6217 5 [2, 2, 2, 3, 7, 37]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_37
  · decide

theorem prime_6221 : Nat.Prime 6221 := by
  apply certify 13 6221 3 [2, 2, 5, 311]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_5
    · exact prime_311
  · decide

theorem prime_6229 : Nat.Prime 6229 := by
  apply certify 13 6229 2 [2, 2, 3, 3, 173]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_173
  · decide

theorem prime_6247 : Nat.Prime 6247 := by
  apply certify 13 6247 5 [2, 3, 3, 347]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_347
  · decide

theorem prime_6257 : Nat.Prime 6257 := by
  apply certify 13 6257 3 [2, 2, 2, 2, 17, 23]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_17
    · exact prime_23
  · decide

theorem prime_6263 : Nat.Prime 6263 := by
  apply certify 13 6263 5 [2, 31, 101]
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_101
  · decide

end OrdowskiPrimes.Supplement
