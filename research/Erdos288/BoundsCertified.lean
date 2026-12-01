import TrialFacts
import FastFacts

namespace HarmonicIntervals

set_option maxHeartbeats 20000000 in
theorem short_length_31 {a b c d n : ℕ} (sol : separated a b c d n) (short : b-a≤d-c) : d-c+1 ≤ 31 := by
  have total := short_cutoff sol short
  have size := (short_structure sol short).2.1
  change (d-c+1-1)^2 ≤ c at size
  by_contra! notsmall
  by_cases to_32 : d-c+1 ≤ 32
  · apply eliminate_band (l:=32) (h:=32) (C:=961) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 32-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_32_32
  by_cases to_33 : d-c+1 ≤ 33
  · apply eliminate_band (l:=33) (h:=33) (C:=1024) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 33-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_33_33
  by_cases to_34 : d-c+1 ≤ 34
  · apply eliminate_band (l:=34) (h:=34) (C:=1089) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 34-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_34_34
  by_cases to_35 : d-c+1 ≤ 35
  · apply eliminate_band (l:=35) (h:=35) (C:=1156) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 35-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_35_35
  by_cases to_36 : d-c+1 ≤ 36
  · apply eliminate_band (l:=36) (h:=36) (C:=1225) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 36-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_36_36
  by_cases to_37 : d-c+1 ≤ 37
  · apply eliminate_band (l:=37) (h:=37) (C:=1296) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 37-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_37_37
  by_cases to_38 : d-c+1 ≤ 38
  · apply eliminate_band (l:=38) (h:=38) (C:=1369) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 38-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_38_38
  by_cases to_40 : d-c+1 ≤ 40
  · apply eliminate_band (l:=39) (h:=40) (C:=1444) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 39-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_39_40
  by_cases to_42 : d-c+1 ≤ 42
  · apply eliminate_band (l:=41) (h:=42) (C:=1600) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 41-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_41_42
  by_cases to_45 : d-c+1 ≤ 45
  · apply eliminate_band (l:=43) (h:=45) (C:=1764) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 43-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_43_45
  by_cases to_47 : d-c+1 ≤ 47
  · apply eliminate_band (l:=46) (h:=47) (C:=2025) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 46-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_46_47
  by_cases to_50 : d-c+1 ≤ 50
  · apply eliminate_band (l:=48) (h:=50) (C:=2209) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 48-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_48_50
  by_cases to_54 : d-c+1 ≤ 54
  · apply eliminate_band (l:=51) (h:=54) (C:=2500) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 51-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_51_54
  by_cases to_58 : d-c+1 ≤ 58
  · apply eliminate_band (l:=55) (h:=58) (C:=2916) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 55-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_55_58
  by_cases to_63 : d-c+1 ≤ 63
  · apply eliminate_band (l:=59) (h:=63) (C:=3364) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 59-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_59_63
  by_cases to_69 : d-c+1 ≤ 69
  · apply eliminate_band (l:=64) (h:=69) (C:=3969) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 64-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_64_69
  by_cases to_76 : d-c+1 ≤ 76
  · apply eliminate_band (l:=70) (h:=76) (C:=4761) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 70-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_70_76
  by_cases to_84 : d-c+1 ≤ 84
  · apply eliminate_band (l:=77) (h:=84) (C:=5776) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 77-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_77_84
  by_cases to_94 : d-c+1 ≤ 94
  · apply eliminate_band (l:=85) (h:=94) (C:=7056) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 85-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_85_94
  by_cases to_105 : d-c+1 ≤ 105
  · apply eliminate_band (l:=95) (h:=105) (C:=8836) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 95-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_95_105
  by_cases to_119 : d-c+1 ≤ 119
  · apply eliminate_band (l:=106) (h:=119) (C:=11025) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 106-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_106_119
  by_cases to_137 : d-c+1 ≤ 137
  · apply eliminate_band (l:=120) (h:=137) (C:=14161) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 120-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_120_137
  by_cases to_159 : d-c+1 ≤ 159
  · apply eliminate_band (l:=138) (h:=159) (C:=18769) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 138-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_138_159
  by_cases to_187 : d-c+1 ≤ 187
  · apply eliminate_band (l:=160) (h:=187) (C:=25281) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 160-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_160_187
  by_cases to_222 : d-c+1 ≤ 222
  · apply eliminate_band (l:=188) (h:=222) (C:=34969) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 188-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_188_222
  by_cases to_265 : d-c+1 ≤ 265
  · apply eliminate_band (l:=223) (h:=265) (C:=49284) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 223-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_223_265
  by_cases to_320 : d-c+1 ≤ 320
  · apply eliminate_band (l:=266) (h:=320) (C:=70225) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 266-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_266_320
  by_cases to_392 : d-c+1 ≤ 392
  · apply eliminate_band (l:=321) (h:=392) (C:=102400) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 321-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · exact reject_321_392
  by_cases to_404 : d-c+1 ≤ 404
  · apply eliminate_fast (l:=393) (h:=404) (C:=153664) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 393-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_393_404
  by_cases to_419 : d-c+1 ≤ 419
  · apply eliminate_fast (l:=405) (h:=419) (C:=163216) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 405-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_405_419
  by_cases to_432 : d-c+1 ≤ 432
  · apply eliminate_fast (l:=420) (h:=432) (C:=175561) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 420-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_420_432
  by_cases to_449 : d-c+1 ≤ 449
  · apply eliminate_fast (l:=433) (h:=449) (C:=186624) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 433-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_433_449
  by_cases to_465 : d-c+1 ≤ 465
  · apply eliminate_fast (l:=450) (h:=465) (C:=201601) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 450-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_450_465
  by_cases to_479 : d-c+1 ≤ 479
  · apply eliminate_fast (l:=466) (h:=479) (C:=216225) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 466-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_466_479
  by_cases to_497 : d-c+1 ≤ 497
  · apply eliminate_fast (l:=480) (h:=497) (C:=229441) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 480-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_480_497
  by_cases to_512 : d-c+1 ≤ 512
  · apply eliminate_fast (l:=498) (h:=512) (C:=247009) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 498-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_498_512
  by_cases to_533 : d-c+1 ≤ 533
  · apply eliminate_fast (l:=513) (h:=533) (C:=262144) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 513-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_513_533
  by_cases to_553 : d-c+1 ≤ 553
  · apply eliminate_fast (l:=534) (h:=553) (C:=284089) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 534-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_534_553
  by_cases to_571 : d-c+1 ≤ 571
  · apply eliminate_fast (l:=554) (h:=571) (C:=305809) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 554-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_554_571
  by_cases to_597 : d-c+1 ≤ 597
  · apply eliminate_fast (l:=572) (h:=597) (C:=326041) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 572-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_572_597
  by_cases to_624 : d-c+1 ≤ 624
  · apply eliminate_fast (l:=598) (h:=624) (C:=356409) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 598-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_598_624
  by_cases to_652 : d-c+1 ≤ 652
  · apply eliminate_fast (l:=625) (h:=652) (C:=389376) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 625-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_625_652
  by_cases to_682 : d-c+1 ≤ 682
  · apply eliminate_fast (l:=653) (h:=682) (C:=425104) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 653-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_653_682
  by_cases to_714 : d-c+1 ≤ 714
  · apply eliminate_fast (l:=683) (h:=714) (C:=465124) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 683-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_683_714
  by_cases to_749 : d-c+1 ≤ 749
  · apply eliminate_fast (l:=715) (h:=749) (C:=509796) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 715-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_715_749
  by_cases to_779 : d-c+1 ≤ 779
  · apply eliminate_fast (l:=750) (h:=779) (C:=561001) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 750-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_750_779
  by_cases to_812 : d-c+1 ≤ 812
  · apply eliminate_fast (l:=780) (h:=812) (C:=606841) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 780-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_780_812
  by_cases to_849 : d-c+1 ≤ 849
  · apply eliminate_fast (l:=813) (h:=849) (C:=659344) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 813-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_813_849
  by_cases to_892 : d-c+1 ≤ 892
  · apply eliminate_fast (l:=850) (h:=892) (C:=720801) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 850-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_850_892
  by_cases to_933 : d-c+1 ≤ 933
  · apply eliminate_fast (l:=893) (h:=933) (C:=795664) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 893-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_893_933
  by_cases to_982 : d-c+1 ≤ 982
  · apply eliminate_fast (l:=934) (h:=982) (C:=870489) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 934-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_934_982
  by_cases to_1032 : d-c+1 ≤ 1032
  · apply eliminate_fast (l:=983) (h:=1032) (C:=964324) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 983-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_983_1032
  by_cases to_1083 : d-c+1 ≤ 1083
  · apply eliminate_fast (l:=1033) (h:=1083) (C:=1065024) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1033-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1033_1083
  by_cases to_1139 : d-c+1 ≤ 1139
  · apply eliminate_fast (l:=1084) (h:=1139) (C:=1172889) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1084-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1084_1139
  by_cases to_1199 : d-c+1 ≤ 1199
  · apply eliminate_fast (l:=1140) (h:=1199) (C:=1297321) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1140-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1140_1199
  by_cases to_1263 : d-c+1 ≤ 1263
  · apply eliminate_fast (l:=1200) (h:=1263) (C:=1437601) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1200-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1200_1263
  by_cases to_1335 : d-c+1 ≤ 1335
  · apply eliminate_fast (l:=1264) (h:=1335) (C:=1595169) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1264-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1264_1335
  by_cases to_1409 : d-c+1 ≤ 1409
  · apply eliminate_fast (l:=1336) (h:=1409) (C:=1782225) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1336-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1336_1409
  by_cases to_1496 : d-c+1 ≤ 1496
  · apply eliminate_fast (l:=1410) (h:=1496) (C:=1985281) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1410-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1410_1496
  by_cases to_1589 : d-c+1 ≤ 1589
  · apply eliminate_fast (l:=1497) (h:=1589) (C:=2238016) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1497-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1497_1589
  by_cases to_1685 : d-c+1 ≤ 1685
  · apply eliminate_fast (l:=1590) (h:=1685) (C:=2524921) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1590-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1590_1685
  by_cases to_1794 : d-c+1 ≤ 1794
  · apply eliminate_fast (l:=1686) (h:=1794) (C:=2839225) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1686-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1686_1794
  by_cases to_1912 : d-c+1 ≤ 1912
  · apply eliminate_fast (l:=1795) (h:=1912) (C:=3218436) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1795-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1795_1912
  by_cases to_2039 : d-c+1 ≤ 2039
  · apply eliminate_fast (l:=1913) (h:=2039) (C:=3655744) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 1913-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_1913_2039
  by_cases to_2177 : d-c+1 ≤ 2177
  · apply eliminate_fast (l:=2040) (h:=2177) (C:=4157521) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 2040-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_2040_2177
  by_cases to_2327 : d-c+1 ≤ 2327
  · apply eliminate_fast (l:=2178) (h:=2327) (C:=4739329) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 2178-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_2178_2327
  by_cases to_2489 : d-c+1 ≤ 2489
  · apply eliminate_fast (l:=2328) (h:=2489) (C:=5414929) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 2328-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_2328_2489
  by_cases to_2669 : d-c+1 ≤ 2669
  · apply eliminate_fast (l:=2490) (h:=2669) (C:=6195121) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 2490-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_2490_2669
  by_cases to_2863 : d-c+1 ≤ 2863
  · apply eliminate_fast (l:=2670) (h:=2863) (C:=7123561) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 2670-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_2670_2863
  by_cases to_3076 : d-c+1 ≤ 3076
  · apply eliminate_fast (l:=2864) (h:=3076) (C:=8196769) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 2864-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_2864_3076
  by_cases to_3307 : d-c+1 ≤ 3307
  · apply eliminate_fast (l:=3077) (h:=3307) (C:=9461776) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 3077-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_3077_3307
  by_cases to_3566 : d-c+1 ≤ 3566
  · apply eliminate_fast (l:=3308) (h:=3566) (C:=10936249) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 3308-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_3308_3566
  by_cases to_3844 : d-c+1 ≤ 3844
  · apply eliminate_fast (l:=3567) (h:=3844) (C:=12716356) sol short (by omega) (by omega) (by omega)
    · exact (Nat.pow_le_pow_left (show 3567-1 ≤ (d-c+1)-1 by omega) 2).trans size
    · decide
    · exact fast_3567_3844
  apply eliminate_fast (l:=3845) (h:=4096) (C:=14776336) sol short (by omega) (by omega) (by omega)
  · exact (Nat.pow_le_pow_left (show 3845-1 ≤ (d-c+1)-1 by omega) 2).trans size
  · decide
  · exact fast_3845_4096

set_option maxHeartbeats 20000000 in
theorem short_start_1550 {a b c d n : ℕ} (sol : separated a b c d n) (short : b-a≤d-c) (large : 9≤d-c+1) : c ≤ 1550 := by
  have maxlen := short_length_31 sol short
  by_contra! longstart
  by_cases to_10 : d-c+1 ≤ 10
  · apply eliminate_band (l:=9) (h:=10) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_9_10
  by_cases to_12 : d-c+1 ≤ 12
  · apply eliminate_band (l:=11) (h:=12) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_11_12
  by_cases to_14 : d-c+1 ≤ 14
  · apply eliminate_band (l:=13) (h:=14) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_13_14
  by_cases to_16 : d-c+1 ≤ 16
  · apply eliminate_band (l:=15) (h:=16) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_15_16
  by_cases to_18 : d-c+1 ≤ 18
  · apply eliminate_band (l:=17) (h:=18) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_17_18
  by_cases to_20 : d-c+1 ≤ 20
  · apply eliminate_band (l:=19) (h:=20) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_19_20
  by_cases to_22 : d-c+1 ≤ 22
  · apply eliminate_band (l:=21) (h:=22) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_21_22
  by_cases to_24 : d-c+1 ≤ 24
  · apply eliminate_band (l:=23) (h:=24) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_23_24
  by_cases to_26 : d-c+1 ≤ 26
  · apply eliminate_band (l:=25) (h:=26) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_25_26
  by_cases to_28 : d-c+1 ≤ 28
  · apply eliminate_band (l:=27) (h:=28) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_27_28
  by_cases to_30 : d-c+1 ≤ 30
  · apply eliminate_band (l:=29) (h:=30) (C:=1551) sol short (by omega) (by omega) (by omega)
    · omega
    · exact reject_29_30
  apply eliminate_band (l:=31) (h:=31) (C:=1551) sol short (by omega) (by omega) (by omega)
  · omega
  · exact reject_31_31

end HarmonicIntervals
#print axioms HarmonicIntervals.short_start_1550
