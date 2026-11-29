import SeventeenFixedIndexFloor

/-! In the fixed 17/29 phase every odd prime factor of the binary exponent is at least 353. -/

namespace OMA.Fresh0510.FixedCutoff

open OMA.Fresh0510.Binary

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace IndexPrimes

theorem p107 : Nat.Prime 107 := by decide +kernel

theorem p131 : Nat.Prime 131 := by decide +kernel

theorem p191 : Nat.Prime 191 := by decide +kernel

theorem p193 : Nat.Prime 193 := by decide +kernel

theorem p199 : Nat.Prime 199 := by decide +kernel

theorem p211 : Nat.Prime 211 := by decide +kernel

theorem p239 : Nat.Prime 239 := by decide +kernel

theorem p283 : Nat.Prime 283 := by decide +kernel

theorem p331 : Nat.Prime 331 := by decide +kernel

theorem p383 : Nat.Prime 383 := by decide +kernel

theorem p401 : Nat.Prime 401 := by decide +kernel

theorem p409 : Nat.Prime 409 := by decide +kernel

theorem p457 : Nat.Prime 457 := by decide +kernel

theorem p463 : Nat.Prime 463 := by decide +kernel

theorem p491 : Nat.Prime 491 := by decide +kernel

theorem p503 : Nat.Prime 503 := by decide +kernel

theorem p557 : Nat.Prime 557 := by decide +kernel

theorem p569 : Nat.Prime 569 := by decide +kernel

theorem p571 : Nat.Prime 571 := by decide +kernel

theorem p601 : Nat.Prime 601 := by decide +kernel

theorem p613 : Nat.Prime 613 := by decide +kernel

theorem p661 : Nat.Prime 661 := by decide +kernel

theorem p821 : Nat.Prime 821 := by decide +kernel

theorem p839 : Nat.Prime 839 := by decide +kernel

theorem p853 : Nat.Prime 853 := by decide +kernel

theorem p863 : Nat.Prime 863 := by decide +kernel

theorem p887 : Nat.Prime 887 := by decide +kernel

theorem p907 : Nat.Prime 907 := by decide +kernel

theorem p947 : Nat.Prime 947 := by decide +kernel

theorem p953 : Nat.Prime 953 := by decide +kernel

theorem p1009 : Nat.Prime 1009 := by decide +kernel

theorem p1093 : Nat.Prime 1093 := by decide +kernel

theorem p1109 : Nat.Prime 1109 := by decide +kernel

theorem p1381 : Nat.Prime 1381 := by decide +kernel

theorem p1453 : Nat.Prime 1453 := by decide +kernel

theorem p1483 : Nat.Prime 1483 := by decide +kernel

theorem p1489 : Nat.Prime 1489 := by decide +kernel

theorem p1493 : Nat.Prime 1493 := by decide +kernel

theorem p1511 : Nat.Prime 1511 := by decide +kernel

theorem p1543 : Nat.Prime 1543 := by decide +kernel

theorem p1801 : Nat.Prime 1801 := by decide +kernel

theorem p1861 : Nat.Prime 1861 := by decide +kernel

theorem p2053 : Nat.Prime 2053 := by decide +kernel

theorem p2143 : Nat.Prime 2143 := by decide +kernel

theorem p2267 : Nat.Prime 2267 := by decide +kernel

theorem p2399 : Nat.Prime 2399 := by decide +kernel

theorem p2417 : Nat.Prime 2417 := by decide +kernel

theorem p2549 : Nat.Prime 2549 := by decide +kernel

theorem p2621 : Nat.Prime 2621 := by decide +kernel

theorem p2699 : Nat.Prime 2699 := by decide +kernel

theorem p2731 : Nat.Prime 2731 := by decide +kernel

theorem p2789 : Nat.Prime 2789 := by decide +kernel

theorem p2857 : Nat.Prime 2857 := by decide +kernel

theorem p3221 : Nat.Prime 3221 := by
  apply Certs.Pratt.certify 3221 10 12 [2,2,5,7,23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,7,23]:List ℕ), z=2 ∨ z=5 ∨ z=7 ∨ z=23 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr23
  · decide +kernel

theorem p3229 : Nat.Prime 3229 := by
  apply Certs.Pratt.certify 3229 6 12 [2,2,3,269] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,269]:List ℕ), z=2 ∨ z=3 ∨ z=269 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr269
  · decide +kernel

theorem p3547 : Nat.Prime 3547 := by
  apply Certs.Pratt.certify 3547 2 12 [2,3,3,197] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,197]:List ℕ), z=2 ∨ z=3 ∨ z=197 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr197
  · decide +kernel

theorem p3583 : Nat.Prime 3583 := by
  apply Certs.Pratt.certify 3583 3 12 [2,3,3,199] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,199]:List ℕ), z=2 ∨ z=3 ∨ z=199 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p199
  · decide +kernel

theorem p3761 : Nat.Prime 3761 := by
  apply Certs.Pratt.certify 3761 3 12 [2,2,2,2,5,47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,5,47]:List ℕ), z=2 ∨ z=5 ∨ z=47 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr47
  · decide +kernel

theorem p3881 : Nat.Prime 3881 := by
  apply Certs.Pratt.certify 3881 13 12 [2,2,2,5,97] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,5,97]:List ℕ), z=2 ∨ z=5 ∨ z=97 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr97
  · decide +kernel

theorem p3967 : Nat.Prime 3967 := by
  apply Certs.Pratt.certify 3967 6 12 [2,3,661] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,661]:List ℕ), z=2 ∨ z=3 ∨ z=661 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p661
  · decide +kernel

theorem p4001 : Nat.Prime 4001 := by
  apply Certs.Pratt.certify 4001 3 12 [2,2,2,2,2,5,5,5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,5,5,5]:List ℕ), z=2 ∨ z=5 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
  · decide +kernel

theorem p4051 : Nat.Prime 4051 := by
  apply Certs.Pratt.certify 4051 10 12 [2,3,3,3,3,5,5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,3,5,5]:List ℕ), z=2 ∨ z=3 ∨ z=5 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
  · decide +kernel

theorem p4091 : Nat.Prime 4091 := by
  apply Certs.Pratt.certify 4091 2 12 [2,5,409] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,409]:List ℕ), z=2 ∨ z=5 ∨ z=409 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact p409
  · decide +kernel

theorem p4157 : Nat.Prime 4157 := by
  apply Certs.Pratt.certify 4157 2 13 [2,2,1039] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,1039]:List ℕ), z=2 ∨ z=1039 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact CutPrimes.p1039
  · decide +kernel

theorem p4219 : Nat.Prime 4219 := by
  apply Certs.Pratt.certify 4219 2 13 [2,3,19,37] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,19,37]:List ℕ), z=2 ∨ z=3 ∨ z=19 ∨ z=37 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr19
    · exact Certs.pr37
  · decide +kernel

theorem p5233 : Nat.Prime 5233 := by
  apply Certs.Pratt.certify 5233 10 13 [2,2,2,2,3,109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,109]:List ℕ), z=2 ∨ z=3 ∨ z=109 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr109
  · decide +kernel

theorem p5399 : Nat.Prime 5399 := by
  apply Certs.Pratt.certify 5399 7 13 [2,2699] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2699]:List ℕ), z=2 ∨ z=2699 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p2699
  · decide +kernel

theorem p5701 : Nat.Prime 5701 := by
  apply Certs.Pratt.certify 5701 2 13 [2,2,3,5,5,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,5,5,19]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=19 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr19
  · decide +kernel

theorem p6529 : Nat.Prime 6529 := by
  apply Certs.Pratt.certify 6529 7 13 [2,2,2,2,2,2,2,3,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,3,17]:List ℕ), z=2 ∨ z=3 ∨ z=17 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
  · decide +kernel

theorem p6947 : Nat.Prime 6947 := by
  apply Certs.Pratt.certify 6947 2 13 [2,23,151] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,23,151]:List ℕ), z=2 ∨ z=23 ∨ z=151 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr23
    · exact Certs.pr151
  · decide +kernel

theorem p6961 : Nat.Prime 6961 := by
  apply Certs.Pratt.certify 6961 13 13 [2,2,2,2,3,5,29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,5,29]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=29 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr29
  · decide +kernel

theorem p7001 : Nat.Prime 7001 := by
  apply Certs.Pratt.certify 7001 3 13 [2,2,2,5,5,5,7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,5,5,5,7]:List ℕ), z=2 ∨ z=5 ∨ z=7 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr7
  · decide +kernel

theorem p7151 : Nat.Prime 7151 := by
  apply Certs.Pratt.certify 7151 7 13 [2,5,5,11,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,5,11,13]:List ℕ), z=2 ∨ z=5 ∨ z=11 ∨ z=13 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr11
    · exact Certs.pr13
  · decide +kernel

theorem p7789 : Nat.Prime 7789 := by
  apply Certs.Pratt.certify 7789 2 13 [2,2,3,11,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,11,59]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=59 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact Certs.pr59
  · decide +kernel

theorem p8101 : Nat.Prime 8101 := by
  apply Certs.Pratt.certify 8101 6 13 [2,2,3,3,3,3,5,5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,3,3,5,5]:List ℕ), z=2 ∨ z=3 ∨ z=5 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
  · decide +kernel

theorem p8161 : Nat.Prime 8161 := by
  apply Certs.Pratt.certify 8161 7 13 [2,2,2,2,2,3,5,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,5,17]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=17 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr17
  · decide +kernel

theorem p8191 : Nat.Prime 8191 := by
  apply Certs.Pratt.certify 8191 17 13 [2,3,3,5,7,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,5,7,13]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=13 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr13
  · decide +kernel

theorem p8263 : Nat.Prime 8263 := by
  apply Certs.Pratt.certify 8263 3 14 [2,3,3,3,3,3,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,3,3,17]:List ℕ), z=2 ∨ z=3 ∨ z=17 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
  · decide +kernel

theorem p8719 : Nat.Prime 8719 := by
  apply Certs.Pratt.certify 8719 3 14 [2,3,1453] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,1453]:List ℕ), z=2 ∨ z=3 ∨ z=1453 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p1453
  · decide +kernel

theorem p9109 : Nat.Prime 9109 := by
  apply Certs.Pratt.certify 9109 10 14 [2,2,3,3,11,23] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,11,23]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=23 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact Certs.pr23
  · decide +kernel

theorem p9629 : Nat.Prime 9629 := by
  apply Certs.Pratt.certify 9629 2 14 [2,2,29,83] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,29,83]:List ℕ), z=2 ∨ z=29 ∨ z=83 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr29
    · exact Certs.pr83
  · decide +kernel

theorem p10093 : Nat.Prime 10093 := by
  apply Certs.Pratt.certify 10093 2 14 [2,2,3,29,29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,29,29]:List ℕ), z=2 ∨ z=3 ∨ z=29 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr29
  · decide +kernel

theorem p10223 : Nat.Prime 10223 := by
  apply Certs.Pratt.certify 10223 5 14 [2,19,269] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,19,269]:List ℕ), z=2 ∨ z=19 ∨ z=269 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr19
    · exact Certs.pr269
  · decide +kernel

theorem p11119 : Nat.Prime 11119 := by
  apply Certs.Pratt.certify 11119 3 14 [2,3,17,109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,17,109]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=109 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact Certs.pr109
  · decide +kernel

theorem p11177 : Nat.Prime 11177 := by
  apply Certs.Pratt.certify 11177 3 14 [2,2,2,11,127] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,11,127]:List ℕ), z=2 ∨ z=11 ∨ z=127 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr11
    · exact Certs.pr127
  · decide +kernel

theorem p11597 : Nat.Prime 11597 := by
  apply Certs.Pratt.certify 11597 3 14 [2,2,13,223] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,13,223]:List ℕ), z=2 ∨ z=13 ∨ z=223 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr13
    · exact Certs.pr223
  · decide +kernel

theorem p12503 : Nat.Prime 12503 := by
  apply Certs.Pratt.certify 12503 5 14 [2,7,19,47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,7,19,47]:List ℕ), z=2 ∨ z=7 ∨ z=19 ∨ z=47 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr7
    · exact Certs.pr19
    · exact Certs.pr47
  · decide +kernel

theorem p12893 : Nat.Prime 12893 := by
  apply Certs.Pratt.certify 12893 3 14 [2,2,11,293] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,11,293]:List ℕ), z=2 ∨ z=11 ∨ z=293 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr11
    · exact Certs.pr293
  · decide +kernel

theorem p12917 : Nat.Prime 12917 := by
  apply Certs.Pratt.certify 12917 2 14 [2,2,3229] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3229]:List ℕ), z=2 ∨ z=3229 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p3229
  · decide +kernel

theorem p13669 : Nat.Prime 13669 := by
  apply Certs.Pratt.certify 13669 6 14 [2,2,3,17,67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,17,67]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=67 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact Certs.pr67
  · decide +kernel

theorem p14153 : Nat.Prime 14153 := by
  apply Certs.Pratt.certify 14153 3 14 [2,2,2,29,61] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,29,61]:List ℕ), z=2 ∨ z=29 ∨ z=61 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr29
    · exact CutPrimes.p61
  · decide +kernel

theorem p14983 : Nat.Prime 14983 := by
  apply Certs.Pratt.certify 14983 3 14 [2,3,11,227] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,11,227]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=227 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact Certs.pr227
  · decide +kernel

theorem p16981 : Nat.Prime 16981 := by
  apply Certs.Pratt.certify 16981 2 15 [2,2,3,5,283] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,5,283]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=283 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact p283
  · decide +kernel

theorem p17183 : Nat.Prime 17183 := by
  apply Certs.Pratt.certify 17183 5 15 [2,11,11,71] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,11,11,71]:List ℕ), z=2 ∨ z=11 ∨ z=71 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr11
    · exact Certs.pr71
  · decide +kernel

theorem p17443 : Nat.Prime 17443 := by
  apply Certs.Pratt.certify 17443 2 15 [2,3,3,3,17,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,17,19]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=19 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact Certs.pr19
  · decide +kernel

theorem p17449 : Nat.Prime 17449 := by
  apply Certs.Pratt.certify 17449 14 15 [2,2,2,3,727] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,727]:List ℕ), z=2 ∨ z=3 ∨ z=727 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact CutPrimes.p727
  · decide +kernel

theorem p22133 : Nat.Prime 22133 := by
  apply Certs.Pratt.certify 22133 2 15 [2,2,11,503] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,11,503]:List ℕ), z=2 ∨ z=11 ∨ z=503 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr11
    · exact p503
  · decide +kernel

theorem p23633 : Nat.Prime 23633 := by
  apply Certs.Pratt.certify 23633 5 15 [2,2,2,2,7,211] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,7,211]:List ℕ), z=2 ∨ z=7 ∨ z=211 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr7
    · exact p211
  · decide +kernel

theorem p23827 : Nat.Prime 23827 := by
  apply Certs.Pratt.certify 23827 2 15 [2,3,11,19,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,11,19,19]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=19 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact Certs.pr19
  · decide +kernel

theorem p23833 : Nat.Prime 23833 := by
  apply Certs.Pratt.certify 23833 5 15 [2,2,2,3,3,331] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,3,331]:List ℕ), z=2 ∨ z=3 ∨ z=331 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p331
  · decide +kernel

theorem p24943 : Nat.Prime 24943 := by
  apply Certs.Pratt.certify 24943 5 15 [2,3,4157] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,4157]:List ℕ), z=2 ∨ z=3 ∨ z=4157 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p4157
  · decide +kernel

theorem p26317 : Nat.Prime 26317 := by
  apply Certs.Pratt.certify 26317 6 15 [2,2,3,3,17,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,17,43]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=43 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact Certs.pr43
  · decide +kernel

theorem p27031 : Nat.Prime 27031 := by
  apply Certs.Pratt.certify 27031 6 15 [2,3,5,17,53] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,17,53]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=17 ∨ z=53 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr17
    · exact Certs.pr53
  · decide +kernel

theorem p28001 : Nat.Prime 28001 := by
  apply Certs.Pratt.certify 28001 3 15 [2,2,2,2,2,5,5,5,7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,5,5,5,7]:List ℕ), z=2 ∨ z=5 ∨ z=7 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr7
  · decide +kernel

theorem p31643 : Nat.Prime 31643 := by
  apply Certs.Pratt.certify 31643 2 15 [2,13,1217] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,13,1217]:List ℕ), z=2 ∨ z=13 ∨ z=1217 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr13
    · exact Certs.pr1217
  · decide +kernel

theorem p33053 : Nat.Prime 33053 := by
  apply Certs.Pratt.certify 33053 2 16 [2,2,8263] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,8263]:List ℕ), z=2 ∨ z=8263 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p8263
  · decide +kernel

theorem p34367 : Nat.Prime 34367 := by
  apply Certs.Pratt.certify 34367 5 16 [2,17183] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,17183]:List ℕ), z=2 ∨ z=17183 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p17183
  · decide +kernel

theorem p43441 : Nat.Prime 43441 := by
  apply Certs.Pratt.certify 43441 11 16 [2,2,2,2,3,5,181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,5,181]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=181 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr181
  · decide +kernel

theorem p43691 : Nat.Prime 43691 := by
  apply Certs.Pratt.certify 43691 6 16 [2,5,17,257] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,17,257]:List ℕ), z=2 ∨ z=5 ∨ z=17 ∨ z=257 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr17
    · exact Certs.pr257
  · decide +kernel

theorem p44267 : Nat.Prime 44267 := by
  apply Certs.Pratt.certify 44267 2 16 [2,22133] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,22133]:List ℕ), z=2 ∨ z=22133 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p22133
  · decide +kernel

theorem p44381 : Nat.Prime 44381 := by
  apply Certs.Pratt.certify 44381 2 16 [2,2,5,7,317] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,7,317]:List ℕ), z=2 ∨ z=5 ∨ z=7 ∨ z=317 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr7
    · exact CutPrimes.p317
  · decide +kernel

theorem p46307 : Nat.Prime 46307 := by
  apply Certs.Pratt.certify 46307 2 16 [2,13,13,137] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,13,13,137]:List ℕ), z=2 ∨ z=13 ∨ z=137 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr13
    · exact Certs.pr137
  · decide +kernel

theorem p47777 : Nat.Prime 47777 := by
  apply Certs.Pratt.certify 47777 3 16 [2,2,2,2,2,1493] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,1493]:List ℕ), z=2 ∨ z=1493 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p1493
  · decide +kernel

theorem p48341 : Nat.Prime 48341 := by
  apply Certs.Pratt.certify 48341 3 16 [2,2,5,2417] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,2417]:List ℕ), z=2 ∨ z=5 ∨ z=2417 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact p2417
  · decide +kernel

theorem p60889 : Nat.Prime 60889 := by
  apply Certs.Pratt.certify 60889 21 16 [2,2,2,3,43,59] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,43,59]:List ℕ), z=2 ∨ z=3 ∨ z=43 ∨ z=59 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr43
    · exact Certs.pr59
  · decide +kernel

theorem p72251 : Nat.Prime 72251 := by
  apply Certs.Pratt.certify 72251 7 17 [2,5,5,5,17,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,5,5,17,17]:List ℕ), z=2 ∨ z=5 ∨ z=17 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr17
  · decide +kernel

theorem p76511 : Nat.Prime 76511 := by
  apply Certs.Pratt.certify 76511 7 17 [2,5,7,1093] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,7,1093]:List ℕ), z=2 ∨ z=5 ∨ z=7 ∨ z=1093 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr7
    · exact p1093
  · decide +kernel

theorem p77359 : Nat.Prime 77359 := by
  apply Certs.Pratt.certify 77359 3 17 [2,3,12893] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,12893]:List ℕ), z=2 ∨ z=3 ∨ z=12893 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p12893
  · decide +kernel

theorem p87931 : Nat.Prime 87931 := by
  apply Certs.Pratt.certify 87931 10 17 [2,3,3,5,977] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,5,977]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=977 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr977
  · decide +kernel

theorem p96001 : Nat.Prime 96001 := by
  apply Certs.Pratt.certify 96001 7 17 [2,2,2,2,2,2,2,2,3,5,5,5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,2,3,5,5,5]:List ℕ), z=2 ∨ z=3 ∨ z=5 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
  · decide +kernel

theorem p98213 : Nat.Prime 98213 := by
  apply Certs.Pratt.certify 98213 2 17 [2,2,43,571] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,43,571]:List ℕ), z=2 ∨ z=43 ∨ z=571 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr43
    · exact p571
  · decide +kernel

theorem p100799 : Nat.Prime 100799 := by
  apply Certs.Pratt.certify 100799 17 17 [2,101,499] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,101,499]:List ℕ), z=2 ∨ z=101 ∨ z=499 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr101
    · exact CutPrimes.p499
  · decide +kernel

theorem p115903 : Nat.Prime 115903 := by
  apply Certs.Pratt.certify 115903 3 17 [2,3,3,47,137] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,47,137]:List ℕ), z=2 ∨ z=3 ∨ z=47 ∨ z=137 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr47
    · exact Certs.pr137
  · decide +kernel

theorem p117709 : Nat.Prime 117709 := by
  apply Certs.Pratt.certify 117709 2 17 [2,2,3,17,577] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,17,577]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=577 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact CutPrimes.p577
  · decide +kernel

theorem p121369 : Nat.Prime 121369 := by
  apply Certs.Pratt.certify 121369 7 17 [2,2,2,3,13,389] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,13,389]:List ℕ), z=2 ∨ z=3 ∨ z=13 ∨ z=389 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr13
    · exact CutPrimes.p389
  · decide +kernel

theorem p123931 : Nat.Prime 123931 := by
  apply Certs.Pratt.certify 123931 3 17 [2,3,3,3,3,3,3,5,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,3,3,3,5,17]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=17 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr17
  · decide +kernel

theorem p131071 : Nat.Prime 131071 := by
  apply Certs.Pratt.certify 131071 3 17 [2,3,5,17,257] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,17,257]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=17 ∨ z=257 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr17
    · exact Certs.pr257
  · decide +kernel

theorem p137737 : Nat.Prime 137737 := by
  apply Certs.Pratt.certify 137737 5 18 [2,2,2,3,3,1913] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,3,1913]:List ℕ), z=2 ∨ z=3 ∨ z=1913 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr1913
  · decide +kernel

theorem p150769 : Nat.Prime 150769 := by
  apply Certs.Pratt.certify 150769 13 18 [2,2,2,2,3,3,3,349] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,3,3,349]:List ℕ), z=2 ∨ z=3 ∨ z=349 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr349
  · decide +kernel

theorem p155569 : Nat.Prime 155569 := by
  apply Certs.Pratt.certify 155569 13 18 [2,2,2,2,3,7,463] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,7,463]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=463 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact p463
  · decide +kernel

theorem p170353 : Nat.Prime 170353 := by
  apply Certs.Pratt.certify 170353 5 18 [2,2,2,2,3,3,7,13,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,3,7,13,13]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=13 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr13
  · decide +kernel

theorem p176417 : Nat.Prime 176417 := by
  apply Certs.Pratt.certify 176417 3 18 [2,2,2,2,2,37,149] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,37,149]:List ℕ), z=2 ∨ z=37 ∨ z=149 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr37
    · exact Certs.pr149
  · decide +kernel

theorem p180361 : Nat.Prime 180361 := by
  apply Certs.Pratt.certify 180361 21 18 [2,2,2,3,3,3,5,167] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,3,3,5,167]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=167 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact CutPrimes.p167
  · decide +kernel

theorem p184711 : Nat.Prime 184711 := by
  apply Certs.Pratt.certify 184711 3 18 [2,3,5,47,131] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,47,131]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=47 ∨ z=131 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr47
    · exact p131
  · decide +kernel

theorem p187507 : Nat.Prime 187507 := by
  apply Certs.Pratt.certify 187507 3 18 [2,3,3,11,947] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,11,947]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=947 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact p947
  · decide +kernel

theorem p216173 : Nat.Prime 216173 := by
  apply Certs.Pratt.certify 216173 2 18 [2,2,11,17,17,17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,11,17,17,17]:List ℕ), z=2 ∨ z=11 ∨ z=17 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr11
    · exact Certs.pr17
  · decide +kernel

theorem p243367 : Nat.Prime 243367 := by
  apply Certs.Pratt.certify 243367 3 18 [2,3,47,863] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,47,863]:List ℕ), z=2 ∨ z=3 ∨ z=47 ∨ z=863 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr47
    · exact p863
  · decide +kernel

theorem p268501 : Nat.Prime 268501 := by
  apply Certs.Pratt.certify 268501 6 19 [2,2,3,5,5,5,179] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,5,5,5,179]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=179 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr179
  · decide +kernel

theorem p348937 : Nat.Prime 348937 := by
  apply Certs.Pratt.certify 348937 5 19 [2,2,2,3,7,31,67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,7,31,67]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=31 ∨ z=67 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr31
    · exact Certs.pr67
  · decide +kernel

theorem p371851 : Nat.Prime 371851 := by
  apply Certs.Pratt.certify 371851 7 19 [2,3,5,5,37,67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,5,37,67]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=37 ∨ z=67 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr37
    · exact Certs.pr67
  · decide +kernel

theorem p406247 : Nat.Prime 406247 := by
  apply Certs.Pratt.certify 406247 5 19 [2,229,887] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,229,887]:List ℕ), z=2 ∨ z=229 ∨ z=887 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact CutPrimes.p229
    · exact p887
  · decide +kernel

theorem p419527 : Nat.Prime 419527 := by
  apply Certs.Pratt.certify 419527 5 19 [2,3,3,3,17,457] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,17,457]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=457 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact p457
  · decide +kernel

theorem p433507 : Nat.Prime 433507 := by
  apply Certs.Pratt.certify 433507 2 19 [2,3,72251] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,72251]:List ℕ), z=2 ∨ z=3 ∨ z=72251 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p72251
  · decide +kernel

theorem p470837 : Nat.Prime 470837 := by
  apply Certs.Pratt.certify 470837 2 19 [2,2,117709] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,117709]:List ℕ), z=2 ∨ z=117709 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p117709
  · decide +kernel

theorem p591181 : Nat.Prime 591181 := by
  apply Certs.Pratt.certify 591181 2 20 [2,2,3,5,59,167] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,5,59,167]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=59 ∨ z=167 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr59
    · exact CutPrimes.p167
  · decide +kernel

theorem p622277 : Nat.Prime 622277 := by
  apply Certs.Pratt.certify 622277 2 20 [2,2,155569] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,155569]:List ℕ), z=2 ∨ z=155569 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p155569
  · decide +kernel

theorem p644801 : Nat.Prime 644801 := by
  apply Certs.Pratt.certify 644801 3 20 [2,2,2,2,2,2,5,5,13,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,5,5,13,31]:List ℕ), z=2 ∨ z=5 ∨ z=13 ∨ z=31 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr13
    · exact Certs.pr31
  · decide +kernel

theorem p842887 : Nat.Prime 842887 := by
  apply Certs.Pratt.certify 842887 3 20 [2,3,3,3,3,11,11,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,3,11,11,43]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=43 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact Certs.pr43
  · decide +kernel

theorem p1028149 : Nat.Prime 1028149 := by
  apply Certs.Pratt.certify 1028149 2 20 [2,2,3,11,7789] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,11,7789]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=7789 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact p7789
  · decide +kernel

theorem p1074001 : Nat.Prime 1074001 := by
  apply Certs.Pratt.certify 1074001 7 21 [2,2,2,2,3,5,5,5,179] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,5,5,5,179]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=179 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr179
  · decide +kernel

theorem p1177637 : Nat.Prime 1177637 := by
  apply Certs.Pratt.certify 1177637 2 21 [2,2,37,73,109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,37,73,109]:List ℕ), z=2 ∨ z=37 ∨ z=73 ∨ z=109 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr37
    · exact Certs.pr73
    · exact Certs.pr109
  · decide +kernel

theorem p1603673 : Nat.Prime 1603673 := by
  apply Certs.Pratt.certify 1603673 5 21 [2,2,2,7,7,4091] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,7,7,4091]:List ℕ), z=2 ∨ z=7 ∨ z=4091 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr7
    · exact p4091
  · decide +kernel

theorem p1790539 : Nat.Prime 1790539 := by
  apply Certs.Pratt.certify 1790539 7 21 [2,3,107,2789] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,107,2789]:List ℕ), z=2 ∨ z=3 ∨ z=107 ∨ z=2789 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p107
    · exact p2789
  · decide +kernel

theorem p1864003 : Nat.Prime 1864003 := by
  apply Certs.Pratt.certify 1864003 2 21 [2,3,7,44381] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,7,44381]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=44381 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact p44381
  · decide +kernel

theorem p1923169 : Nat.Prime 1923169 := by
  apply Certs.Pratt.certify 1923169 7 21 [2,2,2,2,2,3,13,23,67] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,13,23,67]:List ℕ), z=2 ∨ z=3 ∨ z=13 ∨ z=23 ∨ z=67 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr13
    · exact Certs.pr23
    · exact Certs.pr67
  · decide +kernel

theorem p1934483 : Nat.Prime 1934483 := by
  apply Certs.Pratt.certify 1934483 2 21 [2,11,87931] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,11,87931]:List ℕ), z=2 ∨ z=11 ∨ z=87931 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr11
    · exact p87931
  · decide +kernel

theorem p2020001 : Nat.Prime 2020001 := by
  apply Certs.Pratt.certify 2020001 3 21 [2,2,2,2,2,5,5,5,5,101] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,5,5,5,5,101]:List ℕ), z=2 ∨ z=5 ∨ z=101 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr101
  · decide +kernel

theorem p2582029 : Nat.Prime 2582029 := by
  apply Certs.Pratt.certify 2582029 6 22 [2,2,3,3,17,4219] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,17,4219]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=4219 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact p4219
  · decide +kernel

theorem p2787601 : Nat.Prime 2787601 := by
  apply Certs.Pratt.certify 2787601 7 22 [2,2,2,2,3,5,5,23,101] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,5,5,23,101]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=23 ∨ z=101 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr23
    · exact Certs.pr101
  · decide +kernel

theorem p3411721 : Nat.Prime 3411721 := by
  apply Certs.Pratt.certify 3411721 21 22 [2,2,2,3,3,3,3,3,3,3,3,5,13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,3,3,3,3,3,3,3,5,13]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=13 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr13
  · decide +kernel

theorem p3775501 : Nat.Prime 3775501 := by
  apply Certs.Pratt.certify 3775501 10 22 [2,2,3,3,5,5,5,839] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,5,5,5,839]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=839 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact p839
  · decide +kernel

theorem p4260133 : Nat.Prime 4260133 := by
  apply Certs.Pratt.certify 4260133 5 23 [2,2,3,3,17,6961] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,17,6961]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=6961 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact p6961
  · decide +kernel

theorem p4988699 : Nat.Prime 4988699 := by
  apply Certs.Pratt.certify 4988699 2 23 [2,11,13,17443] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,11,13,17443]:List ℕ), z=2 ∨ z=11 ∨ z=13 ∨ z=17443 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr11
    · exact Certs.pr13
    · exact p17443
  · decide +kernel

theorem p6700417 : Nat.Prime 6700417 := by
  apply Certs.Pratt.certify 6700417 5 23 [2,2,2,2,2,2,2,3,17449] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,3,17449]:List ℕ), z=2 ∨ z=3 ∨ z=17449 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p17449
  · decide +kernel

theorem p7403717 : Nat.Prime 7403717 := by
  apply Certs.Pratt.certify 7403717 2 23 [2,2,109,16981] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,109,16981]:List ℕ), z=2 ∨ z=109 ∨ z=16981 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr109
    · exact p16981
  · decide +kernel

theorem p8475067 : Nat.Prime 8475067 := by
  apply Certs.Pratt.certify 8475067 2 24 [2,3,3,470837] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,470837]:List ℕ), z=2 ∨ z=3 ∨ z=470837 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p470837
  · decide +kernel

theorem p8583937 : Nat.Prime 8583937 := by
  apply Certs.Pratt.certify 8583937 7 24 [2,2,2,2,2,2,2,2,3,11177] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,2,3,11177]:List ℕ), z=2 ∨ z=3 ∨ z=11177 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p11177
  · decide +kernel

theorem p11249177 : Nat.Prime 11249177 := by
  apply Certs.Pratt.certify 11249177 3 24 [2,2,2,59,23833] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,59,23833]:List ℕ), z=2 ∨ z=59 ∨ z=23833 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr59
    · exact p23833
  · decide +kernel

theorem p12729539 : Nat.Prime 12729539 := by
  apply Certs.Pratt.certify 12729539 2 24 [2,661,9629] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,661,9629]:List ℕ), z=2 ∨ z=661 ∨ z=9629 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact p661
    · exact p9629
  · decide +kernel

theorem p12896021 : Nat.Prime 12896021 := by
  apply Certs.Pratt.certify 12896021 2 24 [2,2,5,644801] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,644801]:List ℕ), z=2 ∨ z=5 ∨ z=644801 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact p644801
  · decide +kernel

theorem p14267419 : Nat.Prime 14267419 := by
  apply Certs.Pratt.certify 14267419 2 24 [2,3,11,216173] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,11,216173]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=216173 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact p216173
  · decide +kernel

theorem p14928377 : Nat.Prime 14928377 := by
  apply Certs.Pratt.certify 14928377 3 24 [2,2,2,19,98213] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,19,98213]:List ℕ), z=2 ∨ z=19 ∨ z=98213 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr19
    · exact p98213
  · decide +kernel

theorem p19192897 : Nat.Prime 19192897 := by
  apply Certs.Pratt.certify 19192897 15 25 [2,2,2,2,2,2,3,3,3,29,383] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,3,3,3,29,383]:List ℕ), z=2 ∨ z=3 ∨ z=29 ∨ z=383 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr29
    · exact p383
  · decide +kernel

theorem p22253377 : Nat.Prime 22253377 := by
  apply Certs.Pratt.certify 22253377 5 25 [2,2,2,2,2,2,3,115903] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,3,115903]:List ℕ), z=2 ∨ z=3 ∨ z=115903 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p115903
  · decide +kernel

theorem p22366891 : Nat.Prime 22366891 := by
  apply Certs.Pratt.certify 22366891 3 25 [2,3,3,5,7,13,2731] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,5,7,13,2731]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=13 ∨ z=2731 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr13
    · exact p2731
  · decide +kernel

theorem p22624001 : Nat.Prime 22624001 := by
  apply Certs.Pratt.certify 22624001 3 25 [2,2,2,2,2,2,2,2,5,5,5,7,101] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,2,5,5,5,7,101]:List ℕ), z=2 ∨ z=5 ∨ z=7 ∨ z=101 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr101
  · decide +kernel

theorem p22851329 : Nat.Prime 22851329 := by
  apply Certs.Pratt.certify 22851329 3 25 [2,2,2,2,2,2,2,2,23,3881] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,2,23,3881]:List ℕ), z=2 ∨ z=23 ∨ z=3881 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr23
    · exact p3881
  · decide +kernel

theorem p34156781 : Nat.Prime 34156781 := by
  apply Certs.Pratt.certify 34156781 3 26 [2,2,5,7,29,47,179] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,7,29,47,179]:List ℕ), z=2 ∨ z=5 ∨ z=7 ∨ z=29 ∨ z=47 ∨ z=179 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr29
    · exact Certs.pr47
    · exact Certs.pr179
  · decide +kernel

theorem p36558773 : Nat.Prime 36558773 := by
  apply Certs.Pratt.certify 36558773 2 26 [2,2,17,43,12503] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,17,43,12503]:List ℕ), z=2 ∨ z=17 ∨ z=43 ∨ z=12503 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr17
    · exact Certs.pr43
    · exact p12503
  · decide +kernel

theorem p40932193 : Nat.Prime 40932193 := by
  apply Certs.Pratt.certify 40932193 5 26 [2,2,2,2,2,3,7,17,3583] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,7,17,3583]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=17 ∨ z=3583 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr17
    · exact p3583
  · decide +kernel

theorem p46239731 : Nat.Prime 46239731 := by
  apply Certs.Pratt.certify 46239731 6 26 [2,5,19,243367] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,19,243367]:List ℕ), z=2 ∨ z=5 ∨ z=19 ∨ z=243367 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr19
    · exact p243367
  · decide +kernel

theorem p62770849 : Nat.Prime 62770849 := by
  apply Certs.Pratt.certify 62770849 13 26 [2,2,2,2,2,3,7,29,3221] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,7,29,3221]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=29 ∨ z=3221 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr29
    · exact p3221
  · decide +kernel

theorem p70247461 : Nat.Prime 70247461 := by
  apply Certs.Pratt.certify 70247461 2 27 [2,2,3,5,37,31643] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,5,37,31643]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=37 ∨ z=31643 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr37
    · exact p31643
  · decide +kernel

theorem p72778369 : Nat.Prime 72778369 := by
  apply Certs.Pratt.certify 72778369 7 27 [2,2,2,2,2,2,2,3,13,61,239] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,3,13,61,239]:List ℕ), z=2 ∨ z=3 ∨ z=13 ∨ z=61 ∨ z=239 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr13
    · exact CutPrimes.p61
    · exact p239
  · decide +kernel

theorem p180970973 : Nat.Prime 180970973 := by
  apply Certs.Pratt.certify 180970973 2 28 [2,2,7,13,19,137,191] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,7,13,19,137,191]:List ℕ), z=2 ∨ z=7 ∨ z=13 ∨ z=19 ∨ z=137 ∨ z=191 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr7
    · exact Certs.pr13
    · exact Certs.pr19
    · exact Certs.pr137
    · exact p191
  · decide +kernel

theorem p183619517 : Nat.Prime 183619517 := by
  apply Certs.Pratt.certify 183619517 2 28 [2,2,17,61,44267] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,17,61,44267]:List ℕ), z=2 ∨ z=17 ∨ z=61 ∨ z=44267 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr17
    · exact CutPrimes.p61
    · exact p44267
  · decide +kernel

theorem p202029703 : Nat.Prime 202029703 := by
  apply Certs.Pratt.certify 202029703 3 28 [2,3,7,79,60889] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,7,79,60889]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=79 ∨ z=60889 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr79
    · exact p60889
  · decide +kernel

theorem p229668251 : Nat.Prime 229668251 := by
  apply Certs.Pratt.certify 229668251 7 28 [2,5,5,5,7,37,3547] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,5,5,7,37,3547]:List ℕ), z=2 ∨ z=5 ∨ z=7 ∨ z=37 ∨ z=3547 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr37
    · exact p3547
  · decide +kernel

theorem p318194713 : Nat.Prime 318194713 := by
  apply Certs.Pratt.certify 318194713 10 29 [2,2,2,3,3,11,17,23633] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,3,11,17,23633]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=17 ∨ z=23633 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact Certs.pr17
    · exact p23633
  · decide +kernel

theorem p348975667 : Nat.Prime 348975667 := by
  apply Certs.Pratt.certify 348975667 14 29 [2,3,3,13,569,2621] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,13,569,2621]:List ℕ), z=2 ∨ z=3 ∨ z=13 ∨ z=569 ∨ z=2621 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr13
    · exact p569
    · exact p2621
  · decide +kernel

theorem p916978591 : Nat.Prime 916978591 := by
  apply Certs.Pratt.certify 916978591 11 30 [2,3,3,3,5,11,59,5233] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,5,11,59,5233]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=11 ∨ z=59 ∨ z=5233 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr11
    · exact Certs.pr59
    · exact p5233
  · decide +kernel

theorem p1303841543 : Nat.Prime 1303841543 := by
  apply Certs.Pratt.certify 1303841543 5 31 [2,337,1934483] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,337,1934483]:List ℕ), z=2 ∨ z=337 ∨ z=1934483 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr337
    · exact p1934483
  · decide +kernel

theorem p1326700741 : Nat.Prime 1326700741 := by
  apply Certs.Pratt.certify 1326700741 13 31 [2,2,3,5,17,17,76511] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,5,17,17,76511]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=17 ∨ z=76511 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr17
    · exact p76511
  · decide +kernel

theorem p1658432609 : Nat.Prime 1658432609 := by
  apply Certs.Pratt.certify 1658432609 15 31 [2,2,2,2,2,7,7403717] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,7,7403717]:List ℕ), z=2 ∨ z=7 ∨ z=7403717 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr7
    · exact p7403717
  · decide +kernel

theorem p3173389601 : Nat.Prime 3173389601 := by
  apply Certs.Pratt.certify 3173389601 6 32 [2,2,2,2,2,5,5,571,6947] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,5,5,571,6947]:List ℕ), z=2 ∨ z=5 ∨ z=571 ∨ z=6947 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact p571
    · exact p6947
  · decide +kernel

theorem p3249797293 : Nat.Prime 3249797293 := by
  apply Certs.Pratt.certify 3249797293 2 32 [2,2,3,3,7,12896021] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,7,12896021]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=12896021 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact p12896021
  · decide +kernel

theorem p4204230617 : Nat.Prime 4204230617 := by
  apply Certs.Pratt.certify 4204230617 3 32 [2,2,2,421,809,1543] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,421,809,1543]:List ℕ), z=2 ∨ z=421 ∨ z=809 ∨ z=1543 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact CutPrimes.p421
    · exact CutPrimes.p809
    · exact p1543
  · decide +kernel

theorem p4852463129 : Nat.Prime 4852463129 := by
  apply Certs.Pratt.certify 4852463129 3 33 [2,2,2,193,271,11597] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,193,271,11597]:List ℕ), z=2 ∨ z=193 ∨ z=271 ∨ z=11597 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact p193
    · exact Certs.pr271
    · exact p11597
  · decide +kernel

theorem p12752487613 : Nat.Prime 12752487613 := by
  apply Certs.Pratt.certify 12752487613 2 34 [2,2,3,3,3,67,947,1861] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,3,67,947,1861]:List ℕ), z=2 ∨ z=3 ∨ z=67 ∨ z=947 ∨ z=1861 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr67
    · exact p947
    · exact p1861
  · decide +kernel

theorem p26159806891 : Nat.Prime 26159806891 := by
  apply Certs.Pratt.certify 26159806891 3 35 [2,3,3,5,7,7,17,348937] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,5,7,7,17,348937]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=17 ∨ z=348937 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr17
    · exact p348937
  · decide +kernel

theorem p48980415881 : Nat.Prime 48980415881 := by
  apply Certs.Pratt.certify 48980415881 7 36 [2,2,2,5,11,631,176417] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,5,11,631,176417]:List ℕ), z=2 ∨ z=5 ∨ z=11 ∨ z=631 ∨ z=176417 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr11
    · exact Certs.pr631
    · exact p176417
  · decide +kernel

theorem p75676151107 : Nat.Prime 75676151107 := by
  apply Certs.Pratt.certify 75676151107 3 37 [2,3,3,4204230617] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,4204230617]:List ℕ), z=2 ∨ z=3 ∨ z=4204230617 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p4204230617
  · decide +kernel

theorem p125180975503 : Nat.Prime 125180975503 := by
  apply Certs.Pratt.certify 125180975503 3 37 [2,3,3,3,3,11,70247461] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,3,11,70247461]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=70247461 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact p70247461
  · decide +kernel

theorem p224561296787 : Nat.Prime 224561296787 := by
  apply Certs.Pratt.certify 224561296787 2 38 [2,71,317,4988699] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,71,317,4988699]:List ℕ), z=2 ∨ z=71 ∨ z=317 ∨ z=4988699 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr71
    · exact CutPrimes.p317
    · exact p4988699
  · decide +kernel

theorem p269089806001 : Nat.Prime 269089806001 := by
  apply Certs.Pratt.certify 269089806001 37 38 [2,2,2,2,3,5,5,5,41,107,10223] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,5,5,5,41,107,10223]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=41 ∨ z=107 ∨ z=10223 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr41
    · exact p107
    · exact p10223
  · decide +kernel

theorem p275192035619 : Nat.Prime 275192035619 := by
  apply Certs.Pratt.certify 275192035619 2 39 [2,47,191,331,46307] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,47,191,331,46307]:List ℕ), z=2 ∨ z=47 ∨ z=191 ∨ z=331 ∨ z=46307 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr47
    · exact p191
    · exact p331
    · exact p46307
  · decide +kernel

theorem p286297736737 : Nat.Prime 286297736737 := by
  apply Certs.Pratt.certify 286297736737 7 39 [2,2,2,2,2,3,11,79,79,43441] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,11,79,79,43441]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=79 ∨ z=43441 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact Certs.pr79
    · exact p43441
  · decide +kernel

theorem p500723902013 : Nat.Prime 500723902013 := by
  apply Certs.Pratt.certify 500723902013 2 39 [2,2,125180975503] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,125180975503]:List ℕ), z=2 ∨ z=125180975503 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p125180975503
  · decide +kernel

theorem p626010495527 : Nat.Prime 626010495527 := by
  apply Certs.Pratt.certify 626010495527 7 40 [2,13,12917,1864003] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,13,12917,1864003]:List ℕ), z=2 ∨ z=13 ∨ z=12917 ∨ z=1864003 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr13
    · exact p12917
    · exact p1864003
  · decide +kernel

theorem p1113491139767 : Nat.Prime 1113491139767 := by
  apply Certs.Pratt.certify 1113491139767 5 41 [2,79,821,8583937] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,79,821,8583937]:List ℕ), z=2 ∨ z=79 ∨ z=821 ∨ z=8583937 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr79
    · exact p821
    · exact p8583937
  · decide +kernel

theorem p1467129352609 : Nat.Prime 1467129352609 := by
  apply Certs.Pratt.certify 1467129352609 11 41 [2,2,2,2,2,3,3,17,67,491,9109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,3,17,67,491,9109]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=67 ∨ z=491 ∨ z=9109 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact Certs.pr67
    · exact p491
    · exact p9109
  · decide +kernel

theorem p1481124532001 : Nat.Prime 1481124532001 := by
  apply Certs.Pratt.certify 1481124532001 3 41 [2,2,2,2,2,5,5,5,2053,180361] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,5,5,5,2053,180361]:List ℕ), z=2 ∨ z=5 ∨ z=2053 ∨ z=180361 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact p2053
    · exact p180361
  · decide +kernel

theorem p1864388056649 : Nat.Prime 1864388056649 := by
  apply Certs.Pratt.certify 1864388056649 3 41 [2,2,2,13,13,19,173,419527] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,13,13,19,173,419527]:List ℕ), z=2 ∨ z=13 ∨ z=19 ∨ z=173 ∨ z=419527 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr13
    · exact Certs.pr19
    · exact Certs.pr173
    · exact p419527
  · decide +kernel

theorem p1920034729213 : Nat.Prime 1920034729213 := by
  apply Certs.Pratt.certify 1920034729213 2 41 [2,2,3,2549,62770849] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,2549,62770849]:List ℕ), z=2 ∨ z=3 ∨ z=2549 ∨ z=62770849 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p2549
    · exact p62770849
  · decide +kernel

theorem p1983342450029 : Nat.Prime 1983342450029 := by
  apply Certs.Pratt.certify 1983342450029 2 41 [2,2,23,1511,14267419] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,23,1511,14267419]:List ℕ), z=2 ∨ z=23 ∨ z=1511 ∨ z=14267419 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr23
    · exact p1511
    · exact p14267419
  · decide +kernel

theorem p14233598036243 : Nat.Prime 14233598036243 := by
  apply Certs.Pratt.certify 14233598036243 2 44 [2,13,53,23827,433507] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,13,53,23827,433507]:List ℕ), z=2 ∨ z=13 ∨ z=53 ∨ z=23827 ∨ z=433507 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr13
    · exact Certs.pr53
    · exact p23827
    · exact p433507
  · decide +kernel

theorem p18632456228623 : Nat.Prime 18632456228623 := by
  apply Certs.Pratt.certify 18632456228623 3 45 [2,3,59,1109,1381,34367] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,59,1109,1381,34367]:List ℕ), z=2 ∨ z=3 ∨ z=59 ∨ z=1109 ∨ z=1381 ∨ z=34367 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr59
    · exact p1109
    · exact p1381
    · exact p34367
  · decide +kernel

theorem p27439122228481 : Nat.Prime 27439122228481 := by
  apply Certs.Pratt.certify 27439122228481 7 45 [2,2,2,2,2,2,2,2,3,3,3,5,17,79,591181] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,2,3,3,3,5,17,79,591181]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=17 ∨ z=79 ∨ z=591181 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr17
    · exact Certs.pr79
    · exact p591181
  · decide +kernel

theorem p51942142483141 : Nat.Prime 51942142483141 := by
  apply Certs.Pratt.certify 51942142483141 2 46 [2,2,3,5,7,13,83,2399,47777] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,5,7,13,83,2399,47777]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=13 ∨ z=83 ∨ z=2399 ∨ z=47777 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr13
    · exact Certs.pr83
    · exact p2399
    · exact p47777
  · decide +kernel

theorem p90955997072327 : Nat.Prime 90955997072327 := by
  apply Certs.Pratt.certify 90955997072327 5 47 [2,23,1028149,1923169] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,23,1028149,1923169]:List ℕ), z=2 ∨ z=23 ∨ z=1028149 ∨ z=1923169 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr23
    · exact p1028149
    · exact p1923169
  · decide +kernel

theorem p737539985835313 : Nat.Prime 737539985835313 := by
  apply Certs.Pratt.certify 737539985835313 5 50 [2,2,2,2,3,11,17,1777,46239731] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,11,17,1777,46239731]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=17 ∨ z=1777 ∨ z=46239731 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact Certs.pr17
    · exact CutPrimes.p1777
    · exact p46239731
  · decide +kernel

theorem p800502326409847 : Nat.Prime 800502326409847 := by
  apply Certs.Pratt.certify 800502326409847 3 50 [2,3,41,43,75676151107] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,41,43,75676151107]:List ℕ), z=2 ∨ z=3 ∨ z=41 ∨ z=43 ∨ z=75676151107 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr41
    · exact Certs.pr43
    · exact p75676151107
  · decide +kernel

theorem p1286423268572711 : Nat.Prime 1286423268572711 := by
  apply Certs.Pratt.certify 1286423268572711 11 51 [2,5,67,1920034729213] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,67,1920034729213]:List ℕ), z=2 ∨ z=5 ∨ z=67 ∨ z=1920034729213 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr67
    · exact p1920034729213
  · decide +kernel

theorem p8447100712364371 : Nat.Prime 8447100712364371 := by
  apply Certs.Pratt.certify 8447100712364371 2 53 [2,3,5,7,1177637,34156781] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,7,1177637,34156781]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=1177637 ∨ z=34156781 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr7
    · exact p1177637
    · exact p34156781
  · decide +kernel

theorem p12458723489217613 : Nat.Prime 12458723489217613 := by
  apply Certs.Pratt.certify 12458723489217613 5 54 [2,2,3,3,3,3,17,2897,10093,77359] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,3,3,17,2897,10093,77359]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=2897 ∨ z=10093 ∨ z=77359 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact Certs.pr2897
    · exact p10093
    · exact p77359
  · decide +kernel

theorem p22625271329336833 : Nat.Prime 22625271329336833 := by
  apply Certs.Pratt.certify 22625271329336833 5 55 [2,2,2,2,2,2,2,2,2,3,13,31,263,1009,137737] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,2,2,3,13,31,263,1009,137737]:List ℕ), z=2 ∨ z=3 ∨ z=13 ∨ z=31 ∨ z=263 ∨ z=1009 ∨ z=137737 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr13
    · exact Certs.pr31
    · exact CutPrimes.p263
    · exact p1009
    · exact p137737
  · decide +kernel

theorem p41113485425223749 : Nat.Prime 41113485425223749 := by
  apply Certs.Pratt.certify 41113485425223749 2 56 [2,2,37,149,1864388056649] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,37,149,1864388056649]:List ℕ), z=2 ∨ z=37 ∨ z=149 ∨ z=1864388056649 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr37
    · exact Certs.pr149
    · exact p1864388056649
  · decide +kernel

theorem p84471007123643711 : Nat.Prime 84471007123643711 := by
  apply Certs.Pratt.certify 84471007123643711 14 57 [2,5,8447100712364371] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,8447100712364371]:List ℕ), z=2 ∨ z=5 ∨ z=8447100712364371 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact p8447100712364371
  · decide +kernel

theorem p168942014247287423 : Nat.Prime 168942014247287423 := by
  apply Certs.Pratt.certify 168942014247287423 5 58 [2,84471007123643711] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,84471007123643711]:List ℕ), z=2 ∨ z=84471007123643711 := by decide +kernel
    rcases cover z hz with rfl | rfl
    · exact Certs.pr2
    · exact p84471007123643711
  · decide +kernel

theorem p238495197879143209 : Nat.Prime 238495197879143209 := by
  apply Certs.Pratt.certify 238495197879143209 19 58 [2,2,2,3,3,3,3,3,3,17,33053,72778369] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,3,3,3,3,3,17,33053,72778369]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=33053 ∨ z=72778369 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact p33053
    · exact p72778369
  · decide +kernel

theorem p432120791096026381 : Nat.Prime 432120791096026381 := by
  apply Certs.Pratt.certify 432120791096026381 2 59 [2,2,3,3,5,17,127,419,14153,187507] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,5,17,127,419,14153,187507]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=17 ∨ z=127 ∨ z=419 ∨ z=14153 ∨ z=187507 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr17
    · exact Certs.pr127
    · exact CutPrimes.p419
    · exact p14153
    · exact p187507
  · decide +kernel

theorem p1869533805437661607 : Nat.Prime 1869533805437661607 := by
  apply Certs.Pratt.certify 1869533805437661607 3 61 [2,3,622277,500723902013] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,622277,500723902013]:List ℕ), z=2 ∨ z=3 ∨ z=622277 ∨ z=500723902013 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p622277
    · exact p500723902013
  · decide +kernel

theorem p4710883168879506001 : Nat.Prime 4710883168879506001 := by
  apply Certs.Pratt.certify 4710883168879506001 19 63 [2,2,2,2,3,3,5,5,5,41,41,184711,842887] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,3,5,5,5,41,41,184711,842887]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=41 ∨ z=184711 ∨ z=842887 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr41
    · exact p184711
    · exact p842887
  · decide +kernel

theorem p18446744069414584321 : Nat.Prime 18446744069414584321 := by
  apply Certs.Pratt.certify 18446744069414584321 7 64 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,17,257,65537] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,17,257,65537]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=17 ∨ z=257 ∨ z=65537 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr17
    · exact Certs.pr257
    · exact CutPrimes.p65537
  · decide +kernel

theorem p47970133603445383501 : Nat.Prime 47970133603445383501 := by
  apply Certs.Pratt.certify 47970133603445383501 6 66 [2,2,3,5,5,5,19,89,1483,12752487613] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,5,5,5,19,89,1483,12752487613]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=19 ∨ z=89 ∨ z=1483 ∨ z=12752487613 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr19
    · exact Certs.pr89
    · exact p1483
    · exact p12752487613
  · decide +kernel

theorem p59105668059197932127 : Nat.Prime 59105668059197932127 := by
  apply Certs.Pratt.certify 59105668059197932127 5 66 [2,29,37,8475067,3249797293] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,29,37,8475067,3249797293]:List ℕ), z=2 ∨ z=29 ∨ z=37 ∨ z=8475067 ∨ z=3249797293 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr29
    · exact Certs.pr37
    · exact p8475067
    · exact p3249797293
  · decide +kernel

theorem p64174511176018260947 : Nat.Prime 64174511176018260947 := by
  apply Certs.Pratt.certify 64174511176018260947 2 66 [2,24943,1286423268572711] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,24943,1286423268572711]:List ℕ), z=2 ∨ z=24943 ∨ z=1286423268572711 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact p24943
    · exact p1286423268572711
  · decide +kernel

theorem p75233667462026213617 : Nat.Prime 75233667462026213617 := by
  apply Certs.Pratt.certify 75233667462026213617 5 67 [2,2,2,2,3,7,83,9803,275192035619] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,7,83,9803,275192035619]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=83 ∨ z=9803 ∨ z=275192035619 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr83
    · exact CutPrimes.p9803
    · exact p275192035619
  · decide +kernel

theorem p94291866932171243501 : Nat.Prime 94291866932171243501 := by
  apply Certs.Pratt.certify 94291866932171243501 3 67 [2,2,5,5,5,11,557,1603673,19192897] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,5,5,11,557,1603673,19192897]:List ℕ), z=2 ∨ z=5 ∨ z=11 ∨ z=557 ∨ z=1603673 ∨ z=19192897 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr11
    · exact p557
    · exact p1603673
    · exact p19192897
  · decide +kernel

theorem p243039394706896008911 : Nat.Prime 243039394706896008911 := by
  apply Certs.Pratt.certify 243039394706896008911 7 68 [2,5,13,1869533805437661607] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,13,1869533805437661607]:List ℕ), z=2 ∨ z=5 ∨ z=13 ∨ z=1869533805437661607 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr13
    · exact p1869533805437661607
  · decide +kernel

theorem p381364611866507317969 : Nat.Prime 381364611866507317969 := by
  apply Certs.Pratt.certify 381364611866507317969 11 69 [2,2,2,2,3,3,79,36558773,916978591] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,3,79,36558773,916978591]:List ℕ), z=2 ∨ z=3 ∨ z=79 ∨ z=36558773 ∨ z=916978591 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr79
    · exact p36558773
    · exact p916978591
  · decide +kernel

theorem p2567116593690176996441 : Nat.Prime 2567116593690176996441 := by
  apply Certs.Pratt.certify 2567116593690176996441 6 72 [2,2,2,5,7,100799,90955997072327] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,5,7,100799,90955997072327]:List ℕ), z=2 ∨ z=5 ∨ z=7 ∨ z=100799 ∨ z=90955997072327 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr7
    · exact p100799
    · exact p90955997072327
  · decide +kernel

theorem p5519485418336288303251 : Nat.Prime 5519485418336288303251 := by
  apply Certs.Pratt.certify 5519485418336288303251 3 73 [2,3,5,5,5,179,41113485425223749] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,5,5,5,179,41113485425223749]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=179 ∨ z=41113485425223749 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr179
    · exact p41113485425223749
  · decide +kernel

theorem p9069145208822883441487 : Nat.Prime 9069145208822883441487 := by
  apply Certs.Pratt.certify 9069145208822883441487 5 73 [2,3,23,389,168942014247287423] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,23,389,168942014247287423]:List ℕ), z=2 ∨ z=3 ∨ z=23 ∨ z=389 ∨ z=168942014247287423 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr23
    · exact CutPrimes.p389
    · exact p168942014247287423
  · decide +kernel

theorem p13076104954312123998277 : Nat.Prime 13076104954312123998277 := by
  apply Certs.Pratt.certify 13076104954312123998277 2 74 [2,2,3,4852463129,224561296787] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,4852463129,224561296787]:List ℕ), z=2 ∨ z=3 ∨ z=4852463129 ∨ z=224561296787 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p4852463129
    · exact p224561296787
  · decide +kernel

theorem p201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  apply Certs.Pratt.certify 201487636602438195784363 3 78 [2,3,7,79,2731,8191,121369,22366891] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,7,79,2731,8191,121369,22366891]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=79 ∨ z=2731 ∨ z=8191 ∨ z=121369 ∨ z=22366891 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr79
    · exact p2731
    · exact p8191
    · exact p121369
    · exact p22366891
  · decide +kernel

theorem p604462909806215075725313 : Nat.Prime 604462909806215075725313 := by
  apply Certs.Pratt.certify 604462909806215075725313 3 79 [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,7,79,8191,121369] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,7,79,8191,121369]:List ℕ), z=2 ∨ z=7 ∨ z=79 ∨ z=8191 ∨ z=121369 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr7
    · exact Certs.pr79
    · exact p8191
    · exact p121369
  · decide +kernel

theorem p33202453557274884104344751 : Nat.Prime 33202453557274884104344751 := by
  apply Certs.Pratt.certify 33202453557274884104344751 17 85 [2,5,5,5,14983,180970973,48980415881] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,5,5,14983,180970973,48980415881]:List ℕ), z=2 ∨ z=5 ∨ z=14983 ∨ z=180970973 ∨ z=48980415881 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact p14983
    · exact p180970973
    · exact p48980415881
  · decide +kernel

theorem p75582488424179347083438319 : Nat.Prime 75582488424179347083438319 := by
  apply Certs.Pratt.certify 75582488424179347083438319 6 86 [2,3,3,17,67,853,5399,800502326409847] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,17,67,853,5399,800502326409847]:List ℕ), z=2 ∨ z=3 ∨ z=17 ∨ z=67 ∨ z=853 ∨ z=5399 ∨ z=800502326409847 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr17
    · exact Certs.pr67
    · exact p853
    · exact p5399
    · exact p800502326409847
  · decide +kernel

theorem p21034716362691221244732364781 : Nat.Prime 21034716362691221244732364781 := by
  apply Certs.Pratt.certify 21034716362691221244732364781 3 95 [2,2,5,23,907,8719,406247,14233598036243] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,5,23,907,8719,406247,14233598036243]:List ℕ), z=2 ∨ z=5 ∨ z=23 ∨ z=907 ∨ z=8719 ∨ z=406247 ∨ z=14233598036243 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr23
    · exact p907
    · exact p8719
    · exact p406247
    · exact p14233598036243
  · decide +kernel

theorem p2973952464167943375245794685394763 : Nat.Prime 2973952464167943375245794685394763 := by
  apply Certs.Pratt.certify 2973952464167943375245794685394763 2 112 [2,3,14928377,33202453557274884104344751] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,14928377,33202453557274884104344751]:List ℕ), z=2 ∨ z=3 ∨ z=14928377 ∨ z=33202453557274884104344751 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p14928377
    · exact p33202453557274884104344751
  · decide +kernel

theorem p22267324975555118037241283257146989 : Nat.Prime 22267324975555118037241283257146989 := by
  apply Certs.Pratt.certify 22267324975555118037241283257146989 2 115 [2,2,170353,12729539,2567116593690176996441] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,170353,12729539,2567116593690176996441]:List ℕ), z=2 ∨ z=170353 ∨ z=12729539 ∨ z=2567116593690176996441 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact p170353
    · exact p12729539
    · exact p2567116593690176996441
  · decide +kernel

theorem p130106157326452186912370564274107987 : Nat.Prime 130106157326452186912370564274107987 := by
  apply Certs.Pratt.certify 130106157326452186912370564274107987 2 117 [2,31,67,1489,21034716362691221244732364781] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,31,67,1489,21034716362691221244732364781]:List ℕ), z=2 ∨ z=31 ∨ z=67 ∨ z=1489 ∨ z=21034716362691221244732364781 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr31
    · exact Certs.pr67
    · exact p1489
    · exact p21034716362691221244732364781
  · decide +kernel

theorem p267207899706661416446895399085763869 : Nat.Prime 267207899706661416446895399085763869 := by
  apply Certs.Pratt.certify 267207899706661416446895399085763869 2 118 [2,2,3,22267324975555118037241283257146989] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,22267324975555118037241283257146989]:List ℕ), z=2 ∨ z=3 ∨ z=22267324975555118037241283257146989 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p22267324975555118037241283257146989
  · decide +kernel

theorem p3457985087701649672129542329150878771058091627 : Nat.Prime 3457985087701649672129542329150878771058091627 := by
  apply Certs.Pratt.certify 3457985087701649672129542329150878771058091627 2 152 [2,3,3,3,3,3,13,59,149,233,267207899706661416446895399085763869] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,3,3,3,3,3,13,59,149,233,267207899706661416446895399085763869]:List ℕ), z=2 ∨ z=3 ∨ z=13 ∨ z=59 ∨ z=149 ∨ z=233 ∨ z=267207899706661416446895399085763869 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr13
    · exact Certs.pr59
    · exact Certs.pr149
    · exact Certs.pr233
    · exact p267207899706661416446895399085763869
  · decide +kernel

theorem p66189877376416536910469571972801055096366238040551 : Nat.Prime 66189877376416536910469571972801055096366238040551 := by
  apply Certs.Pratt.certify 66189877376416536910469571972801055096366238040551 7 166 [2,5,5,31,3967,22851329,51942142483141,9069145208822883441487] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,5,5,31,3967,22851329,51942142483141,9069145208822883441487]:List ℕ), z=2 ∨ z=5 ∨ z=31 ∨ z=3967 ∨ z=22851329 ∨ z=51942142483141 ∨ z=9069145208822883441487 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr5
    · exact Certs.pr31
    · exact p3967
    · exact p22851329
    · exact p51942142483141
    · exact p9069145208822883441487
  · decide +kernel

theorem p463840287723948480420768289862982274834648178479273 : Nat.Prime 463840287723948480420768289862982274834648178479273 := by
  apply Certs.Pratt.certify 463840287723948480420768289862982274834648178479273 7 169 [2,2,2,3,3,3,3,3,3,23,3457985087701649672129542329150878771058091627] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,3,3,3,3,3,3,23,3457985087701649672129542329150878771058091627]:List ℕ), z=2 ∨ z=3 ∨ z=23 ∨ z=3457985087701649672129542329150878771058091627 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr23
    · exact p3457985087701649672129542329150878771058091627
  · decide +kernel

theorem p59172164645028610815834244303800378546656478925516031549 : Nat.Prime 59172164645028610815834244303800378546656478925516031549 := by
  apply Certs.Pratt.certify 59172164645028610815834244303800378546656478925516031549 2 186 [2,2,163,27031,183619517,75233667462026213617,243039394706896008911] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,163,27031,183619517,75233667462026213617,243039394706896008911]:List ℕ), z=2 ∨ z=163 ∨ z=27031 ∨ z=183619517 ∨ z=75233667462026213617 ∨ z=243039394706896008911 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr163
    · exact p27031
    · exact p183619517
    · exact p75233667462026213617
    · exact p243039394706896008911
  · decide +kernel

theorem p471211668918301561515489208246219513333426679953187468148445645729 : Nat.Prime 471211668918301561515489208246219513333426679953187468148445645729 := by
  apply Certs.Pratt.certify 471211668918301561515489208246219513333426679953187468148445645729 21 219 [2,2,2,2,2,3,3,11,79,2267,1790539,463840287723948480420768289862982274834648178479273] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,3,3,11,79,2267,1790539,463840287723948480420768289862982274834648178479273]:List ℕ), z=2 ∨ z=3 ∨ z=11 ∨ z=79 ∨ z=2267 ∨ z=1790539 ∨ z=463840287723948480420768289862982274834648178479273 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr11
    · exact Certs.pr79
    · exact p2267
    · exact p1790539
    · exact p463840287723948480420768289862982274834648178479273
  · decide +kernel

theorem p15652605325219818652993083172107461429783643502979960839389487552451781198261880337 : Nat.Prime 15652605325219818652993083172107461429783643502979960839389487552451781198261880337 := by
  apply Certs.Pratt.certify 15652605325219818652993083172107461429783643502979960839389487552451781198261880337 3 274 [2,2,2,2,71,79,48341,432120791096026381,64174511176018260947,130106157326452186912370564274107987] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,71,79,48341,432120791096026381,64174511176018260947,130106157326452186912370564274107987]:List ℕ), z=2 ∨ z=71 ∨ z=79 ∨ z=48341 ∨ z=432120791096026381 ∨ z=64174511176018260947 ∨ z=130106157326452186912370564274107987 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr71
    · exact Certs.pr79
    · exact p48341
    · exact p432120791096026381
    · exact p64174511176018260947
    · exact p130106157326452186912370564274107987
  · decide +kernel

theorem p8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 : Nat.Prime 8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 := by
  apply Certs.Pratt.certify 8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 7 283 [2,2,2,2,3,3,5,5,5,23,5701,3411721,18632456228623,59172164645028610815834244303800378546656478925516031549] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,3,5,5,5,23,5701,3411721,18632456228623,59172164645028610815834244303800378546656478925516031549]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=23 ∨ z=5701 ∨ z=3411721 ∨ z=18632456228623 ∨ z=59172164645028610815834244303800378546656478925516031549 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr23
    · exact p5701
    · exact p3411721
    · exact p18632456228623
    · exact p59172164645028610815834244303800378546656478925516031549
  · decide +kernel

theorem p285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 : Nat.Prime 285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 := by
  apply Certs.Pratt.certify 285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 2 318 [2,2,3,3,3583,11249177,2973952464167943375245794685394763,66189877376416536910469571972801055096366238040551] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,3,3,3583,11249177,2973952464167943375245794685394763,66189877376416536910469571972801055096366238040551]:List ℕ), z=2 ∨ z=3 ∨ z=3583 ∨ z=11249177 ∨ z=2973952464167943375245794685394763 ∨ z=66189877376416536910469571972801055096366238040551 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact p3583
    · exact p11249177
    · exact p2973952464167943375245794685394763
    · exact p66189877376416536910469571972801055096366238040551
  · decide +kernel

theorem p514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 : Nat.Prime 514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 := by
  apply Certs.Pratt.certify 514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 10 368 [2,2,2,2,2,2,3,7,13,79,1303841543,285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,3,7,13,79,1303841543,285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789]:List ℕ), z=2 ∨ z=3 ∨ z=7 ∨ z=13 ∨ z=79 ∨ z=1303841543 ∨ z=285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr7
    · exact Certs.pr13
    · exact Certs.pr79
    · exact p1303841543
    · exact p285624632173230429471446310880260222307530705787496280822671511611429828488343309555877721891789
  · decide +kernel

theorem p39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 : Nat.Prime 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 := by
  apply Certs.Pratt.certify 39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 59 385 [2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,257,641,673,65537,6700417,22253377,1983342450029,18446744069414584321,59105668059197932127,13076104954312123998277] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7,13,17,97,193,241,257,641,673,65537,6700417,22253377,1983342450029,18446744069414584321,59105668059197932127,13076104954312123998277]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=13 ∨ z=17 ∨ z=97 ∨ z=193 ∨ z=241 ∨ z=257 ∨ z=641 ∨ z=673 ∨ z=65537 ∨ z=6700417 ∨ z=22253377 ∨ z=1983342450029 ∨ z=18446744069414584321 ∨ z=59105668059197932127 ∨ z=13076104954312123998277 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr13
    · exact Certs.pr17
    · exact Certs.pr97
    · exact p193
    · exact Certs.pr241
    · exact Certs.pr257
    · exact Certs.pr641
    · exact Certs.pr673
    · exact CutPrimes.p65537
    · exact p6700417
    · exact p22253377
    · exact p1983342450029
    · exact p18446744069414584321
    · exact p59105668059197932127
    · exact p13076104954312123998277
  · decide +kernel

theorem p10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 : Nat.Prime 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 := by
  apply Certs.Pratt.certify 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 59 1000 [2,2,2,2,3,5,5,5,5,11,31,41,101,251,401,601,1801,4001,4051,7001,8101,28001,61681,96001,268501,340801,1074001,2020001,2787601,3775501,22624001,229668251,3173389601,269089806001,1481124532001,4710883168879506001,47970133603445383501,94291866932171243501,5519485418336288303251,8877945148742945001146041439025147034098690503591013177336356694416517527310181938001] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,5,5,5,5,11,31,41,101,251,401,601,1801,4001,4051,7001,8101,28001,61681,96001,268501,340801,1074001,2020001,2787601,3775501,22624001,229668251,3173389601,269089806001,1481124532001,4710883168879506001,47970133603445383501,94291866932171243501,5519485418336288303251,8877945148742945001146041439025147034098690503591013177336356694416517527310181938001]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=11 ∨ z=31 ∨ z=41 ∨ z=101 ∨ z=251 ∨ z=401 ∨ z=601 ∨ z=1801 ∨ z=4001 ∨ z=4051 ∨ z=7001 ∨ z=8101 ∨ z=28001 ∨ z=61681 ∨ z=96001 ∨ z=268501 ∨ z=340801 ∨ z=1074001 ∨ z=2020001 ∨ z=2787601 ∨ z=3775501 ∨ z=22624001 ∨ z=229668251 ∨ z=3173389601 ∨ z=269089806001 ∨ z=1481124532001 ∨ z=4710883168879506001 ∨ z=47970133603445383501 ∨ z=94291866932171243501 ∨ z=5519485418336288303251 ∨ z=8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr11
    · exact Certs.pr31
    · exact Certs.pr41
    · exact Certs.pr101
    · exact Certs.pr251
    · exact p401
    · exact p601
    · exact p1801
    · exact p4001
    · exact p4051
    · exact p7001
    · exact p8101
    · exact p28001
    · exact Certs.pr61681
    · exact p96001
    · exact p268501
    · exact Certs.pr340801
    · exact p1074001
    · exact p2020001
    · exact p2787601
    · exact p3775501
    · exact p22624001
    · exact p229668251
    · exact p3173389601
    · exact p269089806001
    · exact p1481124532001
    · exact p4710883168879506001
    · exact p47970133603445383501
    · exact p94291866932171243501
    · exact p5519485418336288303251
    · exact p8877945148742945001146041439025147034098690503591013177336356694416517527310181938001
  · decide +kernel

theorem p271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 : Nat.Prime 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 := by
  apply Certs.Pratt.certify 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 11 1224 [2,2,2,2,3,3,3,5,7,13,17,19,37,73,103,109,137,241,307,409,433,613,919,953,2143,2857,3061,6529,8161,11119,13669,26317,38737,43691,123931,131071,354689,2582029,4260133,40932193,318194713,1326700741,26159806891,1467129352609,2879347902817,27439122228481,737539985835313,12458723489217613,238495197879143209,75582488424179347083438319,39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,3,3,5,7,13,17,19,37,73,103,109,137,241,307,409,433,613,919,953,2143,2857,3061,6529,8161,11119,13669,26317,38737,43691,123931,131071,354689,2582029,4260133,40932193,318194713,1326700741,26159806891,1467129352609,2879347902817,27439122228481,737539985835313,12458723489217613,238495197879143209,75582488424179347083438319,39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=13 ∨ z=17 ∨ z=19 ∨ z=37 ∨ z=73 ∨ z=103 ∨ z=109 ∨ z=137 ∨ z=241 ∨ z=307 ∨ z=409 ∨ z=433 ∨ z=613 ∨ z=919 ∨ z=953 ∨ z=2143 ∨ z=2857 ∨ z=3061 ∨ z=6529 ∨ z=8161 ∨ z=11119 ∨ z=13669 ∨ z=26317 ∨ z=38737 ∨ z=43691 ∨ z=123931 ∨ z=131071 ∨ z=354689 ∨ z=2582029 ∨ z=4260133 ∨ z=40932193 ∨ z=318194713 ∨ z=1326700741 ∨ z=26159806891 ∨ z=1467129352609 ∨ z=2879347902817 ∨ z=27439122228481 ∨ z=737539985835313 ∨ z=12458723489217613 ∨ z=238495197879143209 ∨ z=75582488424179347083438319 ∨ z=39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr7
    · exact Certs.pr13
    · exact Certs.pr17
    · exact Certs.pr19
    · exact Certs.pr37
    · exact Certs.pr73
    · exact Certs.pr103
    · exact Certs.pr109
    · exact Certs.pr137
    · exact Certs.pr241
    · exact Certs.pr307
    · exact p409
    · exact CutPrimes.p433
    · exact p613
    · exact Certs.pr919
    · exact p953
    · exact p2143
    · exact p2857
    · exact CutPrimes.p3061
    · exact p6529
    · exact p8161
    · exact p11119
    · exact p13669
    · exact p26317
    · exact Certs.pr38737
    · exact p43691
    · exact p123931
    · exact p131071
    · exact Certs.pr354689
    · exact p2582029
    · exact p4260133
    · exact p40932193
    · exact p318194713
    · exact p1326700741
    · exact p26159806891
    · exact p1467129352609
    · exact Certs.pr2879347902817
    · exact p27439122228481
    · exact p737539985835313
    · exact p12458723489217613
    · exact p238495197879143209
    · exact p75582488424179347083438319
    · exact p39411625826240006195144917158397118808622717439663209922866994733025361415592657869325317153624161209612886683422721
  · decide +kernel

theorem p298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 : Nat.Prime 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 := by
  apply Certs.Pratt.certify 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 11 1264 [2,2,2,2,3,5,257,317,2687,504337,994769,202029703,286297736737,1113491139767,381364611866507317969,201487636602438195784363,604462909806215075725313,471211668918301561515489208246219513333426679953187468148445645729,15652605325219818652993083172107461429783643502979960839389487552451781198261880337,514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977] (by decide) (by decide +kernel) (by decide +kernel)
  · intro z hz
    have cover : ∀z∈([2,2,2,2,3,5,257,317,2687,504337,994769,202029703,286297736737,1113491139767,381364611866507317969,201487636602438195784363,604462909806215075725313,471211668918301561515489208246219513333426679953187468148445645729,15652605325219818652993083172107461429783643502979960839389487552451781198261880337,514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977]:List ℕ), z=2 ∨ z=3 ∨ z=5 ∨ z=257 ∨ z=317 ∨ z=2687 ∨ z=504337 ∨ z=994769 ∨ z=202029703 ∨ z=286297736737 ∨ z=1113491139767 ∨ z=381364611866507317969 ∨ z=201487636602438195784363 ∨ z=604462909806215075725313 ∨ z=471211668918301561515489208246219513333426679953187468148445645729 ∨ z=15652605325219818652993083172107461429783643502979960839389487552451781198261880337 ∨ z=514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977 := by decide +kernel
    rcases cover z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Certs.pr2
    · exact Certs.pr3
    · exact Certs.pr5
    · exact Certs.pr257
    · exact CutPrimes.p317
    · exact CutPrimes.p2687
    · exact Certs.pr504337
    · exact Certs.pr994769
    · exact p202029703
    · exact p286297736737
    · exact p1113491139767
    · exact p381364611866507317969
    · exact p201487636602438195784363
    · exact p604462909806215075725313
    · exact p471211668918301561515489208246219513333426679953187468148445645729
    · exact p15652605325219818652993083172107461429783643502979960839389487552451781198261880337
    · exact p514032034228747931945571962470228019101894473686825197910636442532520433593399910044880487939432413264840902977
  · decide +kernel

end IndexPrimes

variable {n a : ℕ} (X : TwoData n a 5 29)
include X

private theorem reject251 (hd : 251∣a) : False := by
  have s0 : Signal n 2 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 := X.seed hd (by decide) (by decide +kernel)
  have s1 : Signal n 10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 348975667 := X.step s0 IndexPrimes.p10084786891164868903044000461741193511166162933699139834764709537603304010587634094053631800618313958847949862753441381884114308571221779233867837717363364521350181435128687986278658451823408133532192171438161388219841827075198840055685217831601941566655243743704980863680404547437764128787958275830001 (by decide) (by decide) (by decide) (by decide +kernel)
  have s2 : Signal n 348975667 3761 := X.step s1 IndexPrimes.p348975667 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (3761:ℕ)≠5) (X.colored_q s2 IndexPrimes.p3761 (by decide) (by decide) (by decide) (by decide))

private theorem reject257 (hd : 257∣a) : False := by
  exact wrong_divisor (K:=2685107860437307121) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reject263 (hd : 263∣a) : False := by
  have s0 : Signal n 2 22625271329336833 := X.seed hd (by decide) (by decide +kernel)
  have s1 : Signal n 22625271329336833 626010495527 := X.step s0 IndexPrimes.p22625271329336833 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (626010495527:ℕ)≠5) (X.colored_q s1 IndexPrimes.p626010495527 (by decide) (by decide) (by decide) (by decide))

private theorem reject269 (hd : 269∣a) : False := by
  exact wrong_divisor (K:=4037153) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reject271 (hd : 271∣a) : False := by
  exact wrong_divisor (K:=4337) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reject277 (hd : 277∣a) : False := by
  exact wrong_divisor (K:=476041121) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reject281 (hd : 281∣a) : False := by
  exact wrong_divisor (K:=205107521) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reject283 (hd : 283∣a) : False := by
  exact wrong_divisor (K:=275814838289) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reject293 (hd : 293∣a) : False := by
  exact wrong_divisor (K:=9377) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reject307 (hd : 307∣a) : False := by
  have s0 : Signal n 2 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 := X.seed hd (by decide) (by decide +kernel)
  have s1 : Signal n 271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 371851 := X.step s0 IndexPrimes.p271885316735384769356658727680242270943326918322953117867239160892148300364190187739939188647406296127245999778557863964265460385413953824390650011473199397924046057596915234543654160672729047666527587516841812571099249442271331736091592514700002286675655982122612746897537776297605027886243351194225273941992181809763903858689210127548363083648789772923832302058926321 (by decide) (by decide) (by decide) (by decide +kernel)
  have s2 : Signal n 371851 7151 := X.step s1 IndexPrimes.p371851 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (7151:ℕ)≠5) (X.colored_q s2 IndexPrimes.p7151 (by decide) (by decide) (by decide) (by decide))

private theorem reject311 (hd : 311∣a) : False := by
  exact wrong_divisor (K:=8778793553) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reject313 (hd : 313∣a) : False := by
  exact wrong_divisor (K:=5009) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reject317 (hd : 317∣a) : False := by
  have s0 : Signal n 2 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 := X.seed hd (by decide) (by decide +kernel)
  have s1 : Signal n 298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 1658432609 := X.step s0 IndexPrimes.p298941067172116242013018161976220287758940207010187982689542519255618338111022526941987575876962436375299334040506692549155088644540540697039864045429610545810091036000379720409386010732467358412022042180253039154747635487923612099809354934065896722533672704656225896959398454303431054821525299629219864483199340021919247501915740909028405274266947692719904265300859395408883937521 (by decide) (by decide) (by decide) (by decide +kernel)
  exact (by decide : (1658432609:ℕ)≠5) (X.colored_q s1 IndexPrimes.p1658432609 (by decide) (by decide) (by decide) (by decide))

private theorem reject331 (hd : 331∣a) : False := by
  exact wrong_divisor (K:=1085681) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reject337 (hd : 337∣a) : False := by
  exact wrong_divisor (K:=5114319759089) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reject347 (hd : 347∣a) : False := by
  exact wrong_divisor (K:=38938258001) X hd (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem reject349 (phase : padicValNat 2 (n.factorization 17)=1) (hd : 349∣a) : False := by
  have s0 : Signal n 2 150769 := X.seed hd (by decide) (by decide +kernel)
  have s1 : Signal n 150769 5 := X.step s0 IndexPrimes.p150769 (by decide) (by decide) (by decide) (by decide +kernel)
  exact X.double_hit (signal5 X phase) s1 (by decide) Certs.pr5 (by decide) (by decide) (by decide)

/-- Uniform exclusion of odd prime indices below 353. -/
theorem no_prime_below353 (phase : padicValNat 2 (n.factorization 17)=1) (p : ℕ) (pp : p.Prime)
    (p2 : p≠2) (pl : p<353) : ¬p∣a := by
  by_cases below : p<251
  · exact no_small_prime X phase p pp p2 below
  have enumeration : ∀j:Fin 353,251≤j.val → j.val.Prime → j.val∈([251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349]:List ℕ) := by decide +kernel
  have inside := enumeration ⟨p,pl⟩ (by change 251≤p; omega) pp
  change p∈([251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349]:List ℕ) at inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact reject251 X
  · exact reject257 X
  · exact reject263 X
  · exact reject269 X
  · exact reject271 X
  · exact reject277 X
  · exact reject281 X
  · exact reject283 X
  · exact reject293 X
  · exact reject307 X
  · exact reject311 X
  · exact reject313 X
  · exact reject317 X
  · exact reject331 X
  · exact reject337 X
  · exact reject347 X
  · exact reject349 X phase

theorem fixed_index_1412 (phase : padicValNat 2 (n.factorization 17)=1) (e5 : n.factorization 5=1)
    (more : ∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ)) : 1412≤a := by
  have lower := exp_five X e5 more
  have am := X.residue
  have tpos : 0<a/4 := by omega
  obtain ⟨p,pp,pdv⟩ := Nat.exists_prime_and_dvd (by omega : a/4≠1)
  have p2 : p≠2 := by rintro rfl; omega
  have pl : p≤a/4 := Nat.le_of_dvd tpos pdv
  have bound : 353≤p := by
    by_contra bad
    apply no_prime_below353 X phase p pp p2 (by omega)
    exact (show a=4*(a/4) by omega) ▸ dvd_mul_of_dvd_right pdv 4
  omega



theorem prime_index_or_498436 (phase : padicValNat 2 (n.factorization 17)=1) (lower : 1412≤a) :
    (a/4).Prime ∨ 498436≤a := by
  by_cases prime : (a/4).Prime
  · exact Or.inl prime
  right
  let p := (a/4).minFac
  have pp : p.Prime := Nat.minFac_prime (by omega : a/4≠1)
  have dv : p∣a/4 := Nat.minFac_dvd _
  have phase2 := X.residue
  have p2 : p≠2 := by rintro h; rw [h] at dv; omega
  have low : 353≤p := by
    by_contra bad
    apply no_prime_below353 X phase p pp p2 (by omega)
    exact (show a=4*(a/4) by omega) ▸ dvd_mul_of_dvd_right dv 4
  have sq : 353^2≤a/4 := (Nat.pow_le_pow_left low 2).trans (Nat.minFac_sq_le_self (by omega) prime)
  omega

omit X in
/-- Direct specialization of the witness clause in the fixed-pair reduction. -/
theorem index_1412_from_original {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (support : ∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (e3 : n.factorization 3=1) (ha : padicValNat 2 n%8=4)
    (phase : padicValNat 2 (n.factorization 17)=1) (e5 : n.factorization 5=1)
    (uniq : ∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5)
    (a5 : ¬5∣padicValNat 2 n)
    (more : ∀c∈({17,29}:Finset ℕ),∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ) ∧
      r%3=1 ∧ n.factorization r=1 ∧ Odd ((r+1).factorization c)) :
    1412≤padicValNat 2 n := by
  obtain ⟨r,rm,out,_,_,_⟩ := more 17 (by decide)
  exact fixed_index_1412
    (⟨perfect,rfl,ha,support,e3,by decide,uniq,fun _ => a5⟩ : TwoData n (padicValNat 2 n) 5 29)
    phase e5 ⟨r,rm,out⟩

#print axioms index_1412_from_original


end OMA.Fresh0510.FixedCutoff
