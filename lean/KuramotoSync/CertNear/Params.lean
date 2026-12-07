import KuramotoSync.NearChecker

namespace KuramotoSync.CertNear.Params

open KuramotoSync.NearChecker

def np702 : NearParams where
  mu := (351 / 500 : Rat)
  Delta := (1 / 1000000 : Rat)
  h := (3 / 50 : Rat)
  k := (7 / 5 : Rat)
  dSplit := (1 / 25 : Rat)
  Sstar := (250001 / 1000000000000 : Rat)
  beta := (436119 / 25000000000 : Rat)
  Phi := (157003 / 2500000000000 : Rat)
  alpha := (25060387 / 100000000000 : Rat)
  Ostar := (99057 / 10000000000 : Rat)
  h2Cap := (13423 / 20000 : Rat)
  m0 := (3485929 / 100000000 : Rat)
  m3 := (100930743 / 500000000 : Rat)
  M := (18628067 / 62500000 : Rat)
  epsOpp := (43662582480919 / 1562500000000000000 : Rat)
  eps4Cut := (6711627327549 / 195312500000000000 : Rat)
  etaTorq := (189551 / 500000000 : Rat)
  q := (701603453 / 1000000000 : Rat)

set_option maxHeartbeats 20000000 in
theorem check_near_scalars : checkNearScalars np702 = true := by decide +kernel

def cp0 : CaseParams where
  a := (9799 / 10001 : Rat)
  b := (10199 / 10001 : Rat)
  dLo := (0 : Rat)
  dHi := (1 / 25 : Rat)
  gB := (17 / 250 : Rat)
  tau := (1 / 3000 : Rat)
  gam := (1 / 312500 : Rat)
  dCoeff := (1 / 100000000000 : Rat)
  Meven := (139 / 500 : Rat)
  Modd := (271 / 1000 : Rat)
  SadjC := (131 / 250 : Rat)
  Rw := (233479 / 5000 : Rat)
  Cmin := (17 : Rat)
  rTop0 := (194249 / 500000 : Rat)
  rTop1 := (77701 / 200000 : Rat)

set_option maxHeartbeats 20000000 in
theorem check_case0_scalars : checkCaseScalars np702 cp0 = true := by decide +kernel

def fpMain0 : MainFP where
  m3L := 201861486000
  MU := 298049072000
  betaU := 17444760
  muL := 702000000000
  epsU := 27944053
  eps4U := 34363532
  dLoL := 0
  dHiU := 40000000000
  MevenL := 278000000000
  ModdL := 271000000000
  SadjL := 524000000000
  AeU := 13369274253610
  AoU := 13683282300811
  LL := 3862827506144
  k16U := 31360000000000
  tauU := 333333334

set_option maxHeartbeats 4000000 in
theorem eq_fpMain0 : mkMainFP np702 cp0 = fpMain0 := by decide +kernel

def fpStray0_0 : StrayFP where
  sameAB := false
  afU := 979802019799
  bfU := 1019798020198
  af2L := 960011998000
  af2U := 960011998001
  bf2L := 1039988001999
  bf2U := 1039988002000
  diff2U := 79976004000
  baU := 1040820491887
  k0fU := 1372820864791
  k1fU := 1428860087765
  MfU := 278000000000
  MotU := 271379102000
  SfHiU := 520000000000
  SoHiU := 500000000000
  etaU := 379102000
  qL := 701603453000
  qU := 701603453000
  alphaU := 250603870
  SadjMaxU := 346396547000
  m3L := 201861486000
  muL := 702000000000
  epsU := 27944053
  CminU := 17000000000000
  gamU := 3200000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray0_0 : mkStrayFP np702 cp0 (orientParams np702 cp0 false) = fpStray0_0 := by decide +kernel

def fpStray0_1 : StrayFP where
  sameAB := false
  afU := 1019798020198
  bfU := 979802019799
  af2L := 1039988001999
  af2U := 1039988002000
  bf2L := 960011998000
  bf2U := 960011998001
  diff2U := 79976004000
  baU := 960780468674
  k0fU := 1428860087765
  k1fU := 1372820864791
  MfU := 271000000000
  MotU := 278379102000
  SfHiU := 500000000000
  SoHiU := 520000000000
  etaU := 379102000
  qL := 701603453000
  qU := 701603453000
  alphaU := 250603870
  SadjMaxU := 346396547000
  m3L := 201861486000
  muL := 702000000000
  epsU := 27944053
  CminU := 17000000000000
  gamU := 3200000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray0_1 : mkStrayFP np702 cp0 (orientParams np702 cp0 true) = fpStray0_1 := by decide +kernel

def cp1 : CaseParams where
  a := (967 / 1013 : Rat)
  b := (1057 / 1013 : Rat)
  dLo := (1 / 25 : Rat)
  dHi := (2 / 25 : Rat)
  gB := (17 / 250 : Rat)
  tau := (1 / 3000 : Rat)
  gam := (3 / 1000000 : Rat)
  dCoeff := (1 / 100000000000 : Rat)
  Meven := (287 / 1000 : Rat)
  Modd := (33 / 125 : Rat)
  SadjC := (131 / 250 : Rat)
  Rw := (128337 / 2000 : Rat)
  Cmin := (16 : Rat)
  rTop0 := (97553 / 250000 : Rat)
  rTop1 := (78047 / 200000 : Rat)

set_option maxHeartbeats 20000000 in
theorem check_case1_scalars : checkCaseScalars np702 cp1 = true := by decide +kernel

def fpMain1 : MainFP where
  m3L := 201861486000
  MU := 298049072000
  betaU := 17444760
  muL := 702000000000
  epsU := 27944053
  eps4U := 34363532
  dLoL := 40000000000
  dHiU := 80000000000
  MevenL := 287000000000
  ModdL := 264000000000
  SadjL := 524000000000
  AeU := 13200435068638
  AoU := 13901817773496
  LL := 3862827506144
  k16U := 31360000000000
  tauU := 333333334

set_option maxHeartbeats 4000000 in
theorem eq_fpMain1 : mkMainFP np702 cp1 = fpMain1 := by decide +kernel

def fpStray1_0 : StrayFP where
  sameAB := false
  afU := 954590325766
  bfU := 1043435340573
  af2L := 911242690044
  af2U := 911242690045
  bf2L := 1088757309955
  bf2U := 1088757309956
  diff2U := 177514619912
  baU := 1093071354706
  k0fU := 1341721854305
  k1fU := 1466597724923
  MfU := 287000000000
  MotU := 264379102000
  SfHiU := 540000000000
  SoHiU := 480000000000
  etaU := 379102000
  qL := 701603453000
  qU := 701603453000
  alphaU := 250603870
  SadjMaxU := 346396547000
  m3L := 201861486000
  muL := 702000000000
  epsU := 27944053
  CminU := 16000000000000
  gamU := 3000000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray1_0 : mkStrayFP np702 cp1 (orientParams np702 cp1 false) = fpStray1_0 := by decide +kernel

def fpStray1_1 : StrayFP where
  sameAB := false
  afU := 1043435340573
  bfU := 954590325766
  af2L := 1088757309955
  af2U := 1088757309956
  bf2L := 911242690044
  bf2U := 911242690045
  diff2U := 177514619912
  baU := 914853358562
  k0fU := 1466597724923
  k1fU := 1341721854305
  MfU := 264000000000
  MotU := 287379102000
  SfHiU := 480000000000
  SoHiU := 540000000000
  etaU := 379102000
  qL := 701603453000
  qU := 701603453000
  alphaU := 250603870
  SadjMaxU := 346396547000
  m3L := 201861486000
  muL := 702000000000
  epsU := 27944053
  CminU := 16000000000000
  gamU := 3000000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray1_1 : mkStrayFP np702 cp1 (orientParams np702 cp1 true) = fpStray1_1 := by decide +kernel

def cp2 : CaseParams where
  a := (727 / 785 : Rat)
  b := (839 / 785 : Rat)
  dLo := (2 / 25 : Rat)
  dHi := (13 / 100 : Rat)
  gB := (17 / 250 : Rat)
  tau := (1 / 3000 : Rat)
  gam := (1 / 400000 : Rat)
  dCoeff := (1 / 100000000000 : Rat)
  Meven := (293 / 1000 : Rat)
  Modd := (31 / 125 : Rat)
  SadjC := (517 / 1000 : Rat)
  Rw := (807093 / 10000 : Rat)
  Cmin := (16 : Rat)
  rTop0 := (384111 / 1000000 : Rat)
  rTop1 := (96039 / 250000 : Rat)

set_option maxHeartbeats 20000000 in
theorem check_case2_scalars : checkCaseScalars np702 cp2 = true := by decide +kernel

def fpMain2 : MainFP where
  m3L := 201861486000
  MU := 298049072000
  betaU := 17444760
  muL := 702000000000
  epsU := 27944053
  eps4U := 34363532
  dLoL := 80000000000
  dHiU := 130000000000
  MevenL := 293000000000
  ModdL := 248000000000
  SadjL := 517000000000
  AeU := 13031637925279
  AoU := 14170424707065
  LL := 3862827506144
  k16U := 31360000000000
  tauU := 333333334

set_option maxHeartbeats 4000000 in
theorem eq_fpMain2 : mkMainFP np702 cp2 = fpMain2 := by decide +kernel

def fpStray2_0 : StrayFP where
  sameAB := false
  afU := 926114649682
  bfU := 1068789808918
  af2L := 857688344354
  af2U := 857688344355
  bf2L := 1142311655645
  bf2U := 1142311655646
  diff2U := 284623311291
  baU := 1154057771665
  k0fU := 1309892729440
  k1fU := 1511691884457
  MfU := 293000000000
  MotU := 248379102000
  SfHiU := 565000000000
  SoHiU := 460000000000
  etaU := 379102000
  qL := 701603453000
  qU := 701603453000
  alphaU := 250603870
  SadjMaxU := 332396547000
  m3L := 201861486000
  muL := 702000000000
  epsU := 27944053
  CminU := 16000000000000
  gamU := 2500000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray2_0 : mkStrayFP np702 cp2 (orientParams np702 cp2 false) = fpStray2_0 := by decide +kernel

def fpStray2_1 : StrayFP where
  sameAB := false
  afU := 1068789808918
  bfU := 926114649682
  af2L := 1142311655645
  af2U := 1142311655646
  bf2L := 857688344354
  bf2U := 857688344355
  diff2U := 284623311291
  baU := 866507747319
  k0fU := 1511691884457
  k1fU := 1309892729440
  MfU := 248000000000
  MotU := 293379102000
  SfHiU := 460000000000
  SoHiU := 565000000000
  etaU := 379102000
  qL := 701603453000
  qU := 701603453000
  alphaU := 250603870
  SadjMaxU := 332396547000
  m3L := 201861486000
  muL := 702000000000
  epsU := 27944053
  CminU := 16000000000000
  gamU := 2500000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray2_1 : mkStrayFP np702 cp2 (orientParams np702 cp2 true) = fpStray2_1 := by decide +kernel

def cp3 : CaseParams where
  a := (287 / 325 : Rat)
  b := (359 / 325 : Rat)
  dLo := (13 / 100 : Rat)
  dHi := (1 : Rat)
  gB := (11 / 125 : Rat)
  tau := (1 / 3000 : Rat)
  gam := (3 / 1250000 : Rat)
  dCoeff := (1 / 100000000000 : Rat)
  Meven := (18628067 / 62500000 : Rat)
  Modd := (47 / 200 : Rat)
  SadjC := (129 / 250 : Rat)
  Rw := (51789 / 500 : Rat)
  Cmin := (16 : Rat)
  rTop0 := (75957 / 200000 : Rat)
  rTop1 := (379551 / 1000000 : Rat)

set_option maxHeartbeats 20000000 in
theorem check_case3_scalars : checkCaseScalars np702 cp3 = true := by decide +kernel

def fpMain3 : MainFP where
  m3L := 201861486000
  MU := 298049072000
  betaU := 17444760
  muL := 702000000000
  epsU := 27944053
  eps4U := 34363532
  dLoL := 130000000000
  dHiU := 1000000000000
  MevenL := 298049072000
  ModdL := 235000000000
  SadjL := 516000000000
  AeU := 12812653533105
  AoU := 14626769779893
  LL := 3842827506144
  k16U := 31360000000000
  tauU := 333333334

set_option maxHeartbeats 4000000 in
theorem eq_fpMain3 : mkMainFP np702 cp3 = fpMain3 := by decide +kernel

def fpStray3_0 : StrayFP where
  sameAB := false
  afU := 883076923077
  bfU := 1104615384616
  af2L := 779824852071
  af2U := 779824852072
  bf2L := 1220175147928
  bf2U := 1220175147929
  diff2U := 440350295858
  baU := 1250871080140
  k0fU := 1267409470753
  k1fU := 1585365853659
  MfU := 298049072000
  MotU := 235379102000
  SfHiU := 596098144000
  SoHiU := 435000000000
  etaU := 379102000
  qL := 701603453000
  qU := 701603453000
  alphaU := 250603870
  SadjMaxU := 330396547000
  m3L := 201861486000
  muL := 702000000000
  epsU := 27944053
  CminU := 16000000000000
  gamU := 2400000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray3_0 : mkStrayFP np702 cp3 (orientParams np702 cp3 false) = fpStray3_0 := by decide +kernel

def fpStray3_1 : StrayFP where
  sameAB := false
  afU := 1104615384616
  bfU := 883076923077
  af2L := 1220175147928
  af2U := 1220175147929
  bf2L := 779824852071
  bf2U := 779824852072
  diff2U := 440350295858
  baU := 799442896936
  k0fU := 1585365853659
  k1fU := 1267409470753
  MfU := 235000000000
  MotU := 298049072000
  SfHiU := 435000000000
  SoHiU := 596098144000
  etaU := 379102000
  qL := 701603453000
  qU := 701603453000
  alphaU := 250603870
  SadjMaxU := 330396547000
  m3L := 201861486000
  muL := 702000000000
  epsU := 27944053
  CminU := 16000000000000
  gamU := 2400000

set_option maxHeartbeats 4000000 in
theorem eq_fpStray3_1 : mkStrayFP np702 cp3 (orientParams np702 cp3 true) = fpStray3_1 := by decide +kernel

end KuramotoSync.CertNear.Params
