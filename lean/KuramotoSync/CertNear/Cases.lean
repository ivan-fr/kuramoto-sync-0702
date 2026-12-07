import KuramotoSync.CertNear.Params
import KuramotoSync.CertNear.Shard01
import KuramotoSync.CertNear.Shard02
import KuramotoSync.CertNear.Shard03
import KuramotoSync.CertNear.Shard04
import KuramotoSync.CertNear.Shard05
import KuramotoSync.CertNear.Shard06
import KuramotoSync.CertNear.Shard07
import KuramotoSync.CertNear.Shard08
import KuramotoSync.CertNear.Shard09
import KuramotoSync.CertNear.Shard10
import KuramotoSync.CertNear.Shard11
import KuramotoSync.CertNear.Shard12

namespace KuramotoSync.CertNear.Cases

open KuramotoSync.NearChecker
open KuramotoSync.CertNear.Params

private theorem h_m3L : ratToLo np702.m3 = 201861486000 := by decide +kernel
private theorem h_MU  : ratToHi np702.M  = 298049072000 := by decide +kernel
private theorem h_pL0 : ratToLo (np702.h - np702.alpha) = 59749396130 := by decide +kernel
private theorem h_pU0 : ratToHi pi4UpQ = 785400000000 := by decide +kernel
private theorem h_rL0 : ratToLo 0 = 0 := by decide +kernel

def mainTree0 : MainTree := MainTree.split 0 (MainTree.split 1 (KuramotoSync.CertNear.Shard05.tree_0) (KuramotoSync.CertNear.Shard12.tree_1)) (MainTree.split 1 (KuramotoSync.CertNear.Shard01.tree_2) (KuramotoSync.CertNear.Shard06.tree_3))
def stray0Tree0 : StrayTree := StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard08.tree_4) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard03.tree_5) (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard07.tree_6) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard05.tree_7) (StrayTree.splitP (KuramotoSync.CertNear.Shard06.tree_8) (KuramotoSync.CertNear.Shard06.tree_9))) (KuramotoSync.CertNear.Shard01.tree_10)) (KuramotoSync.CertNear.Shard01.tree_11)) (KuramotoSync.CertNear.Shard04.tree_12))) (KuramotoSync.CertNear.Shard01.tree_13))) (KuramotoSync.CertNear.Shard01.tree_14)) (KuramotoSync.CertNear.Shard02.tree_15)) (KuramotoSync.CertNear.Shard12.tree_16))) (KuramotoSync.CertNear.Shard06.tree_17)
def stray1Tree0 : StrayTree := StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard03.tree_18) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard01.tree_19) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard06.tree_20) (StrayTree.splitP (KuramotoSync.CertNear.Shard08.tree_21) (KuramotoSync.CertNear.Shard04.tree_22))) (KuramotoSync.CertNear.Shard11.tree_23)) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (KuramotoSync.CertNear.Shard07.tree_24) (KuramotoSync.CertNear.Shard02.tree_25)) (KuramotoSync.CertNear.Shard05.tree_26)) (KuramotoSync.CertNear.Shard03.tree_27)) (KuramotoSync.CertNear.Shard10.tree_28)) (KuramotoSync.CertNear.Shard10.tree_29))) (KuramotoSync.CertNear.Shard02.tree_30))) (KuramotoSync.CertNear.Shard06.tree_31)) (KuramotoSync.CertNear.Shard01.tree_32)) (KuramotoSync.CertNear.Shard08.tree_33))) (KuramotoSync.CertNear.Shard11.tree_34)

theorem check_main_tree0 :
    checkMainTree np702 cp0 mainTree0 np702.m3 np702.M np702.m3 np702.M np702.m3 np702.M = true :=
  checkMainTree_of_fp eq_fpMain0 h_m3L h_MU h_m3L h_MU h_m3L h_MU (by decide +kernel)
    (checkMainTreeFP_split0_eq (mid := 249955279000) (by decide) (checkMainTreeFP_split1_eq (mid := 249955279000) (by decide) (KuramotoSync.CertNear.Shard05.chk_0) (KuramotoSync.CertNear.Shard12.chk_1)) (checkMainTreeFP_split1_eq (mid := 249955279000) (by decide) (KuramotoSync.CertNear.Shard01.chk_2) (KuramotoSync.CertNear.Shard06.chk_3)))

private theorem h_rTop0_0 : ratToHi cp0.rTop0 = 388498000000 := by decide +kernel
private theorem h_rTop0_1 : ratToHi cp0.rTop1 = 388505000000 := by decide +kernel

theorem check_stray0_tree0 :
    checkStrayTree np702 cp0 (orientParams np702 cp0 false)
      stray0Tree0 (np702.h - np702.alpha) pi4UpQ 0 cp0.rTop0 = true :=
  checkStrayTree_of_fp eq_fpStray0_0 h_pL0 h_pU0 h_rL0 h_rTop0_0 (by decide +kernel)
    (checkStrayTreeFP_splitP_eq (mid := 422574698065) (by decide) (checkStrayTreeFP_splitR_eq (mid := 194249000000) (by decide) (KuramotoSync.CertNear.Shard08.chk_4) (checkStrayTreeFP_splitP_eq (mid := 241162047097) (by decide) (checkStrayTreeFP_splitR_eq (mid := 291373500000) (by decide) (checkStrayTreeFP_splitP_eq (mid := 150455721613) (by decide) (checkStrayTreeFP_splitR_eq (mid := 242811250000) (by decide) (KuramotoSync.CertNear.Shard03.chk_5) (checkStrayTreeFP_splitP_eq (mid := 105102558871) (by decide) (checkStrayTreeFP_splitR_eq (mid := 267092375000) (by decide) (KuramotoSync.CertNear.Shard07.chk_6) (checkStrayTreeFP_splitP_eq (mid := 82425977500) (by decide) (checkStrayTreeFP_splitR_eq (mid := 279232937500) (by decide) (checkStrayTreeFP_splitP_eq (mid := 71087686815) (by decide) (checkStrayTreeFP_splitR_eq (mid := 273162656250) (by decide) (KuramotoSync.CertNear.Shard05.chk_7) (checkStrayTreeFP_splitP_eq (mid := 65418541472) (by decide) (KuramotoSync.CertNear.Shard06.chk_8) (KuramotoSync.CertNear.Shard06.chk_9))) (KuramotoSync.CertNear.Shard01.chk_10)) (KuramotoSync.CertNear.Shard01.chk_11)) (KuramotoSync.CertNear.Shard04.chk_12))) (KuramotoSync.CertNear.Shard01.chk_13))) (KuramotoSync.CertNear.Shard01.chk_14)) (KuramotoSync.CertNear.Shard02.chk_15)) (KuramotoSync.CertNear.Shard12.chk_16))) (KuramotoSync.CertNear.Shard06.chk_17))

theorem check_stray1_tree0 :
    checkStrayTree np702 cp0 (orientParams np702 cp0 true)
      stray1Tree0 (np702.h - np702.alpha) pi4UpQ 0 cp0.rTop1 = true :=
  checkStrayTree_of_fp eq_fpStray0_1 h_pL0 h_pU0 h_rL0 h_rTop0_1 (by decide +kernel)
    (checkStrayTreeFP_splitP_eq (mid := 422574698065) (by decide) (checkStrayTreeFP_splitR_eq (mid := 194252500000) (by decide) (KuramotoSync.CertNear.Shard03.chk_18) (checkStrayTreeFP_splitP_eq (mid := 241162047097) (by decide) (checkStrayTreeFP_splitR_eq (mid := 291378750000) (by decide) (checkStrayTreeFP_splitP_eq (mid := 150455721613) (by decide) (checkStrayTreeFP_splitR_eq (mid := 242815625000) (by decide) (KuramotoSync.CertNear.Shard01.chk_19) (checkStrayTreeFP_splitP_eq (mid := 105102558871) (by decide) (checkStrayTreeFP_splitR_eq (mid := 267097187500) (by decide) (checkStrayTreeFP_splitP_eq (mid := 82425977500) (by decide) (checkStrayTreeFP_splitR_eq (mid := 254956406250) (by decide) (KuramotoSync.CertNear.Shard06.chk_20) (checkStrayTreeFP_splitP_eq (mid := 71087686815) (by decide) (KuramotoSync.CertNear.Shard08.chk_21) (KuramotoSync.CertNear.Shard04.chk_22))) (KuramotoSync.CertNear.Shard11.chk_23)) (checkStrayTreeFP_splitP_eq (mid := 82425977500) (by decide) (checkStrayTreeFP_splitR_eq (mid := 279237968750) (by decide) (checkStrayTreeFP_splitP_eq (mid := 71087686815) (by decide) (checkStrayTreeFP_splitR_eq (mid := 273167578125) (by decide) (checkStrayTreeFP_splitP_eq (mid := 65418541472) (by decide) (KuramotoSync.CertNear.Shard07.chk_24) (KuramotoSync.CertNear.Shard02.chk_25)) (KuramotoSync.CertNear.Shard05.chk_26)) (KuramotoSync.CertNear.Shard03.chk_27)) (KuramotoSync.CertNear.Shard10.chk_28)) (KuramotoSync.CertNear.Shard10.chk_29))) (KuramotoSync.CertNear.Shard02.chk_30))) (KuramotoSync.CertNear.Shard06.chk_31)) (KuramotoSync.CertNear.Shard01.chk_32)) (KuramotoSync.CertNear.Shard08.chk_33))) (KuramotoSync.CertNear.Shard11.chk_34))

def mainTree1 : MainTree := MainTree.split 0 (KuramotoSync.CertNear.Shard04.tree_35) (KuramotoSync.CertNear.Shard02.tree_36)
def stray0Tree1 : StrayTree := StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard02.tree_37) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard10.tree_38) (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard10.tree_39) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (KuramotoSync.CertNear.Shard06.tree_40) (KuramotoSync.CertNear.Shard09.tree_41)) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard07.tree_42) (StrayTree.splitP (KuramotoSync.CertNear.Shard05.tree_43) (KuramotoSync.CertNear.Shard08.tree_44))) (KuramotoSync.CertNear.Shard04.tree_45)) (StrayTree.splitP (KuramotoSync.CertNear.Shard09.tree_46) (KuramotoSync.CertNear.Shard07.tree_47))) (KuramotoSync.CertNear.Shard11.tree_48))) (KuramotoSync.CertNear.Shard08.tree_49))) (KuramotoSync.CertNear.Shard09.tree_50))) (KuramotoSync.CertNear.Shard10.tree_51)) (KuramotoSync.CertNear.Shard09.tree_52)) (KuramotoSync.CertNear.Shard06.tree_53))) (KuramotoSync.CertNear.Shard12.tree_54)
def stray1Tree1 : StrayTree := StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard05.tree_55) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard04.tree_56) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard02.tree_57) (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard03.tree_58) (KuramotoSync.CertNear.Shard03.tree_59)) (KuramotoSync.CertNear.Shard11.tree_60))) (KuramotoSync.CertNear.Shard10.tree_61)) (KuramotoSync.CertNear.Shard02.tree_62)) (KuramotoSync.CertNear.Shard02.tree_63))) (KuramotoSync.CertNear.Shard09.tree_64)) (KuramotoSync.CertNear.Shard05.tree_65)) (KuramotoSync.CertNear.Shard03.tree_66))) (KuramotoSync.CertNear.Shard02.tree_67)

theorem check_main_tree1 :
    checkMainTree np702 cp1 mainTree1 np702.m3 np702.M np702.m3 np702.M np702.m3 np702.M = true :=
  checkMainTree_of_fp eq_fpMain1 h_m3L h_MU h_m3L h_MU h_m3L h_MU (by decide +kernel)
    (checkMainTreeFP_split0_eq (mid := 249955279000) (by decide) (KuramotoSync.CertNear.Shard04.chk_35) (KuramotoSync.CertNear.Shard02.chk_36))

private theorem h_rTop1_0 : ratToHi cp1.rTop0 = 390212000000 := by decide +kernel
private theorem h_rTop1_1 : ratToHi cp1.rTop1 = 390235000000 := by decide +kernel

theorem check_stray0_tree1 :
    checkStrayTree np702 cp1 (orientParams np702 cp1 false)
      stray0Tree1 (np702.h - np702.alpha) pi4UpQ 0 cp1.rTop0 = true :=
  checkStrayTree_of_fp eq_fpStray1_0 h_pL0 h_pU0 h_rL0 h_rTop1_0 (by decide +kernel)
    (checkStrayTreeFP_splitP_eq (mid := 422574698065) (by decide) (checkStrayTreeFP_splitR_eq (mid := 195106000000) (by decide) (KuramotoSync.CertNear.Shard02.chk_37) (checkStrayTreeFP_splitP_eq (mid := 241162047097) (by decide) (checkStrayTreeFP_splitR_eq (mid := 292659000000) (by decide) (checkStrayTreeFP_splitP_eq (mid := 150455721613) (by decide) (checkStrayTreeFP_splitR_eq (mid := 243882500000) (by decide) (KuramotoSync.CertNear.Shard10.chk_38) (checkStrayTreeFP_splitP_eq (mid := 105102558871) (by decide) (checkStrayTreeFP_splitR_eq (mid := 268270750000) (by decide) (KuramotoSync.CertNear.Shard10.chk_39) (checkStrayTreeFP_splitP_eq (mid := 82425977500) (by decide) (checkStrayTreeFP_splitR_eq (mid := 280464875000) (by decide) (checkStrayTreeFP_splitP_eq (mid := 71087686815) (by decide) (KuramotoSync.CertNear.Shard06.chk_40) (KuramotoSync.CertNear.Shard09.chk_41)) (checkStrayTreeFP_splitP_eq (mid := 71087686815) (by decide) (checkStrayTreeFP_splitR_eq (mid := 286561937500) (by decide) (checkStrayTreeFP_splitP_eq (mid := 65418541472) (by decide) (checkStrayTreeFP_splitR_eq (mid := 283513406250) (by decide) (KuramotoSync.CertNear.Shard07.chk_42) (checkStrayTreeFP_splitP_eq (mid := 62583968801) (by decide) (KuramotoSync.CertNear.Shard05.chk_43) (KuramotoSync.CertNear.Shard08.chk_44))) (KuramotoSync.CertNear.Shard04.chk_45)) (checkStrayTreeFP_splitP_eq (mid := 65418541472) (by decide) (KuramotoSync.CertNear.Shard09.chk_46) (KuramotoSync.CertNear.Shard07.chk_47))) (KuramotoSync.CertNear.Shard11.chk_48))) (KuramotoSync.CertNear.Shard08.chk_49))) (KuramotoSync.CertNear.Shard09.chk_50))) (KuramotoSync.CertNear.Shard10.chk_51)) (KuramotoSync.CertNear.Shard09.chk_52)) (KuramotoSync.CertNear.Shard06.chk_53))) (KuramotoSync.CertNear.Shard12.chk_54))

theorem check_stray1_tree1 :
    checkStrayTree np702 cp1 (orientParams np702 cp1 true)
      stray1Tree1 (np702.h - np702.alpha) pi4UpQ 0 cp1.rTop1 = true :=
  checkStrayTree_of_fp eq_fpStray1_1 h_pL0 h_pU0 h_rL0 h_rTop1_1 (by decide +kernel)
    (checkStrayTreeFP_splitP_eq (mid := 422574698065) (by decide) (checkStrayTreeFP_splitR_eq (mid := 195117500000) (by decide) (KuramotoSync.CertNear.Shard05.chk_55) (checkStrayTreeFP_splitP_eq (mid := 241162047097) (by decide) (checkStrayTreeFP_splitR_eq (mid := 292676250000) (by decide) (checkStrayTreeFP_splitP_eq (mid := 150455721613) (by decide) (checkStrayTreeFP_splitR_eq (mid := 243896875000) (by decide) (KuramotoSync.CertNear.Shard04.chk_56) (checkStrayTreeFP_splitP_eq (mid := 105102558871) (by decide) (checkStrayTreeFP_splitR_eq (mid := 268286562500) (by decide) (checkStrayTreeFP_splitP_eq (mid := 82425977500) (by decide) (checkStrayTreeFP_splitR_eq (mid := 256091718750) (by decide) (KuramotoSync.CertNear.Shard02.chk_57) (checkStrayTreeFP_splitP_eq (mid := 71087686815) (by decide) (checkStrayTreeFP_splitR_eq (mid := 262189140625) (by decide) (KuramotoSync.CertNear.Shard03.chk_58) (KuramotoSync.CertNear.Shard03.chk_59)) (KuramotoSync.CertNear.Shard11.chk_60))) (KuramotoSync.CertNear.Shard10.chk_61)) (KuramotoSync.CertNear.Shard02.chk_62)) (KuramotoSync.CertNear.Shard02.chk_63))) (KuramotoSync.CertNear.Shard09.chk_64)) (KuramotoSync.CertNear.Shard05.chk_65)) (KuramotoSync.CertNear.Shard03.chk_66))) (KuramotoSync.CertNear.Shard02.chk_67))

def mainTree2 : MainTree := KuramotoSync.CertNear.Shard03.tree_68
def stray0Tree2 : StrayTree := StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard10.tree_69) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard10.tree_70) (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard04.tree_71) (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard08.tree_72) (StrayTree.splitP (KuramotoSync.CertNear.Shard12.tree_73) (KuramotoSync.CertNear.Shard03.tree_74))) (KuramotoSync.CertNear.Shard12.tree_75))) (KuramotoSync.CertNear.Shard01.tree_76))) (KuramotoSync.CertNear.Shard12.tree_77)) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard11.tree_78) (StrayTree.splitP (KuramotoSync.CertNear.Shard05.tree_79) (KuramotoSync.CertNear.Shard02.tree_80))) (KuramotoSync.CertNear.Shard04.tree_81)) (KuramotoSync.CertNear.Shard01.tree_82)) (KuramotoSync.CertNear.Shard10.tree_83)) (KuramotoSync.CertNear.Shard02.tree_84)) (KuramotoSync.CertNear.Shard07.tree_85)) (KuramotoSync.CertNear.Shard05.tree_86)) (KuramotoSync.CertNear.Shard08.tree_87)) (KuramotoSync.CertNear.Shard06.tree_88)) (KuramotoSync.CertNear.Shard02.tree_89))) (KuramotoSync.CertNear.Shard10.tree_90))) (KuramotoSync.CertNear.Shard06.tree_91)
def stray1Tree2 : StrayTree := StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard06.tree_92) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard09.tree_93) (KuramotoSync.CertNear.Shard01.tree_94)) (KuramotoSync.CertNear.Shard02.tree_95)) (KuramotoSync.CertNear.Shard10.tree_96)) (KuramotoSync.CertNear.Shard08.tree_97))) (KuramotoSync.CertNear.Shard08.tree_98)

theorem check_main_tree2 :
    checkMainTree np702 cp2 mainTree2 np702.m3 np702.M np702.m3 np702.M np702.m3 np702.M = true :=
  checkMainTree_of_fp eq_fpMain2 h_m3L h_MU h_m3L h_MU h_m3L h_MU (by decide +kernel)
    (KuramotoSync.CertNear.Shard03.chk_68)

private theorem h_rTop2_0 : ratToHi cp2.rTop0 = 384111000000 := by decide +kernel
private theorem h_rTop2_1 : ratToHi cp2.rTop1 = 384156000000 := by decide +kernel

theorem check_stray0_tree2 :
    checkStrayTree np702 cp2 (orientParams np702 cp2 false)
      stray0Tree2 (np702.h - np702.alpha) pi4UpQ 0 cp2.rTop0 = true :=
  checkStrayTree_of_fp eq_fpStray2_0 h_pL0 h_pU0 h_rL0 h_rTop2_0 (by decide +kernel)
    (checkStrayTreeFP_splitP_eq (mid := 422574698065) (by decide) (checkStrayTreeFP_splitR_eq (mid := 192055500000) (by decide) (KuramotoSync.CertNear.Shard10.chk_69) (checkStrayTreeFP_splitP_eq (mid := 241162047097) (by decide) (checkStrayTreeFP_splitR_eq (mid := 288083250000) (by decide) (checkStrayTreeFP_splitP_eq (mid := 150455721613) (by decide) (checkStrayTreeFP_splitR_eq (mid := 240069375000) (by decide) (KuramotoSync.CertNear.Shard10.chk_70) (checkStrayTreeFP_splitP_eq (mid := 105102558871) (by decide) (checkStrayTreeFP_splitR_eq (mid := 264076312500) (by decide) (KuramotoSync.CertNear.Shard04.chk_71) (checkStrayTreeFP_splitP_eq (mid := 82425977500) (by decide) (checkStrayTreeFP_splitR_eq (mid := 276079781250) (by decide) (KuramotoSync.CertNear.Shard08.chk_72) (checkStrayTreeFP_splitP_eq (mid := 71087686815) (by decide) (KuramotoSync.CertNear.Shard12.chk_73) (KuramotoSync.CertNear.Shard03.chk_74))) (KuramotoSync.CertNear.Shard12.chk_75))) (KuramotoSync.CertNear.Shard01.chk_76))) (KuramotoSync.CertNear.Shard12.chk_77)) (checkStrayTreeFP_splitP_eq (mid := 150455721613) (by decide) (checkStrayTreeFP_splitR_eq (mid := 336097125000) (by decide) (checkStrayTreeFP_splitP_eq (mid := 105102558871) (by decide) (checkStrayTreeFP_splitR_eq (mid := 312090187500) (by decide) (checkStrayTreeFP_splitP_eq (mid := 82425977500) (by decide) (checkStrayTreeFP_splitR_eq (mid := 300086718750) (by decide) (checkStrayTreeFP_splitP_eq (mid := 71087686815) (by decide) (checkStrayTreeFP_splitR_eq (mid := 294084984375) (by decide) (checkStrayTreeFP_splitP_eq (mid := 65418541472) (by decide) (checkStrayTreeFP_splitR_eq (mid := 291084117187) (by decide) (KuramotoSync.CertNear.Shard11.chk_78) (checkStrayTreeFP_splitP_eq (mid := 62583968801) (by decide) (KuramotoSync.CertNear.Shard05.chk_79) (KuramotoSync.CertNear.Shard02.chk_80))) (KuramotoSync.CertNear.Shard04.chk_81)) (KuramotoSync.CertNear.Shard01.chk_82)) (KuramotoSync.CertNear.Shard10.chk_83)) (KuramotoSync.CertNear.Shard02.chk_84)) (KuramotoSync.CertNear.Shard07.chk_85)) (KuramotoSync.CertNear.Shard05.chk_86)) (KuramotoSync.CertNear.Shard08.chk_87)) (KuramotoSync.CertNear.Shard06.chk_88)) (KuramotoSync.CertNear.Shard02.chk_89))) (KuramotoSync.CertNear.Shard10.chk_90))) (KuramotoSync.CertNear.Shard06.chk_91))

theorem check_stray1_tree2 :
    checkStrayTree np702 cp2 (orientParams np702 cp2 true)
      stray1Tree2 (np702.h - np702.alpha) pi4UpQ 0 cp2.rTop1 = true :=
  checkStrayTree_of_fp eq_fpStray2_1 h_pL0 h_pU0 h_rL0 h_rTop2_1 (by decide +kernel)
    (checkStrayTreeFP_splitP_eq (mid := 422574698065) (by decide) (checkStrayTreeFP_splitR_eq (mid := 192078000000) (by decide) (KuramotoSync.CertNear.Shard06.chk_92) (checkStrayTreeFP_splitP_eq (mid := 241162047097) (by decide) (checkStrayTreeFP_splitR_eq (mid := 288117000000) (by decide) (checkStrayTreeFP_splitP_eq (mid := 150455721613) (by decide) (checkStrayTreeFP_splitR_eq (mid := 240097500000) (by decide) (KuramotoSync.CertNear.Shard09.chk_93) (KuramotoSync.CertNear.Shard01.chk_94)) (KuramotoSync.CertNear.Shard02.chk_95)) (KuramotoSync.CertNear.Shard10.chk_96)) (KuramotoSync.CertNear.Shard08.chk_97))) (KuramotoSync.CertNear.Shard08.chk_98))

def mainTree3 : MainTree := KuramotoSync.CertNear.Shard07.tree_99
def stray0Tree3 : StrayTree := StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard01.tree_100) (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard09.tree_101) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard11.tree_102) (KuramotoSync.CertNear.Shard11.tree_103)) (KuramotoSync.CertNear.Shard12.tree_104)) (StrayTree.splitP (KuramotoSync.CertNear.Shard10.tree_105) (KuramotoSync.CertNear.Shard05.tree_106))) (KuramotoSync.CertNear.Shard08.tree_107)) (KuramotoSync.CertNear.Shard02.tree_108)) (KuramotoSync.CertNear.Shard09.tree_109)) (KuramotoSync.CertNear.Shard05.tree_110)) (KuramotoSync.CertNear.Shard04.tree_111))) (KuramotoSync.CertNear.Shard11.tree_112))) (KuramotoSync.CertNear.Shard12.tree_113)
def stray1Tree3 : StrayTree := StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard05.tree_114) (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (StrayTree.splitP (StrayTree.splitR (KuramotoSync.CertNear.Shard12.tree_115) (KuramotoSync.CertNear.Shard12.tree_116)) (KuramotoSync.CertNear.Shard07.tree_117)) (KuramotoSync.CertNear.Shard05.tree_118)) (KuramotoSync.CertNear.Shard11.tree_119)) (KuramotoSync.CertNear.Shard06.tree_120)) (KuramotoSync.CertNear.Shard11.tree_121))) (KuramotoSync.CertNear.Shard01.tree_122)

theorem check_main_tree3 :
    checkMainTree np702 cp3 mainTree3 np702.m3 np702.M np702.m3 np702.M np702.m3 np702.M = true :=
  checkMainTree_of_fp eq_fpMain3 h_m3L h_MU h_m3L h_MU h_m3L h_MU (by decide +kernel)
    (KuramotoSync.CertNear.Shard07.chk_99)

private theorem h_rTop3_0 : ratToHi cp3.rTop0 = 379785000000 := by decide +kernel
private theorem h_rTop3_1 : ratToHi cp3.rTop1 = 379551000000 := by decide +kernel

theorem check_stray0_tree3 :
    checkStrayTree np702 cp3 (orientParams np702 cp3 false)
      stray0Tree3 (np702.h - np702.alpha) pi4UpQ 0 cp3.rTop0 = true :=
  checkStrayTree_of_fp eq_fpStray3_0 h_pL0 h_pU0 h_rL0 h_rTop3_0 (by decide +kernel)
    (checkStrayTreeFP_splitP_eq (mid := 422574698065) (by decide) (checkStrayTreeFP_splitR_eq (mid := 189892500000) (by decide) (KuramotoSync.CertNear.Shard01.chk_100) (checkStrayTreeFP_splitP_eq (mid := 241162047097) (by decide) (checkStrayTreeFP_splitR_eq (mid := 284838750000) (by decide) (KuramotoSync.CertNear.Shard09.chk_101) (checkStrayTreeFP_splitP_eq (mid := 150455721613) (by decide) (checkStrayTreeFP_splitR_eq (mid := 332311875000) (by decide) (checkStrayTreeFP_splitP_eq (mid := 105102558871) (by decide) (checkStrayTreeFP_splitR_eq (mid := 308575312500) (by decide) (checkStrayTreeFP_splitP_eq (mid := 82425977500) (by decide) (checkStrayTreeFP_splitR_eq (mid := 296707031250) (by decide) (checkStrayTreeFP_splitP_eq (mid := 71087686815) (by decide) (checkStrayTreeFP_splitR_eq (mid := 290772890625) (by decide) (KuramotoSync.CertNear.Shard11.chk_102) (KuramotoSync.CertNear.Shard11.chk_103)) (KuramotoSync.CertNear.Shard12.chk_104)) (checkStrayTreeFP_splitP_eq (mid := 71087686815) (by decide) (KuramotoSync.CertNear.Shard10.chk_105) (KuramotoSync.CertNear.Shard05.chk_106))) (KuramotoSync.CertNear.Shard08.chk_107)) (KuramotoSync.CertNear.Shard02.chk_108)) (KuramotoSync.CertNear.Shard09.chk_109)) (KuramotoSync.CertNear.Shard05.chk_110)) (KuramotoSync.CertNear.Shard04.chk_111))) (KuramotoSync.CertNear.Shard11.chk_112))) (KuramotoSync.CertNear.Shard12.chk_113))

theorem check_stray1_tree3 :
    checkStrayTree np702 cp3 (orientParams np702 cp3 true)
      stray1Tree3 (np702.h - np702.alpha) pi4UpQ 0 cp3.rTop1 = true :=
  checkStrayTree_of_fp eq_fpStray3_1 h_pL0 h_pU0 h_rL0 h_rTop3_1 (by decide +kernel)
    (checkStrayTreeFP_splitP_eq (mid := 422574698065) (by decide) (checkStrayTreeFP_splitR_eq (mid := 189775500000) (by decide) (KuramotoSync.CertNear.Shard05.chk_114) (checkStrayTreeFP_splitP_eq (mid := 241162047097) (by decide) (checkStrayTreeFP_splitR_eq (mid := 284663250000) (by decide) (checkStrayTreeFP_splitP_eq (mid := 150455721613) (by decide) (checkStrayTreeFP_splitR_eq (mid := 237219375000) (by decide) (checkStrayTreeFP_splitP_eq (mid := 105102558871) (by decide) (checkStrayTreeFP_splitR_eq (mid := 213497437500) (by decide) (KuramotoSync.CertNear.Shard12.chk_115) (KuramotoSync.CertNear.Shard12.chk_116)) (KuramotoSync.CertNear.Shard07.chk_117)) (KuramotoSync.CertNear.Shard05.chk_118)) (KuramotoSync.CertNear.Shard11.chk_119)) (KuramotoSync.CertNear.Shard06.chk_120)) (KuramotoSync.CertNear.Shard11.chk_121))) (KuramotoSync.CertNear.Shard01.chk_122))

end KuramotoSync.CertNear.Cases
