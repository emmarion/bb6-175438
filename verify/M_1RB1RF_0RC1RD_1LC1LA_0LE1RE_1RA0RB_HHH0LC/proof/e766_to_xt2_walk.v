(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d40_to_r20_jumpc d44_to_e24_end_p1 e101_to_e121_lev e103_to_xv8_ftr
 e110_to_h08_path e12_to_e17_bval e16_to_e16_chk e17_to_f74_low e184_to_e227_upper e229_to_e549_four e239_to_e506_start e259_to_i38_budget
 e26_to_e485_digits e27_to_xv8_fall e30_to_e40_chk e318_to_e675_turn e343_to_e695_law e40_to_e108_tow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e766_lean.
Import lin3e41_tow lin3e108_end lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean lin3e675_drop lin3e9_inv
 lin3e227_upper lin3e9_unit lin3e15_ucls lin3e108_tow lin3e108_l1 lin3e672_budget lin3e594_pass lin3e664_solid.
Local Opaque tollL KR rowIn AP.
Definition slotChild P x H K R :=
 let D:=(tollL P-x)%Z in
 leanRuns K (P-K-1) (Z.to_N (3*D+14)) (Z.to_N (Z.of_N H-4*D-12)) R.
Theorem slot_lean d r u h K R H0 :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> (4096<=H0)%N -> (KR P+tollL P <= Z.of_N H0)%Z -> h<=u -> intact d r u h -> paidSteps d r u h ->
 (AP P<x<tollL P)%Z -> dropAt d x K ->
 walks P (rowIn d r u) [(passGaps d r u h++[H0],None,None)] R
    (afterLean d r u h) (slotChild P x H0 K R).
Proof.
 intros P x V H Bound J Old Pay B Band X G.
 destruct Band as (M & Y & Land). fold P in M. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0:(ue (dcl d)<=4096)%N) by lia.
 pose proof (ascW_lean _ _ P K (P-K-1) X _ G _ (H0) [] None None [] R
    Ok Step S0 Ok Step S0 (proj1 M) ltac:(lia) Cross) as W.
 cbv zeta in W. fold P in L,T. rewrite L,T in W. fold x in W.
 assert (Z0:(0<x)%Z) by (pose proof (two_landings _ (proj1 (proj2 V))) as Pos;fold P in Pos;lia).
 assert (U:UKg P=tollL P) by exact (UKg_C P).
 pose proof (KR_UKg P ltac:(lia)) as Q.
 specialize (W (Z.lt_le_incl _ _ Z0) Land Y H ltac:(lia) ltac:(lia)).
 rewrite <-(KR_KU P ltac:(lia)),U in W.
 unfold afterLean,slotChild,passGaps,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by lia.
 exact W.
Qed.
End lin3e766_lean.

Module lin3xe3_num.
(* the size facts of the second lean contact, P a variable.  Band 8.63 X <= x <= 8.656 X (X = 4^P): the lean contact stands at scale P-1,
   its room 6 LpN P is overrun by o, and o falls in the window of contact level P-3 (depth 2). *)
Import Individual62 lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3e9_unit lin3e35_kap lin3e35_hcr lin3e108_end lin3e227_upper lin3e15_ucls
 lin3e15_cross.
Local Open Scope Z_scope.
Definition overrun (P:nat) (x:Z) : Z := 4*(tollL P-x)+12-Z.of_N (lin3e525_tick.sixGap P).
Lemma six_val P : Z.of_N (lin3e525_tick.sixGap P)=6*Z.of_N (LpN P).
Proof. unfold lin3e525_tick.sixGap. rewrite lin3e0_fastphi.LpF_eq. lia. Qed.
Lemma toll_U P : tollL P=UKg P. Proof. symmetry. exact (UKg_C P). Qed.
Lemma kap_small K : 0<=Z.of_N (lin3e9_inv.kap K)<=3*Z.of_nat K.
Proof. rewrite kap_kapG. pose proof (lin3e35_cst.kapG_le 3 K). lia. Qed.
Section Band.
Variable (P:nat).
Hypothesis Big : (976<=P)%nat.
Local Notation X := (4^Z.of_nat P).
Lemma scales : exists w, X=64*w /\ 1000000*Z.of_nat P<=w /\ 3*Z.of_N (LpN P)+1=256*w /\ 3*Z.of_N (LpN (P-1))+1=64*w /\ 3*Z.of_N (LpN (P-3))+1=4*w.
Proof.
 exists (4^Z.of_nat (P-3)).
 pose proof (pow4_L P) as A. pose proof (pow4_L (P-1)) as B. pose proof (pow4_L (P-3)) as C.
 replace (Z.of_nat (S P)) with (4+Z.of_nat (P-3)) in A by lia. replace (Z.of_nat (S (P-1))) with (3+Z.of_nat (P-3)) in B by lia.
 replace (Z.of_nat (S (P-3))) with (1+Z.of_nat (P-3)) in C by lia. replace (Z.of_nat P) with (3+Z.of_nat (P-3)) at 1 by lia.
 rewrite Z.pow_add_r in A,B,C |- * by lia. change (4^4) with 256 in A. change (4^3) with 64 in B |- *. change (4^1) with 4 in C.
 split;[reflexivity|]. split;[|lia].
 replace (Z.of_nat (P-3)) with (12+Z.of_nat (P-15)) by lia. rewrite Z.pow_add_r by lia. change (4^12) with 16777216.
 pose proof (lin3e38_lvk.p4_lin (P-15) ltac:(lia)). lia.
Qed.
End Band.
End lin3xe3_num.

Module lin3exi_walk.
(* Lean at a slot marker in front of the row's own unit (gap six P, train P, fee, word, saved gap).
   Twin of lin3e766_lean.slot_lean: the big plain gap is replaced by six P with any fee and saved gap behind it.  The room asked is exactly 4 D + 12 <= six P (D = toll - x),
   i.e. overrun <= 0; the drop scale K is a variable. *)
Import lin3e41_tow lin3e108_end lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean lin3e675_drop lin3r_rules
 lin3b2_rle lin3b1_jump lin3e9_inv lin3e227_upper lin3e9_unit lin3e15_ucls lin3e12_place lin3e12_ret lin3e20_zone lin3e108_tow lin3e108_l1
 lin3e672_budget lin3e525_tick lin3e594_pass lin3e664_solid.
Local Opaque tollL KR rowIn AP.
Definition leanRear P (x:Z) K (a b:option N) (R:list run) : list run := lin3e766_lean.slotChild P x (sixGap P) K (runsA P a (runsB P b R)).
Theorem slot_leanU d r u h K a b R :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> 976<=P -> h<=u -> intact d r u h -> paidSteps d r u h ->
 (AP P<x<tollL P)%Z -> (lin3xe3_num.overrun P x<=0)%Z -> dropAt d x K ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],a,b)] R
    (afterLean d r u h) (leanRear P x K a b R).
Proof.
 intros P x V Big J Old Pay B Rm Band X G.
 destruct Band as (M & Y & Land). fold P in M. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0:(ue (dcl d)<=4096)%N) by lia.
 pose proof (lin3xe3_num.six_val P) as Six.
 assert (H:(4096<=sixGap P)%N).
 { destruct (lin3xe3_num.scales P Big) as (w & _ & A & B0 & _). lia. }
 pose proof (ascW_lean _ _ P K (P-K-1) X _ G _ (sixGap P) [] a b [] R
    Ok Step S0 Ok Step S0 (proj1 M) ltac:(lia) Cross) as W.
 cbv zeta in W. fold P in L,T. rewrite L,T in W. fold x in W.
 assert (Z0:(0<x)%Z) by (pose proof (two_landings _ (proj1 (proj2 V))) as Pos;fold P in Pos;lia).
 assert (U:UKg P=tollL P) by exact (UKg_C P).
 unfold lin3xe3_num.overrun in Rm.
 specialize (W (Z.lt_le_incl _ _ Z0) Land Y H ltac:(rewrite U;(clear - P Rm x;lia)) ltac:(rewrite U;(clear - B P x;lia))).
 rewrite <-(KR_KU P ltac:(lia)),U in W.
 unfold afterLean,leanRear,lin3e766_lean.slotChild,passGaps,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by (clear;lia).
 exact W.
Qed.
End lin3exi_walk.

Module lin3xt2_walk.
(* Lean at a slot marker whose slot gap H is any gap with 4096 <= H and KR + toll <= H, with any fee a and word b behind it.
   This one statement serves lin3e766_lean.slot_lean (a = b = None) and the slots of an even root date off the line (C = 0 mod 4: normal gap; C = 2 mod 4: middle fee, then the saved word).
   The drop scale K is a variable. *)
Import lin3e41_tow lin3e108_end lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean lin3e675_drop lin3r_rules
 lin3b2_rle lin3b1_jump lin3e9_inv lin3e227_upper lin3e9_unit lin3e15_ucls lin3e12_place lin3e12_ret lin3e20_zone lin3e108_tow lin3e108_l1
 lin3e672_budget lin3e525_tick lin3e594_pass lin3e664_solid.
Local Opaque tollL KR rowIn AP.
Definition leanRearG P (x:Z) H K (a b:option N) (R:list run) : list run := lin3e766_lean.slotChild P x H K (runsA P a (runsB P b R)).
Theorem slot_leanG d r u h K H0 a b R :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> (4096<=H0)%N -> (KR P+tollL P <= Z.of_N H0)%Z -> h<=u -> intact d r u h -> paidSteps d r u h ->
 (AP P<x<tollL P)%Z -> dropAt d x K ->
 walks P (rowIn d r u) [(passGaps d r u h++[H0],a,b)] R
    (afterLean d r u h) (leanRearG P x H0 K a b R).
Proof.
 intros P x V H Bound J Old Pay B Band X G.
 destruct Band as (M & Y & Land). fold P in M. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0:(ue (dcl d)<=4096)%N) by lia.
 pose proof (ascW_lean _ _ P K (P-K-1) X _ G _ (H0) [] a b [] R
    Ok Step S0 Ok Step S0 (proj1 M) ltac:(lia) Cross) as W.
 cbv zeta in W. fold P in L,T. rewrite L,T in W. fold x in W.
 assert (Z0:(0<x)%Z) by (pose proof (two_landings _ (proj1 (proj2 V))) as Pos;fold P in Pos;lia).
 assert (U:UKg P=tollL P) by exact (UKg_C P).
 pose proof (KR_UKg P ltac:(lia)) as Q.
 specialize (W (Z.lt_le_incl _ _ Z0) Land Y H ltac:(lia) ltac:(lia)).
 rewrite <-(KR_KU P ltac:(lia)),U in W.
 unfold afterLean,leanRearG,lin3e766_lean.slotChild,passGaps,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by lia.
 exact W.
Qed.
End lin3xt2_walk.
