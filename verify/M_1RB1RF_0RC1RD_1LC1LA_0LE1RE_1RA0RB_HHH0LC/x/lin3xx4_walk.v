(* lin3xx4_walk (lin3xx4, 2026-12-25): lin3ya8_z_xt2_even.even_walk (the missing root at an EVEN date) for every contact AP < x with x + 8 L_f <= toll and 867 X <= 100 x
   (there: x <= 10.66 X), f any floor (lin3xx3_fit.floorOK).  band_numsM: lin3xt2_even.band_nums without the upper contact bound.  Copied; only the bound changed. *)
From L3 Require lin3xx3_fit lin3xx4_read lin3e42_fast lin3e38_sz lin3e38_lvl lin3x05_one lin3e669_origin lin3e504_class lin3e695_drop lin3e695_base lin3e9_inv lin3e108_end lin3b1_jump lin3e111_marg lin3e288_reserve.
From L3 Require lin3xs6_z_e727_six lin3w23_marker lin3e83_law lin3xt2_walk lin3xt2_root lin3xt2_read lin3ya8_z_xt2_read lin3xt2_layers lin3xt2_prod lin3ya8_z_xt2_prod lin3xs4_parts lin3v13_scan lin3xs6_z_v13_scan lin3i09_trail lin3i03_meter lin3xs6_z_h97_link lin3f27_link lin3x05_guard lin3xe3_root lin3e735_fee lin3e93_sweep lin3e716_rear lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e257_measured lin3e259_index lin3xs6_z_f10_guard.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3xt2_even.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3xt2_walk.leanRearG lin3e786_switch.secondOut lin3e716_rear.fall upperP lin3e735_fee.middleFee lin3e288_reserve.save.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation contact := lin3x05_guard.contact.
Local Notation slots := lin3e720_land.slots.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Opaque lin3e735_fee.middleFee tollL.
Local Transparent lin3e716_rear.fall.
Local Opaque lin3e716_rear.fall.
Local Notation evenR := lin3xt2_even.evenR.
Local Notation evenFront := lin3xt2_even.evenFront.
Local Notation leanB := lin3xt2_even.leanB.
Local Notation slot_even := lin3xt2_even.slot_even.
Local Transparent tollL.
Local Transparent lin3e716_rear.fall.
Lemma band_numsM k : 7<=k -> rootDate k mod 2=0 -> lin3xt2_root.missE k -> let P:=upperP k in let x:=contact k in let K:=lin3e716_rear.fall (low k) x in
 976<=P /\ (3*tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z /\ 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z /\ (4^Z.of_nat P<=KR P)%Z.
Proof.
 intros K7 Ev Pr P x K. pose proof (root_date k K7) as F. pose proof (lin3xe3_root.big_up k K7) as Big. split;[exact Big|].
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_sz.RegSz P) in Rg.
 pose proof (lin3e38_sz.KR_R _ Rg) as K1. pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg) as L1. pose proof (lin3e38_sz.A_big _ Rg) as A1. pose proof (lin3e38_sz.AP_R _ Rg) as A2.
 pose proof (lin3e38_sz.n_A _ Rg) as N1. unfold lin3xt2_root.missE in Pr. fold P x in Pr.
 split;[unfold tollL in *;lia|].
 destruct (lin3xt2_root.even_half _ Ev) as (E1 & _).
 pose proof (lin3x05_one.root_large k K7) as L12. pose proof (lin3e669_origin.bottom_age k _ K7 F) as Age.
 assert (Res:(x mod lin3e9_inv.mZ (dh (low k))=dc (low k))%Z).
 { unfold x,lin3x05_guard.contact. rewrite E1. pose proof (Nat.Div0.mul_div_le (rootDate k) 2) as HD. rewrite lin3e669_origin.bottom_price by lia.
   exact (proj2 (lin3e504_class.marker_class k (S (rootDate k)) (rootDate k/2) ltac:(lia) ltac:(lia)) ltac:(lia)). }
 destruct (proj2 (lin3e695_drop.aligned_drop (low k) x (lin3e695_base.root_lined k K7) Res Pr)) as (B1 & B2 & _).
 split;[exact B1|]. split;[exact B2|]. lia.
Qed.
Local Opaque lin3e716_rear.fall tollL.
Theorem even_walk_f n0 z mm f : let k:=level (S n0) in lin3xx3_fit.floorOK (upperP k) f -> k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k+3<=lastTurn k -> rootDate k mod 2=0 -> lin3xt2_root.missE k -> (867*4^Z.of_nat (upperP k)<=100*contact k)%Z -> (contact k+8*Z.of_N (lin3b1_jump.LpN f)<=tollL (upperP k))%Z ->
 lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (evenR k).
Proof.
 intros k Fo Kz P64 BigC Late Ev Pr0 H867 HF V. assert (K:7<=k) by (clear - Kz;lia).
 set (C:=rootDate k) in *. set (q:=lastTurn k) in *. set (d:=low k). set (r:=seed k). set (P:=upperP k).
 pose proof (root_date k K) as F. fold C in F. pose proof (lin3w23_marker.last_marker k K P64) as Mq. fold q d r in Mq.
 change (mm=S q \/ (mm=S (S q) /\ 0<wideMarker d r (S q))) in V.
 destruct (lin3xt2_layers.even_mark C Ev) as (Mh & _ & E2).
 assert (Mm:S q<=mm<=S (S q)) by (destruct V as [->|(-> & _)];lia).
 assert (Pm:0<wideMarker d r (mm-1)).
 { destruct V as [->|(-> & J)];[replace (S q-1) with q by lia;exact Mq|replace (S (S q)-1) with (S q) by lia;exact J]. }
 unfold lin3ya8_z_xt2_prod.WalkG,evenR. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xt2_prod.gF]. fold k. fold C q d r P.
 split;[lia|]. split;[lia|]. exists (mm-S C). split;[lia|]. split;[lia|].
 intros fr y s Nf Lo Hi Fs. unfold lin3ya8_z_xt2_prod.walkB in *. cbn [lin3xt2_prod.gU] in *. fold k in Hi|-*. fold P C in Hi|-*.
 pose proof Pr0 as Pr. unfold lin3xt2_root.missE,lin3x05_guard.contact in Pr. fold C in Pr. rewrite Mh in Pr.
 pose proof (lin3xt2_layers.even_layers k (mm-1) K ltac:(fold C;lia) Pm Ev Pr) as Gd. fold C d r in Gd. replace (S (mm-1-S C)) with (mm-S C) in Gd by lia.
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 remember (mm-S C) as t eqn:Et. destruct t as [|a];[exfalso;clear - Et Late Mm;lia|].
 set (sc:=lin3e716_iter.savedCount d r (S C) (mk2 C) (S a)) in *.
 change (dP d) with P in *.
 set (fb:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M0:lin3xs6_z_e727_six.funding 9 fb P (y+sc) 3 s) by (unfold fb,lin3xs6_z_h97_link.frontS in *;destruct fr;[exact Fs|exact Fs|congruence]).
 assert (HP:P<=Pnx P) by (unfold Pnx;clear;lia).
 pose proof (lin3xe3_root.big_up k K) as BP. fold P in BP.
 destruct (lin3xs6_z_v13_scan.rewind_v d r (S C) (lin3i09_trail.root_row_ok k (S C) K ltac:(fold C;lia)) 9%Z (S C) (mk2 C) (S a) ltac:(lia) (le_n _) Gd fb (y+sc) s ltac:(lia)
   ltac:(change (dP d) with P;fold sc;clear - Hi Mh E2;lia) M0) as (o1 & l1 & e1 & y1 & Run1 & M1 & Sz & D1).
 change (dP d) with P in M1,Sz. fold sc in Sz.
 destruct (band_numsM k K Ev Pr0) as (_ & N2 & N3 & N4 & N5). fold P in N2,N3,N4,N5.
 destruct (slot_even k K Ev) as (m & G & b & Es & G1 & G2 & Wd). fold C in Es. fold P in G1,G2,Wd.
 assert (Ar:lin3xx4_read.arrives P 9 y1 e1).
 { unfold lin3xx4_read.arrives. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S C) (mk2 C))%bool;cbn [lin3xs6_z_v13_scan.endF] in M1;[right|left];exact M1. }
 destruct (lin3xx4_read.read_even P f (lin3e716_rear.fall d (contact k)) (contact k) Fo (proj1 (lin3e42_fast.regA_PL k 1 ltac:(lia))) BP N2 H867 HF N3 N4 G N5 G1 G2 9 b y1 e1 ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Wd
   ltac:(clear - Sz Lo;lia) ltac:(clear - Sz Hi Mh E2;lia) Ar) as (o2 & l2 & e2 & Run2 & M2 & D2).
 assert (Gr:lin3xx4_read.growE P b<=3*P+9) by (unfold lin3xx4_read.growE;destruct b;lia).
 do 3 eexists. exists (y1+lin3xx4_read.growE P b).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[unfold evenFront;fold C;rewrite Es;cbn [snd];unfold lin3xt2_read.frontE in M2;destruct b;exact M2|].
 split;[clear - Sz;lia|]. split;[clear - Sz Gr Mh E2;lia|]. split;[clear - Sz;lia|].
 intro X. rewrite D1. unfold leanB. cbv zeta. fold C. rewrite Es. rewrite D2. reflexivity.
Qed.
