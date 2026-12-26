(* lin3ya8_z_xt2_even: lin3xt2_even over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From L3 Require lin3e111_marg lin3e288_reserve.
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
Theorem even_walk n0 z mm : let k:=level (S n0) in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k+3<=lastTurn k -> rootDate k mod 2=0 -> evenBand k ->
 lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (evenR k).
Proof.
 intros k Kz P64 BigC Late Ev Bd V. assert (K:7<=k) by (clear - Kz;lia).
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
 pose proof (proj1 Bd) as Pr. unfold lin3xt2_root.missE,lin3x05_guard.contact in Pr. fold C in Pr. rewrite Mh in Pr.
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
 destruct (band_nums k K Ev Bd) as (_ & N2 & N3 & N4 & N5). fold P in N2,N3,N4,N5.
 destruct (slot_even k K Ev) as (m & G & b & Es & G1 & G2 & Wd). fold C in Es. fold P in G1,G2,Wd.
 assert (Ar:lin3ya8_z_xt2_read.arrives P 9 y1 e1).
 { unfold lin3ya8_z_xt2_read.arrives. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S C) (mk2 C))%bool;cbn [lin3xs6_z_v13_scan.endF] in M1;[right|left];exact M1. }
 destruct (lin3ya8_z_xt2_read.read_even P (lin3e716_rear.fall d (contact k)) (contact k) BP N2 (proj2 Bd) N3 N4 G N5 G1 G2 9 b y1 e1 ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Wd
   ltac:(clear - Sz Lo;lia) ltac:(clear - Sz Hi Mh E2;lia) Ar) as (o2 & l2 & e2 & Run2 & M2 & D2).
 assert (Gr:lin3ya8_z_xt2_read.growE P b<=3*P+9) by (unfold lin3ya8_z_xt2_read.growE;destruct b;lia).
 do 3 eexists. exists (y1+lin3ya8_z_xt2_read.growE P b).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[unfold evenFront;fold C;rewrite Es;cbn [snd];unfold lin3xt2_read.frontE in M2;destruct b;exact M2|].
 split;[clear - Sz;lia|]. split;[clear - Sz Gr Mh E2;lia|]. split;[clear - Sz;lia|].
 intro X. rewrite D1. unfold leanB. cbv zeta. fold C. rewrite Es. rewrite D2. reflexivity.
Qed.
