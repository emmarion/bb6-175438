(* lin3xs6_z_f80_f14_child: lin3f80_f14_child WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f14_child. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e108_l1s lin3e112_join lin3e123_tg lin3e137_cnt lin3e20_zone lin3e213_pair lin3e221_loop lin3e222_pair lin3e223_cycle lin3e223_place lin3e223_token lin3e224_rear lin3e35_kap lin3e368_origin lin3e37_lean lin3e699_guard lin3e700_space lin3e705_end lin3e706_join lin3e706_single lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e712_rest lin3e787_stop lin3e93_sweep lin3f01_enter lin3f01_guard lin3f01_site lin3f10_guard lin3xs6_z_f10_guard lin3f11_child lin3f11_walk lin3xs6_z_f11_walk lin3f13_dead lin3xs6_z_f13_dead lin3f14_child lin3xs6_z_f14_child lin3f14_dead lin3xs6_z_f14_dead lin3f14_gap lin3f79_base lin3f80_f12_child lin3xs6_z_f80_f12_child.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e213_pair lin3e222_pair lin3e223_token lin3e223_cycle lin3e223_place lin3e224_rear lin3e368_origin lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3f01_enter lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e707_token lin3e707_train lin3e112_join lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3f11_child lin3e707_cost lin3e123_tg lin3f13_dead lin3xs6_z_f13_dead lin3f14_gap lin3f14_dead lin3xs6_z_f14_dead lin3e93_sweep lin3f14_child lin3xs6_z_f14_child.
From L3 Require Import lin3f80_f14_child.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem child_dead n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 tailData n q rear CrossFour h a t g R -> (L6K k<=g)%N ->
 exists s mm, carryData k (20+8*q+8) (S (S (3+2*q))) s mm /\
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 let O:=trailRuns (previousGaps k q) rear in
 exists e w obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len e /\ deadM 18 k b w e /\
  w+(if b then 2 else 0)=2*PK k+5+u*(PK k+3)+t+offM false u /\
  3*PK k+8<=w /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (olderRuns k cr O) 0inf).
Proof.
 intros m k u b j d K7 K4 Room Room2 Last Stop Ar TD Pay.
 destruct (lin3xs6_z_f80_f12_child.child_gap n q rear h a t g R Fb K7 K4 Room Room2 Stop Ar TD Pay)
   as (d0 & w & c & obj & len & Run & Af & Cc & Sz & Wl & I).
 fold m k u b in Run,Af,Cc,Sz,Wl,I.
 destruct (four_series n q rear h a t g R Room Room2 Stop Ar TD Pay) as (_ & T1 & Sm).
 fold m k u in Sm.
 pose proof (count_small n) as Cs. fold m k in Cs.
 assert (K:3<=k) by lia.
 destruct TD as (_ & s & mm & CD & TDm). cbv zeta in TDm. fold k in CD,TDm.
 destruct TDm as (_ & _ & _ & ER).
 exists s,mm. split;[exact CD|]. cbv zeta.
 pose proof (stop_exact k q K7 Last) as St. rewrite Stop in St.
 destruct St as (_ & Pay2 & Three & _).
 replace (20+8*(q+2)) with j in Pay2,Three by (unfold j,firstIndex,origin;lia).
 fold d in Pay2,Three.
 destruct (cycle_band k j d K Pay2 Three) as ((G1 & G2) & G3).
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);lia).
 assert (U1:u<=P0K k) by lia. assert (U2:t<=P0K k) by lia.
 assert (C:w+PK k+1<=lin3e707_train.ceiling k).
 { unfold PK,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) U1). destruct b;nia. }
 pose proof (small_cost (P0K k) (w+PK k) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as V.
 assert (S4:(p4 (sizeM k)=256*(p4 (PK k)*p4 (PK k)))%Z).
 { unfold sizeM,PEof. replace (2*PK k+4) with (4+(PK k+PK k)) by lia.
   rewrite !p4_addZ. reflexivity. }
 set (gg:=N.of_nat (produced k j d)) in *.
 assert (Gz:Z.of_N gg=Z.of_nat (produced k j d)) by (unfold gg;apply nat_N_Z).
 destruct (dead_lift 17 k b w c gg (p4 (sizeM k)) d0 ltac:(unfold rOK;lia) ltac:(unfold rOK;lia)
   K ltac:(unfold PK in Wl;lia) C ltac:(tauto) ltac:(rewrite S4;nia)
   (lift_ok 17 (sizeM k) (w+PK k) ltac:(unfold rOK;lia) ltac:(unfold sizeM,PEof;unfold PK in *;lia))
   ltac:(rewrite Gz,S4;split;nia) Af) as (e & E & Me).
 assert (Rg:lin3e105_skel.rN gg=3).
 { unfold lin3e105_skel.rN.
   assert (X:Z.of_N (gg mod 4)=3%Z) by (rewrite N2Z.inj_mod,Gz;exact G3). lia. }
 rewrite Rg in Me.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.word_lawL _ _ _ _ E)) as Run2.
 exists e,(w+PK k+3). do 2 eexists. split;[exact Run2|].
 split;[unfold deadM;destruct b;exact Me|].
 split;[destruct b;lia|]. split;[lia|].
 rewrite I,ER,dead_render. reflexivity.
Qed.
