(* lin3xs6_z_f80_f15_child: lin3f80_f15_child WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f15_child. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e108_l1s lin3e111_marg lin3e112_join lin3e137_cnt lin3e17_law lin3e20_zone lin3e213_pair lin3e213_train lin3e216_room lin3e221_loop lin3e223_cycle lin3e223_place lin3e223_token lin3e224_rear lin3e35_kap lin3e368_origin lin3e37_lean lin3e51_wakef lin3e699_guard lin3e700_space lin3e705_end lin3e706_join lin3e706_single lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e787_stop lin3e93_sweep lin3f01_guard lin3f01_site lin3f10_guard lin3xs6_z_f10_guard lin3f11_child lin3f11_walk lin3xs6_z_f11_walk lin3f14_child lin3xs6_z_f14_child lin3f15_child lin3f15_lift lin3xs6_z_f15_lift lin3f79_base lin3f80_f14_child lin3xs6_z_f80_f14_child.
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
From L3 Require Import lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e213_pair lin3e223_token lin3e223_cycle lin3e223_place lin3e224_rear lin3e368_origin lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e707_token lin3e707_train lin3e112_join lin3f10_guard lin3xs6_z_f10_guard lin3f11_walk lin3xs6_z_f11_walk lin3f11_child lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e707_cost lin3e213_train lin3e216_room lin3e51_wakef lin3e17_law lin3f14_child lin3xs6_z_f14_child lin3f15_lift lin3xs6_z_f15_lift lin3e93_sweep lin3f15_child.
From L3 Require Import lin3f80_f15_child.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem child_frozen n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 tailData n q rear CrossFour h a t g R -> (L6K k<=g)%N ->
 exists s mm, carryData k (20+8*q+8) (S (S (3+2*q))) s mm /\
 let cr:=cycleRear k j d (lowerGap k j d (bigToken s mm)) in
 let O:=trailRuns (previousGaps k q) rear in
 rearPrice k cr ->
 exists e w obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len e /\
  margin 19 (p4 (upperP k)) K1 1 w (lin3e105_skel.rN (N.of_nat cr-bneed (2*PK k+3))) e /\
  w+(if b then 2 else 1)=4*PK k+10+u*(PK k+3)+t+offM false u /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den O 0inf).
Proof.
 intros m k u b j d K7 K4 Room Room2 Last Stop Ar TD Pay.
 destruct (four_series n q rear h a t g R Room Room2 Stop Ar TD Pay) as (_ & T1 & Sm).
 fold m k u in Sm.
 pose proof (count_small n) as Cs. fold m k in Cs.
 destruct (lin3xs6_z_f80_f14_child.child_dead n q rear h a t g R Fb K7 K4 Room Room2 Last Stop Ar TD Pay)
   as (s & mm & CD & e0 & w0 & obj & len & Run & Dm & Sz & Wl & I).
 fold m k u b j d in Run,Dm,Sz,Wl,I.
 exists s,mm. split;[exact CD|]. cbv zeta. intros (Bc & Lo & Hi).
 assert (K:3<=k) by lia.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);lia).
 assert (U1:u<=P0K k) by lia. assert (U2:t<=P0K k) by lia.
 set (p:=2*PK k+3) in *.
 assert (C:w0+p<=lin3e707_train.ceiling k).
 { unfold p,PK,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) U1). destruct b;nia. }
 assert (C2:w0+p<=limit (sizeM k)).
 { unfold limit,sizeM,PEof,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r in *. unfold PK in *. nia. }
 pose proof (small_cost (P0K k) w0 ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as V0.
 set (q1:=if b then w0 else w0-1).
 pose proof (small_cost (P0K k) (q1+p) ltac:(lia)
   ltac:(unfold lin3e707_train.ceiling in C;unfold q1;destruct b;lia)) as V1.
 pose proof (LpN_Z p) as Lz. rewrite <-p4_eq,fourS in Lz.
 pose proof (compare_p4 (P0K k) p ltac:(unfold p,PK;lia)) as Cp.
 pose proof (compare_p4 (P0K k) (upperP k) ltac:(unfold upperP,Pnx,PK;lia)) as Cu.
 assert (Sp:sizeM k=S p) by (unfold sizeM,PEof,p;lia).
 pose proof (fourS p) as F4. rewrite <-Sp in F4.
 assert (Dm2:if b then margin 18 (p4 (sizeM k)) KE 0 w0 3 e0 else margin 18 (p4 (sizeM k)) KV 0 w0 3 e0)
   by (unfold deadM in Dm;destruct b;exact Dm).
 assert (Gp:(lin3e111_marg.BQ (q1+p)<=Z.of_N (N.of_nat (cycleRear k j d (lowerGap k j d (bigToken s mm)))-bneed p)<=64*p4 (upperP k))%Z)
   by (split;lia).
 destruct (frozen_lift 18 (sizeM k) (p4 (upperP k)) (PK k) b w0 e0 (N.of_nat (cycleRear k j d (lowerGap k j d (bigToken s mm))))
   ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) ltac:(unfold sizeM,PEof,PK;lia) ltac:(lia)
   ltac:(unfold PK in *;lia) C2 ltac:(fold p;lia) ltac:(fold p;lia) Bc ltac:(lia)
   (lift_ok 18 (upperP k) (q1+p) ltac:(unfold rOK;lia) ltac:(unfold q1,upperP,Pnx,p;unfold PK in *;destruct b;lia))
   Gp Dm2) as (e & E & Me).
 fold p q1 in E,Me.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.vitemVC_okL _ _ _ E)) as Run2.
 exists e,(q1+p+2). do 2 eexists. split;[exact Run2|].
 split;[exact Me|].
 split;[unfold q1,p;destruct b;lia|].
 rewrite I,older_item. reflexivity.
Qed.
