(* lin3xs6_z_f80_f16_older: lin3f80_f16_older WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f16_older. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e331_unit lin3e35_kap lin3e37_lean lin3e699_guard lin3e700_space lin3e705_end lin3e706_join lin3e706_single lin3e707_token lin3e709_walk lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e787_stop lin3e787_visit lin3e93_sweep lin3f01_guard lin3f01_site lin3f11_child lin3f11_walk lin3xs6_z_f11_walk lin3f16_older lin3xs6_z_f16_older lin3f79_base lin3f80_f16_child lin3xs6_z_f80_f16_child.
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
From L3 Require Import lin3e712_rest lin3e787_visit lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e707_token lin3e112_join lin3f11_walk lin3xs6_z_f11_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e331_unit lin3e699_guard lin3e712_rest lin3f11_child lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3f80_f16_older.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps.
Local Opaque lastTurn.
Theorem child_older n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 tailData n q rear CrossFour h a t g R -> (L6K k<=g)%N ->
 exists e w obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len e /\
  margin 19 (p4 (upperP k)) K1 1 w 3 e /\
  w+(if b then 2 else 1)=4*PK k+10+u*(PK k+3)+t+offM false u+length (previousGaps k q) /\
  length (previousGaps k q)<=q/2 /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den rear 0inf).
Proof.
 intros m k u b K7 K4 Room Room2 Last Stop Ar TD Pay.
 destruct (four_series n q rear h a t g R Room Room2 Stop Ar TD Pay) as (_ & T1 & Sm).
 fold m k u in Sm.
 pose proof (count_small n) as Cs. fold m k in Cs.
 destruct (lin3xs6_z_f80_f16_child.child_priced n q rear h a t g R Fb K7 K4 Room Room2 Last Stop Ar TD Pay)
   as (e0 & w0 & obj & len & Run & Mg & Sz & I).
 fold m k u b in Run,Mg,Sz,I.
 destruct (large_scale k ltac:(lia)) as (Big & _).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);lia).
 assert (U1:u<=P0K k) by lia. assert (U2:t<=P0K k) by lia.
 pose proof (older_count k q K7) as Oc.
 pose proof (last_small k) as Ls. rewrite Last in Ls.
 assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia).
 destruct (saved_gaps k q K7) as (_ & Tg).
 destruct (tagged_train 19 (upperP k) K1 1 (previousGaps k q) ltac:(lia)
   ltac:(unfold upperP,Pnx,PK;lia) ltac:(discriminate) Tg w0 e0
   ltac:(unfold PK in *;destruct b;lia)
   ltac:(unfold limit,upperP,Pnx,PK in *;rewrite Nat.pow_2_r;
         pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) U1);destruct b;nia) Mg) as (e & E & Me).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.vtrainC_okL _ _ _ E)) as Run2.
 exists e,(w0+length (previousGaps k q)). do 2 eexists. split;[exact Run2|].
 split;[exact Me|]. split;[destruct b;lia|]. split;[exact Oc|].
 rewrite I,trailRuns_den,markers. reflexivity.
Qed.
Theorem child_before_rows n U h a t g R Fb :
 let m:=S n in let k:=level n in let q:=lastTurn k in let u:=turnsLeft m h in
 let b:=lastSide false u in
 7<=k -> k mod 4=0 -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 tailData n q (lastRear k U) CrossFour h a t g R -> (L6K k<=g)%N ->
 exists e w obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len e /\
  margin 19 (p4 (upperP k)) K1 1 w 3 e /\
  w+(if b then 2 else 1)=4*PK k+10+u*(PK k+3)+t+offM false u+length (previousGaps k q) /\
  length (previousGaps k q)<=q/2 /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (lastRear k U) 0inf).
Proof.
 intros m k q u b K7 K4 Room2 Stop Ar TD Pay.
 exact (child_older n q (lastRear k U) h a t g R Fb K7 K4 (room_to_cross n K7) Room2
   eq_refl Stop Ar TD Pay).
Qed.
