(* lin3xs6_z_f80_f17_child: lin3f80_f17_child WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f17_child. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e37_lean lin3e504_hist lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e706_join lin3e706_single lin3e707_token lin3e709_walk lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e719_rewind lin3e787_seed lin3e787_stop lin3e787_visit lin3f01_guard lin3f01_site lin3f11_child lin3f11_walk lin3xs6_z_f11_walk lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f79_base lin3f80_f16_older lin3xs6_z_f80_f16_older lin3f80_f17_row lin3xs6_z_f80_f17_row.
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
From L3 Require Import lin3e671_law lin3e712_rest lin3e787_visit lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e112_join lin3f11_walk lin3xs6_z_f11_walk lin3e659_bound lin3e716_iter lin3e719_rewind lin3e787_seed lin3e787_visit lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f11_child lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3f80_f17_child.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker seedAt.
Theorem child_rows n U h a t g R Fb u m base :
 let m':=S n in let k:=level n in let q:=lastTurn k in let uu:=turnsLeft m' h in
 let b:=lastSide false uu in let d:=lin3e257_measured.lowD k 3 in let r:=lin3e504_hist.due k 0 in let P:=upperP k in
 7<=k -> k mod 4=0 -> 2*(18+4*q)+12<=cntA m' false ->
 chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 seedAt k U=(u,m,base) -> lin3e671_law.rootDate k<=u -> sweepable k u m (S (q-u)) -> m<=P0K k*P0K k ->
 tailData n q (lastRear k U) CrossFour h a t g R -> (L6K k<=g)%N ->
 exists e w y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  rowAt 19 P false y 3 e /\
  y+wideMarker d r (u+(q-u))=w+S (q-u)*(P+3)+m+1 /\
  w+(if b then 2 else 1)=4*PK k+10+uu*(PK k+3)+t+offM false uu+length (previousGaps k q) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den base 0inf).
Proof.
 intros m' k q uu b d r P K7 K4 Room2 Stop Ar Seed Root Sw Mb TD Pay.
 destruct (four_series n q (lastRear k U) h a t g R (room_to_cross n K7) Room2 Stop Ar TD Pay)
   as (_ & T1 & Sm).
 fold m' k uu in Sm.
 pose proof (count_small n) as Cs. fold m' k in Cs.
 destruct (lin3xs6_z_f80_f16_older.child_before_rows n U h a t g R Fb K7 K4 Room2 Stop Ar TD Pay)
   as (e0 & w & o1 & l1 & Run & Mg & Sz & Oc & I).
 fold m' k q uu b in Run,Mg,Sz,Oc,I.
 destruct (large_scale k ltac:(lia)) as (Big & _).
 assert (OM:offM false uu<=2) by (unfold offM;destruct (Nat.even uu);lia).
 assert (U1:uu<=P0K k) by lia. assert (U2:t<=P0K k) by lia.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia).
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 destruct (lin3xs6_z_f80_f17_row.rewind_c 19 k u m (S (q-u)) ltac:(lia) K7 Root Sw true w e0
   ltac:(unfold PK in *;destruct b;lia)
   ltac:(fold P;unfold limit,P,upperP,Pnx,PK in *;rewrite Nat.pow_2_r;
         pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) U1);
         pose proof (Nat.mul_le_mono_r _ _ (4*(2*P0K k+2)+8+3) Tq);destruct b;nia) Mg)
   as (o2 & l2 & e & y & Path & Rw & Y & I2).
 fold d r P in Rw,Y,I2. cbn [savedCount] in Y.
 exists e,w,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|]. split;[exact Rw|].
 split;[exact Y|]. split;[exact Sz|].
 rewrite I. unfold lastRear. rewrite Seed. fold d r q. rewrite I2. reflexivity.
Qed.
