(* lin3xs6_z_f80_f12_child: lin3f80_f12_child WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f12_child. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e137_cnt lin3e221_loop lin3e331_unit lin3e332_append lin3e35_kap lin3e37_lean lin3e478_moves lin3e700_space lin3e705_end lin3e706_join lin3e706_single lin3e707_token lin3e707_train lin3e709_walk lin3e787_stop lin3f01_guard lin3f01_site lin3f02_site lin3f10_entry lin3xs6_z_f10_entry lin3f10_guard lin3xs6_z_f10_guard lin3f11_child lin3f11_walk lin3xs6_z_f11_walk lin3f12_gap lin3xs6_z_f12_gap lin3f79_base lin3f80_f12_size lin3xs6_z_f80_f12_size lin3k_phi.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3f01_site lin3f01_guard.
From L3 Require Import lin3e478_moves lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3e332_append lin3f01_site lin3f01_guard lin3f02_site lin3e707_token lin3e707_train lin3e112_join lin3f10_guard lin3xs6_z_f10_guard lin3f10_entry lin3xs6_z_f10_entry lin3f11_walk lin3xs6_z_f11_walk lin3f11_child lin3f12_gap lin3xs6_z_f12_gap.
From L3 Require Import lin3f80_f12_child.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem child_gap n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 tailData n q rear CrossFour h a t g R -> (L6K k<=g)%N ->
 exists d w c obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len d /\ afterM 17 k b w c d /\
  (c=2 \/ b=true /\ c=4) /\
  w+2+(if b then 2 else 0)=PK k+4+u*(PK k+3)+t+offM false u /\
  2*PK k+5<=w /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den R 0inf).
Proof.
 intros m k u b K7 K4 Room Room2 Stop Ar TD Pay.
 destruct (four_single n K4) as (Ev & Lc). fold m in Ev,Lc.
 destruct (four_series n q rear h a t g R Room Room2 Stop Ar TD Pay) as (Ser & T1 & Sm).
 fold m k u in Ser,Sm.
 assert (Hg:g=N.of_nat (6*Lp (PK k))).
 { destruct TD as (_ & s & mm & _ & TDm). cbv zeta in TDm. tauto. }
 pose proof (count_small n) as Cs. fold m k in Cs.
 assert (K:3<=k) by lia.
 destruct (child_entry m Fb ltac:(unfold k,level in K7;unfold m;lia) Ev Lc) as (d0 & P & D0).
 change (S m+2) with k in P,D0.
 assert (Ts:tailSeed m=1) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in *.
 destruct (large_scale k K) as (Big & _).
 assert (R0:rOK 17) by (unfold rOK;lia).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);lia).
 assert (C:PK k+4+u*(PK k+3)+t+1+offM false u<=lin3e707_train.ceiling k+(1+1)).
 { unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   assert (u<=P0K k) by lia. assert (t<=P0K k) by lia.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) H). nia. }
 destruct (lin3xs6_z_f80_f12_size.series_walkS 17 k g t _ u _ R0 K Ser false (PK k+4) d0
   ltac:(unfold PK;lia) C D0) as (d1 & w & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 fold b in Lv.
 assert (PKb:422<=PK k) by (unfold PK;lia).
 destruct (gap_six 17 k b w xs d1 R0 K ltac:(lia) ltac:(lia) Bx Lv) as (d & V & Af).
 rewrite <-Hg in V.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ P)
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Step (lin3f79_base.vtrainC_okL _ _ _ V))) as Run.
 exists d. do 4 eexists. split;[exact Run|]. split;[exact Af|].
 split.
 { unfold resM. rewrite (proj2 (last_gap k K)). destruct b;[destruct xs|];auto. }
 split;[destruct b;lia|]. split;[destruct b;lia|].
 assert (J:finalPlan n h<>[]).
 { unfold finalPlan. intro X. apply (f_equal (@length _)) in X.
   rewrite plan_length in X. discriminate. }
 unfold incoming,rearRuns. fold k. change (S m+2) with k.
 rewrite (reset_G k g _ J),(Eq R),!markers. reflexivity.
Qed.
