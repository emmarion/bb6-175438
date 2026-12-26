(* lin3xs6_z_f80_f16_child: lin3f80_f16_child WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f16_child. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e37_lean lin3e699_guard lin3e700_space lin3e705_end lin3e706_join lin3e706_single lin3e709_walk lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e787_stop lin3e93_sweep lin3f01_guard lin3f01_site lin3f11_walk lin3xs6_z_f11_walk lin3f16_price lin3f79_base lin3f80_f15_child lin3xs6_z_f80_f15_child.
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
From L3 Require Import lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e112_join lin3f11_walk lin3xs6_z_f11_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3f16_price lin3e93_sweep.
From L3 Require Import lin3f80_f16_child.
Local Open Scope nat_scope.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem child_priced n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 tailData n q rear CrossFour h a t g R -> (L6K k<=g)%N ->
 let O:=trailRuns (previousGaps k q) rear in
 exists e w obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len e /\
  margin 19 (p4 (upperP k)) K1 1 w 3 e /\
  w+(if b then 2 else 1)=4*PK k+10+u*(PK k+3)+t+offM false u /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den O 0inf).
Proof.
 intros m k u b K7 K4 Room Room2 Last Stop Ar TD Pay O.
 destruct (lin3xs6_z_f80_f15_child.child_frozen n q rear h a t g R Fb K7 K4 Room Room2 Last Stop Ar TD Pay)
   as (s & mm & CD & H).
 fold m k u b in H. cbv zeta in H.
 destruct (rear_price k q s mm K7 Last (proj1 Room) Stop CD) as (Pr & Rs).
 cbv zeta in Pr,Rs.
 destruct (H Pr) as (e & w & obj & len & Run & Mg & Sz & I).
 rewrite Rs in Mg. exists e,w,obj,len. exact (conj Run (conj Mg (conj Sz I))).
Qed.
