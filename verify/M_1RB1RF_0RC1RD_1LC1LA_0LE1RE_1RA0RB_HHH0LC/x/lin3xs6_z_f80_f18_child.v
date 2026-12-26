(* lin3xs6_z_f80_f18_child: lin3f80_f18_child WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f18_child. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e137_cnt lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e37_lean lin3e504_hist lin3e659_bound lin3e671_law lin3e696_law lin3e699_guard lin3e705_end lin3e706_join lin3e706_single lin3e709_walk lin3e712_rest lin3e787_seed lin3e787_stop lin3e787_visit lin3f01_guard lin3f01_site lin3f11_walk lin3xs6_z_f11_walk lin3f17_row lin3xs6_z_f17_row lin3f18_sweep lin3f79_base lin3f80_f17_child lin3xs6_z_f80_f17_child.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e696_law lin3e671_law lin3e712_rest lin3e787_visit lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e112_join lin3f11_walk lin3xs6_z_f11_walk lin3e659_bound lin3e787_seed lin3e787_visit lin3e504_hist lin3f17_row lin3xs6_z_f17_row lin3e696_law lin3f18_sweep.
From L3 Require Import lin3f80_f18_child.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker seedAt.
Theorem child_seed n U h a t g R Fb u m base :
 let m':=S n in let k:=level n in let q:=lastTurn k in let uu:=turnsLeft m' h in
 let b:=lastSide false uu in let d:=lin3e257_measured.lowD k 3 in let r:=lin3e504_hist.due k 0 in let P:=upperP k in
 7<=k -> k mod 4=0 -> 2*(18+4*q)+12<=cntA m' false ->
 chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 seedAt k U=(u,m,base) ->
 tailData n q (lastRear k U) CrossFour h a t g R -> (L6K k<=g)%N ->
 exists e w y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  rowAt 19 P false y 3 e /\
  y+wideMarker d r q=w+S (q-u)*(P+3)+m+1 /\
  w+(if b then 2 else 1)=4*PK k+10+uu*(PK k+3)+t+offM false uu+length (previousGaps k q) /\
  lin3e671_law.rootDate k<=u /\ u<q /\ seedCase k u m /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den base 0inf).
Proof.
 intros m' k q uu b d r P K7 K4 Room2 Stop Ar Choice Gap Seed TD Pay.
 destruct (seed_sweep k U u m base K7 Stop Choice Gap Seed) as (Root & Lt & Mb & Sw).
 fold q in Lt,Sw.
 destruct (lin3xs6_z_f80_f17_child.child_rows n U h a t g R Fb u m base K7 K4 Room2 Stop Ar Seed Root Sw Mb TD Pay)
   as (e & w & y & obj & len & Run & Rw & Y & Sz & I).
 fold m' k q uu b d r P in Run,Rw,Y,Sz,I.
 replace (u+(q-u)) with q in Y by lia.
 exists e,w,y,obj,len.
 exact (conj Run (conj Rw (conj Y (conj Sz (conj Root (conj Lt
   (conj (seed_cases k U u m base Choice Seed) I))))))).
Qed.
