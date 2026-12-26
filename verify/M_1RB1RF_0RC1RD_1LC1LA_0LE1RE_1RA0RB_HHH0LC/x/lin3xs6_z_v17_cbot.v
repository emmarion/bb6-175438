(* lin3xs6_z_v17_cbot: lin3v17_cbot WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v17_cbot. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e137_cnt lin3e221_loop lin3e223_place lin3e259_index lin3e35_kap lin3e37_lean lin3e671_law lin3e696_law lin3e699_guard lin3e700_space lin3e705_end lin3e706_join lin3e706_single lin3e709_walk lin3e715_saved lin3e787_seed lin3e787_stop lin3e787_visit lin3f01_guard lin3f01_site lin3f11_child lin3f11_walk lin3xs6_z_f11_walk lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f18_sweep lin3f19_count lin3f79_base lin3f80_f19_child lin3xs6_z_f80_f19_child.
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
From L3 Require Import lin3e696_law lin3e671_law lin3e787_visit lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e112_join lin3f11_walk lin3xs6_z_f11_walk lin3e787_seed lin3e787_visit lin3f11_child lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3e696_law lin3e715_saved lin3f18_sweep lin3f19_count.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3v17_cbot.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker cntA lin3e786_fields.rootBottom lin3e786_switch.secondOut.
Local Open Scope nat_scope.
Definition childStop n mode (hh:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 forall U h a t g R Fb u m base,
  seedAt k U=(u,m,base) -> tailData n q (lastRear k U) mode h a t g R -> (L6K k<=g)%N ->
  h=hh /\ lin3e671_law.rootDate k<=u /\ u<q /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\ rowAt 19 P false y 3 e /\
   turnsLeft m' h*(PK k+3)+S (q-u)*(P+3)+4*PK k+9<=y /\
   y<=turnsLeft m' h*(PK k+3)+S (q-u)*(P+3)+4*PK k+12+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den base 0inf).
Local Opaque lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Transparent lin3e786_switch.secondOut.
Local Opaque lin3e786_switch.secondOut.
Theorem child_stop_four n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 childStop n CrossFour (21+4*q).
Proof.
 intros k q K7 K4 Stop Ar Choice Gap. unfold childStop. cbv zeta. fold k q.
 intros U h a t g R Fb u m base Seed TD Pay.
 destruct (lin3xs6_z_f80_f19_child.child_at_seed n U h a t g R Fb u m base K7 K4 Stop Ar Choice Gap Seed TD Pay)
   as (e & w & y & obj & len & Run & Rw & Y & Sz & Root & Lt & Case & I).
 fold k q in Run,Rw,Y,Sz,Root,Lt,Case,I.
 set (uu:=turnsLeft (S n) h) in *. set (b:=lastSide false uu) in *.
 destruct (four_series n q (lastRear k U) h a t g R (room_to_cross n K7) (rows_count n K7) Stop Ar TD Pay)
   as (_ & T1 & Sm).
 fold k uu in Sm.
 pose proof (count_small n) as Cs. fold k in Cs.
 assert (OM:offM false uu<=2) by (unfold offM;destruct (Nat.even uu);lia).
 assert (U2:t<=P0K k) by lia.
 pose proof (last_small k) as Ls. fold q in Ls.
 pose proof (proj1 (saved_gaps k q K7)) as Len. cbv zeta in Len. fold q in Len.
 assert (Mq:m<=q).
 { unfold seedCase in Case. cbv zeta in Case.
   pose proof (Nat.Div0.mul_div_le (lin3e671_law.rootDate k+1) 2).
   destruct Case as [(_ & _ & ->)|[(_ & _ & _ & ->)|(_ & _ & ->)]];unfold lin3e259_index.markerAt;lia. }
 assert (Eh:h=21+4*q).
 { destruct TD as (_ & s0 & m0 & _ & Rest). cbv zeta in Rest. destruct Rest as (Hh & _). lia. }
 split;[exact Eh|]. split;[exact Root|]. split;[exact Lt|].
 exists e,y,obj,len. split;[exact Run|]. split;[exact Rw|].
 split;[clear -Y Sz Len;destruct b;lia|]. split;[clear -Y Sz Len U2 Mq Ls OM;destruct b;lia|exact I].
Qed.
