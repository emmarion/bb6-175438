From BusyCoq Require Individual62.
From L3 Require lin3v19_ctwo lin3b2_rle lin3e108_l1s lin3e112_join lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e37_lean lin3e41_tow lin3e504_hist lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e706_join lin3e706_single lin3e707_token lin3e709_walk lin3e712_rest lin3e714_train lin3e715_saved lin3e716_iter lin3e719_rewind lin3e787_stop lin3e9_unit lin3f01_guard lin3f01_site lin3f11_child lin3f11_walk lin3f16_older lin3f17_row lin3f19_count lin3f79_base lin3f80_f16_older lin3f80_f17_row lin3x05_child lin3x05_guard lin3x05_one lin3x05_site.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e671_law lin3e712_rest lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e112_join lin3f11_walk lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3e707_token lin3f11_child lin3f16_older lin3f17_row.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e787_seed.seedAt.
From L3 Require Import lin3f19_count lin3e715_saved.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker.
Local Notation occRear := lin3x05_site.occRear.
(* lin3xs4_two (work/lin3xs4/gen_two.py): child level, stop CrossTwo, occupied root with contact under AP.  Nothing here says that the machine never halts. *)
Theorem occ_stop_two n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossTwo -> tailArith k q CrossTwo -> 4<=turnsLeft (S n) (19+4*q) ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3e671_law.rootDate k mod 2=1 -> (lin3x05_guard.contact k<=AP (dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3x05_child.childStopO n CrossTwo (19+4*q) (2*PK k+4).
Proof.
 intros k q K7 K4 Stop Ar U4 Lm Odd XA Gap. unfold lin3x05_child.childStopO. cbv zeta. fold k q.
 intros U h a t g R Fb TD Pay.
 assert (Eh:h=19+4*q).
 { pose proof TD as (_ & s0 & m0 & _ & Rest). cbv zeta in Rest. destruct Rest as (Hh & _). lia. }
 subst h. split;[reflexivity|].
 destruct (lin3x05_child.occ_sweep k K7 Lm Odd XA Gap) as (Lt & Mb & Sw). fold q in Lt,Sw.
 destruct (lin3v19_ctwo.child_older_two n q (occRear k U) (19+4*q) a t g R Fb K7 K4 (room_to_cross n K7) (rows_count n K7) eq_refl Stop Ar U4 TD Pay)
   as (e0 & w & o1 & l1 & Run & Mg & Sz & Oc & T1 & Sm & I).
 fold k q in Run,Mg,Sz,Oc,I,Sm.
 set (u:=S (lin3e671_law.rootDate k)) in *. set (m:=lin3e259_index.markerAt 2 u) in *.
 assert (Root:lin3e671_law.rootDate k<=u) by (unfold u;lia).
 set (uu:=turnsLeft (S n) (19+4*q)) in *. set (P:=upperP k) in *. set (b:=lastSide false uu) in *.
 pose proof (count_small n) as Cs. fold k in Cs.
 destruct (large_scale k ltac:(lia)) as (Big & _).
 assert (OM:1<=offM false uu<=2) by (unfold offM;destruct (Nat.even uu);lia).
 assert (U1:uu<=P0K k) by lia. assert (U2:t<=P0K k) by lia.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia).
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 pose proof (proj1 (saved_gaps k q K7)) as Len. cbv zeta in Len. fold q in Len.
 assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (EL:limit P=(4*P+16)*(4*P+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P+16)*(4*P+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;ring).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 destruct (lin3f80_f17_row.rewind_c 19 k u m (S (q-u)) ltac:(lia) K7 Root Sw false w e0
   ltac:(clear -Sz EK Big;destruct b;lia)
   ltac:(fold P;rewrite EL;clear -Sz M1 M2 Mb Oc Q2 Ls EK U2 OM;destruct b;lia) Mg)
   as (o2 & l2 & e & y & Path & Rw & Y & I2).
 fold P in Rw,Y,I2. cbn [savedCount] in Y. replace (u+(q-u)) with q in Y by lia.
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|]. split;[exact Rw|].
 split;[clear -Y Sz Len T1 OM;destruct b;lia|]. split;[clear -Y Sz Len Sm Cs Mb OM U4;destruct b;lia|].
 rewrite I. unfold lin3x05_site.occRear. cbv zeta. fold u m q. rewrite I2. reflexivity.
Qed.
