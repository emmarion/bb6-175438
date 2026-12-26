(* lin3xs6_z_x05_stopf: lin3x05_stopf WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x05_stopf. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e37_lean lin3e41_tow lin3e504_hist lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e706_join lin3e706_single lin3e707_token lin3e709_walk lin3e712_rest lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e719_rewind lin3e787_stop lin3e9_unit lin3f01_guard lin3f01_site lin3f11_child lin3f11_walk lin3xs6_z_f11_walk lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f19_count lin3f79_base lin3f80_f16_older lin3xs6_z_f80_f16_older lin3f80_f17_row lin3xs6_z_f80_f17_row lin3x05_child lin3xs6_z_x05_child lin3x05_guard lin3xs6_z_x05_guard lin3x05_one lin3x05_site.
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
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e112_join lin3f11_walk lin3xs6_z_f11_walk lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f11_child lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3f19_count lin3e715_saved.
From L3 Require Import lin3x05_stopf.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e787_seed.seedAt.
Local Open Scope nat_scope.
Local Opaque previousGaps lastTurn lin3e671_law.rootDate wideMarker.
Local Notation occRear := lin3x05_site.occRear.
Theorem occ_rows_four n U h a t g R Fb :
 let m':=S n in let k:=level n in let q:=lastTurn k in let uu:=turnsLeft m' h in
 let u:=S (lin3e671_law.rootDate k) in let m:=lin3e259_index.markerAt 2 u in let b:=lastSide false uu in let d:=lin3e257_measured.lowD k 3 in let r:=lin3e504_hist.due k 0 in let P:=upperP k in
 7<=k -> k mod 4=0 -> 2*(18+4*q)+12<=cntA m' false ->
 chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 sweepable k u m (S (q-u)) -> m<=P0K k*P0K k ->
 tailData n q (occRear k U) CrossFour h a t g R -> (L6K k<=g)%N ->
 exists e w y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  rowAt 19 P false y 3 e /\
  y+wideMarker d r (u+(q-u))=w+S (q-u)*(P+3)+m+1 /\
  w+(if b then 2 else 1)=4*PK k+10+uu*(PK k+3)+t+offM false uu+length (previousGaps k q) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (lin3x05_one.occBottom k U) 0inf).
Proof.
 intros m' k q uu u m b d r P K7 K4 Room2 Stop Ar Sw Mb TD Pay. assert (Root:lin3e671_law.rootDate k<=u) by (unfold u;lia).
 destruct (four_series n q (occRear k U) h a t g R (room_to_cross n K7) Room2 Stop Ar TD Pay)
   as (_ & T1 & Sm).
 fold m' k uu in Sm.
 pose proof (count_small n) as Cs. fold m' k in Cs.
 destruct (lin3xs6_z_f80_f16_older.child_older n q (occRear k U) h a t g R Fb K7 K4 (room_to_cross n K7) Room2 eq_refl Stop Ar TD Pay)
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
 rewrite I. unfold lin3x05_site.occRear. cbv zeta. fold u m d r q. rewrite I2. reflexivity.
Qed.
Theorem occ_stop_four n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 lin3e671_law.rootDate k mod 2=1 -> (lin3x05_guard.contact k<=AP (dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 lin3xs6_z_x05_child.childStopO n CrossFour (21+4*q) (4*PK k+9).
Proof.
 intros k q K7 K4 Stop Ar Lm Odd XA Gap. unfold lin3xs6_z_x05_child.childStopO. cbv zeta. fold k q.
 intros U h a t g R Fb TD Pay.
 destruct (lin3x05_child.occ_sweep k K7 Lm Odd XA Gap) as (Lt & Mb & Sw). fold q in Lt,Sw.
 assert (Mb2:lin3e259_index.markerAt 2 (S (lin3e671_law.rootDate k))<=P0K k*P0K k) by (clear -Mb;nia).
 destruct (occ_rows_four n U h a t g R Fb K7 K4 (rows_count n K7) Stop Ar Sw Mb2 TD Pay)
   as (e & w & y & obj & len & Run & Rw & Y & Sz & I).
 fold k q in Run,Rw,Y,Sz,I.
 set (u:=S (lin3e671_law.rootDate k)) in *. set (m:=lin3e259_index.markerAt 2 u) in *.
 replace (u+(q-u)) with q in Y by lia.
 set (uu:=turnsLeft (S n) h) in *. set (b:=lastSide false uu) in *.
 destruct (four_series n q (occRear k U) h a t g R (room_to_cross n K7) (rows_count n K7) Stop Ar TD Pay)
   as (_ & T1 & Sm).
 fold k uu in Sm.
 pose proof (count_small n) as Cs. fold k in Cs.
 assert (OM:offM false uu<=2) by (unfold offM;destruct (Nat.even uu);lia).
 assert (U2:t<=P0K k) by lia.
 pose proof (last_small k) as Ls. fold q in Ls.
 pose proof (proj1 (saved_gaps k q K7)) as Len. cbv zeta in Len. fold q in Len.
 assert (Mq:m<=q).
 { pose proof (Nat.Div0.mul_div_le (u+1) 2). unfold m,lin3e259_index.markerAt. lia. }
 assert (Eh:h=21+4*q).
 { destruct TD as (_ & s0 & m0 & _ & Rest). cbv zeta in Rest. destruct Rest as (Hh & _). lia. }
 split;[exact Eh|].
 exists e,y,obj,len. split;[exact Run|]. split;[exact Rw|].
 split;[clear -Y Sz Len;destruct b;lia|]. split;[clear -Y Sz Len U2 Mq Ls OM;destruct b;lia|exact I].
Qed.
