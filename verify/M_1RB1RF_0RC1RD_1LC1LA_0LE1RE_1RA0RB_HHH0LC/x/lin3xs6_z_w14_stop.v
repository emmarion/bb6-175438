(* lin3xs6_z_w14_stop: lin3w14_stop WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w14_stop. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e37_lean lin3e504_hist lin3e659_bound lin3e671_law lin3e695_law lin3e699_guard lin3e700_space lin3e705_end lin3e706_join lin3e706_single lin3e707_token lin3e709_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e786_fields lin3e787_seed lin3e787_stop lin3e787_visit lin3e93_sweep lin3f01_guard lin3f01_site lin3f11_child lin3f11_walk lin3xs6_z_f11_walk lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f19_count lin3f40_pay lin3xs6_z_f40_pay lin3f79_base lin3i09_last lin3v19_ctwo lin3xs6_z_v19_ctwo lin3v19_hbot lin3xs6_z_v19_hbot lin3w14_rewind lin3xs6_z_w14_rewind lin3x04_exits lin3xs6_z_x04_exits lin3x04_pass lin3xs6_z_x04_pass.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e259_index lin3e695_law lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e715_saved lin3e695_law lin3e671_law lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e37_lean lin3e786_fields lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e786_fields lin3e787_visit lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3f01_site lin3f01_guard lin3e112_join lin3f11_walk lin3xs6_z_f11_walk lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e787_seed lin3e787_visit lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f11_child lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3e695_law lin3e786_fields lin3e715_saved lin3f19_count lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e695_law lin3e787_stop lin3f01_guard lin3e705_end.
From L3 Require Import lin3e659_bound.
From L3 Require Import lin3f40_pay lin3xs6_z_f40_pay lin3v19_hbot lin3xs6_z_v19_hbot lin3x04_pass lin3xs6_z_x04_pass lin3x04_exits lin3xs6_z_x04_exits.
From L3 Require Import lin3w14_stop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Definition childStopT n mode (hh c0:nat) : Prop :=
 let m':=S n in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 forall U h a t g R Fb,
  tailData n q (lastRear k U) mode h a t g R -> (L6K k<=g)%N ->
  h=hh /\ C<q /\
  exists e y obj len,
   lin3f79_base.StepOKL (scE m' Fb) obj len e /\
   (margin 19 (p4 P) KE 0 y 3 e \/ tightRoot k /\ margin 19 (p4 P) KV 0 (S y) 3 e) /\
   turnsLeft m' h*(PK k+3)+S (q-C)*(P+3)+c0<=y /\
   y<=turnsLeft m' h*(PK k+3)+S (q-C)*(P+3)+c0+3+2*P0K k /\
   incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den (rootBottom k U) 0inf).
Lemma root_walk_19 k U (f:bool) w s :
 let C:=lin3e671_law.rootDate k in let q:=lastTurn k in let P:=upperP k in
 let L:=wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q in let m:=markerAt 2 C in
 7<=k -> 0<L -> rootFirst k C ->
 64<=w -> w+S (q-C)*(P+3)+m+1+(if f then 1 else 0)<=limit P+L ->
 lin3xs6_z_f17_row.rowAt 19 P f w 3 s ->
 C<q /\ m<=P0K k /\ L<=q /\
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\
  (margin 19 (p4 P) KE 0 y 3 e \/ tightRoot k /\ margin 19 (p4 P) KV 0 (S y) 3 e) /\
  y+L=w+S (q-C)*(P+3)+m+(if f then 1 else 0) /\
  den (lastRear k U) 0inf=obj (den (rootBottom k U) 0inf).
Proof.
 intros C q P L m K Lm First Q Lim A.
 destruct (lin3w14_rewind.root_sweep k K Lm First) as (Cq & Mb & H & Alt & _ & _ & Sw).
 fold C q m in Cq,Mb,Alt,Sw.
 split;[exact Cq|]. split;[exact Mb|]. split.
 { destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
   pose proof (older_count k q K) as Oc. rewrite Len in Oc. fold L in Oc.
   assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia). lia. }
 exact (lin3xs6_z_w14_rewind.rewind_root 19 k U f w s ltac:(lia) K Lm First Q Lim A).
Qed.
Theorem stopT_of_exit n mode hh cb :
 let k:=level n in let q:=lastTurn k in
 7<=k -> cb<=4*PK k+9 -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootFirst k (lin3e671_law.rootDate k) ->
 trailExit n mode hh cb -> 4<=turnsLeft (S n) hh ->
 childStopT n mode hh cb.
Proof.
 intros k q K7 C0 Lm First Ex U4. unfold childStopT. cbv zeta. fold k q.
 intros U h a t g R Fb TD Pay.
 destruct (Ex _ h a t g R Fb TD Pay) as (Eh & e0 & w & c & x & o1 & l1 & Run & Mg & Cc & Sz & I).
 fold k q in Run,Mg,Sz,I.
 split;[exact Eh|].
 rewrite <-Eh in U4.
 set (uu:=turnsLeft (S n) h) in *. set (P:=upperP k) in *. set (C:=lin3e671_law.rootDate k) in *.
 pose proof (turns_small n h) as U1. fold k uu in U1.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 pose proof (last_small k) as Ls. fold q in Ls.
 pose proof (older_count k q K7) as Oc.
 assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia).
 assert (Tq:S (q-C)<=P0K k+1) by lia.
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & _). cbv zeta in Len.
 assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (EL:limit P=(4*P+16)*(4*P+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P+16)*(4*P+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;ring).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 assert (Mu4:4*(PK k+3)<=uu*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 destruct (older_front k q (lastRear k U) x w c e0 K7 ltac:(rewrite Len;exact Lm) ltac:(lia)
   ltac:(fold P;rewrite EL;clear -Sz M1 Oc Q2 Ls EK C0;lia) Cc Mg) as (e1 & o2 & l2 & Run2 & Rw1 & I2).
 fold P in Rw1. rewrite Len in Rw1.
 assert (Mb0:markerAt 2 C<=P0K k).
 { exact (proj1 (proj2 (lin3w14_rewind.root_sweep k K7 Lm First))). }
 set (L:=wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q) in *.
 assert (Lq:L<=q) by lia.
 destruct (root_walk_19 k U (exitF x) (w+L-(match x with XV=>1 | _=>0 end)) e1 K7 Lm First
   ltac:(clear -Sz Mu4 EK Big Lm;destruct x;lia)
   ltac:(fold P q C L;rewrite EL;clear -Sz M1 M2 Mb0 Lq Ls EK C0;destruct x;cbn [exitF];lia) Rw1)
   as (Cq & Mb & _ & o3 & l3 & e & y & Path & End & Y & I3).
 fold P C q L in End,Y,Cq.
 split;[exact Cq|].
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Path))|].
 split;[exact End|].
 split;[clear -Y Sz Lm;destruct x;cbn [exitF] in Y;lia|].
 split;[clear -Y Sz Lm Mb0;destruct x;cbn [exitF] in Y;lia|].
 rewrite I,I2,I3. reflexivity.
Qed.
Theorem child_stopT_two n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 4<=turnsLeft (S n) (19+4*q) ->
 rootFirst k (lin3e671_law.rootDate k) ->
 childStopT n CrossTwo (19+4*q) (2*PK k+4).
Proof.
 intros k q K7 K4 Stop Ar U4 First. unfold childStopT. cbv zeta. fold k q.
 intros U h a t g R Fb TD Pay.
 assert (Eh:h=19+4*q).
 { pose proof TD as (_ & s0 & m0 & _ & Rest). cbv zeta in Rest. destruct Rest as (Hh & _). lia. }
 subst h. split;[reflexivity|].
 destruct (lin3xs6_z_v19_ctwo.child_older_two n q (lastRear k U) (19+4*q) a t g R Fb K7 K4 (room_to_cross n K7)
   (lin3f19_count.rows_count n K7) eq_refl Stop Ar U4 TD Pay) as (e0 & w & o1 & l1 & Run & Mg & Sz & Oc & T1 & Sm & I).
 fold k q in Run,Mg,Sz,Oc,I,Sm.
 assert (Lm:0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q).
 { apply (lin3i09_last.two_marker k q K7 eq_refl).
   unfold chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;
     try discriminate). lia. }
 set (uu:=turnsLeft (S n) (19+4*q)) in *. set (P:=upperP k) in *. set (C:=lin3e671_law.rootDate k) in *.
 set (b:=lastSide false uu) in *.
 pose proof (count_small n) as Cs. fold k in Cs.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _).
 assert (OM:1<=offM false uu<=2) by (unfold offM;destruct (Nat.even uu);lia).
 assert (U1:uu<=P0K k) by lia. assert (U2:t<=P0K k) by lia.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia).
 assert (Tq:S (q-C)<=P0K k+1) by lia.
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & _). cbv zeta in Len. rewrite Len in Sz,Oc.
 assert (Mb0:markerAt 2 C<=P0K k).
 { exact (proj1 (proj2 (lin3w14_rewind.root_sweep k K7 Lm First))). }
 set (L:=wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q) in *.
 assert (EK:PK k=2*P0K k+2) by reflexivity.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (EL:limit P=(4*P+16)*(4*P+16)) by (unfold limit;apply Nat.pow_2_r).
 pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
 pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
 assert (Sq:P0K k*(PK k+3)=2*(P0K k*P0K k)+5*P0K k) by (rewrite EK;ring).
 assert (Sq2:(P0K k+1)*(P+3)=8*(P0K k*P0K k)+27*P0K k+19) by (rewrite EP,EK;ring).
 assert (Sq3:(4*P+16)*(4*P+16)=1024*(P0K k*P0K k)+5*(1024*P0K k)+80*80) by (rewrite EP,EK;ring).
 rewrite Sq in M1. rewrite Sq2 in M2. rewrite Sq3 in EL.
 destruct (root_walk_19 k U false w e0 K7 Lm First
   ltac:(clear -Sz EK Big;destruct b;lia)
   ltac:(fold P q C L;rewrite EL;clear -Sz M1 M2 Mb0 Oc Q2 Ls EK U2 OM;destruct b;lia) Mg)
   as (Cq & Mb & _ & o3 & l3 & e & y & Path & End & Y & I3).
 fold P C q L in End,Y,Cq.
 split;[exact Cq|].
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|].
 split;[exact End|].
 split;[clear -Y Sz T1 OM;destruct b;lia|].
 split;[clear -Y Sz Sm Cs Mb0 OM U4;destruct b;lia|].
 rewrite I,I3. reflexivity.
Qed.
Theorem stopH_of_T n mode hh cb :
 let k:=level n in
 rootFirst k (lin3e671_law.rootDate k) -> ~tightRoot k -> childStopT n mode hh cb -> childStopH n mode hh cb.
Proof.
 intros k First Nt Pass. unfold childStopH. cbv zeta. fold k.
 intros U h a t g R Fb u m base Seed TD Pay.
 unfold seedAt in Seed. cbv zeta in Seed.
 destruct (first_dec k (lin3e671_law.rootDate k)) as [X|NF];[|contradiction].
 injection Seed as Eu _ <-. rewrite <-Eu.
 destruct (Pass U h a t g R Fb TD Pay) as (Eh & Cq & e & y & obj & len & Run & [Rw|[Ti _]] & Low & Up & I);[|contradiction].
 split;[exact Eh|]. split;[exact (le_n _)|]. split;[exact Cq|].
 exists e,y,obj,len. split;[exact Run|]. split;[exact Rw|]. split;[exact Low|]. split;[exact Up|exact I].
Qed.
