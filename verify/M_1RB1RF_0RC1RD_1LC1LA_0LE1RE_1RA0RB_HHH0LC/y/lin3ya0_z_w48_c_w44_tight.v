(* lin3ya0_z_w48_c_w44_tight: lin3w48_c_w44_tight, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_token lin3e709_walk lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e787_visit lin3e83_law lin3f01_guard lin3f01_site lin3f03_guard lin3f11_child lin3f11_walk lin3xs6_z_f11_walk lin3f16_older lin3xs6_z_f16_older lin3f19_count lin3f27_link lin3xs6_z_f27_link lin3f79_base lin3f80_f16_older lin3xs6_z_f80_f16_older lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w14_rewind lin3xs6_z_w14_rewind lin3w14_stop lin3xs6_z_w14_stop lin3w23_marker lin3w24_tight lin3xs6_z_w24_tight lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w17_step lin3ya0_z_w48_c_w17_step lin3w48_c_w24_two lin3ya0_z_w48_c_w24_two lin3w48_c_w39_tight lin3ya0_z_w48_c_w39_tight lin3x04_site.
From L3 Require Import lin3e785_join lin3e786_test lin3f03_guard lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e35_kap lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e714_train lin3xs6_z_e714_train lin3e715_saved.
Import ListNotations.
From L3 Require Import lin3e259_index lin3e695_law.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3e715_saved lin3e695_law lin3e671_law.
From L3 Require Import lin3e668_law lin3e786_switch.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e787_visit lin3e786_switch lin3e223_place lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard.
From L3 Require Import lin3e705_end lin3e709_walk lin3f01_site lin3f01_guard lin3f03_guard lin3f11_walk lin3xs6_z_f11_walk lin3e659_bound lin3e787_visit lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f11_child lin3f16_older lin3xs6_z_f16_older lin3e696_law lin3e695_law lin3e715_saved lin3f19_count.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3e653_start.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3x04_site.
From L3 Require Import lin3w14_stop lin3xs6_z_w14_stop.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w44_tight.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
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
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Open Scope nat_scope.
Theorem child_stopT_four n :
 let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootFirst k (lin3e671_law.rootDate k) ->
 childStopT n CrossFour (21+4*q) (4*PK k+9).
Proof.
 intros k q K7 K4 Stop Ar Lm First. unfold childStopT. cbv zeta. fold k q.
 intros U h a t g R Fb TD Pay.
 assert (Eh:h=21+4*q).
 { pose proof TD as (_ & s0 & m0 & _ & Rest). cbv zeta in Rest. destruct Rest as (Hh & _). lia. }
 subst h. split;[reflexivity|].
 destruct (four_series n q (lastRear k U) (21+4*q) a t g R (room_to_cross n K7) (lin3f19_count.rows_count n K7) Stop Ar TD Pay)
   as (_ & T1 & Sm).
 destruct (lin3xs6_z_f80_f16_older.child_before_rows n U (21+4*q) a t g R Fb K7 K4 (lin3f19_count.rows_count n K7) Stop Ar TD Pay)
   as (e0 & w & o1 & l1 & Run & Mg & Sz & Oc & I).
 fold k q in Run,Mg,Sz,Oc,I,Sm.
 set (uu:=turnsLeft (S n) (21+4*q)) in *. set (P:=upperP k) in *. set (C:=lin3e671_law.rootDate k) in *.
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
 destruct (root_walk_19 k U true w e0 K7 Lm First
   ltac:(clear -Sz EK Big;destruct b;lia)
   ltac:(fold P q C L;rewrite EL;clear -Sz M1 M2 Mb0 Oc Q2 Ls EK U2 OM;destruct b;lia) Mg)
   as (Cq & Mb & _ & o3 & l3 & e & y & Path & End & Y & I3).
 fold P C q L in End,Y,Cq.
 split;[exact Cq|].
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|].
 split;[exact End|].
 split;[clear -Y Sz T1 OM;destruct b;lia|].
 split;[clear -Y Sz U2 Mb0 OM;destruct b;lia|].
 rewrite I,I3. reflexivity.
Qed.
Theorem child_step_four_T0 n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 chooseStop k q=CrossFour -> tailArith k q CrossFour ->
 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q ->
 rootFirst k C -> 12<=C -> C+3<=q ->
 C mod 4=0 -> secondToll k=true ->
 lin3w24_tight.secondEndsP n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (3*P+9) (4*PK k+9) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (3*P+9) (4*PK k+9).
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc EP S2 RC Cs Ta Lm Rfi C12 Cq3 Ph St SE Dec Start Nx.
 assert (K7:7<=k) by lia.
 assert (Tg:lin3f01_site.tailGuard n q CrossFour).
 { pose proof (lin3f03_guard.last_four n K7) as G. cbv zeta in G. fold k q in G. rewrite Cs in G.
   exact (G (lin3f03_guard.arith_four k q CrossFour Ta)). }
 assert (PKb:422<=PK k).
 { destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _). unfold PK. lia. }
 assert (C0:33<=4*PK k+9<=4*PK k+9) by lia.
 assert (Hh:8*q+36<=2*(21+4*q)<=8*q+42) by lia.
 exact (lin3ya0_z_w48_c_w39_tight.child_step_genT0 n0 z CrossFour (21+4*q) (4*PK k+9) src Ek K4 Z1 Zc C0 Hh EP S2 RC
   (lin3x04_site.site_law_guard n CrossFour K7 K4 Cs Tg)
   (child_stopT_four n K7 K4 Cs Ta Lm Rfi) Rfi C12 Cq3 Ph St SE Dec Start Nx).
Qed.
Theorem child_level_step_fourT0 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossFour -> lin3f01_guard.tailArith k q lin3e787_stop.CrossFour -> (64<=pK k)%Z ->
 lin3e695_law.rootFirst k C -> 12<=C -> C+3<=q -> C mod 4=0 ->
 pK k=X -> Z.of_nat (lin3e668_law.finalCall C)=F ->
 lin3ya0_z_w48_c_w24_two.paidT k X F U2=true -> lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true -> lin3w48_c_w14_facts.childT k U4 us z=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (3*P+9) (4*PK k+9) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (3*P+9) (4*PK k+9).
Proof.
 intros n k q P C Ek K4 Z1 Zc Stop Ar Pk First C12 Cq3 M0 EX EF Tp T Ct Last Start Nx.
 assert (K7:7<=k) by (clear - Ek;lia).
 destruct (lin3ya0_z_w48_c_w24_two.paid_facts k X F U2 K7 EX EF Tp) as (E2 & St & S2 & Ends).
 exact (child_step_four_T0 n0 z src Ek K4 Z1 Zc
   (lin3ya0_z_w48_c_w17_rest.level_entry k z X U2 U3 U4 us K7 Ek EX E2 T) S2 (or_introl First) Stop Ar (lin3w23_marker.last_marker k K7 Pk)
   First C12 Cq3 M0 St Ends (lin3ya0_z_w48_c_w17_step.child_dec_rest n z X U2 U3 U4 us Ek K7 EX E2 T Ct _ Last) Start Nx).
Qed.
End WidthS.
