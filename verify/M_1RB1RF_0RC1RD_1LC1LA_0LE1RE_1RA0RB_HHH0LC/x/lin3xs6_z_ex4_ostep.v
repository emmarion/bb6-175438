(* lin3xs6_z_ex4_ostep: lin3ex4_ostep WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3ex4_ostep. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e112_cls lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e41_tow lin3e584_row lin3e690_price lin3e699_guard lin3e714_train lin3xs6_z_e714_train lin3e756_wide lin3e769_width lin3e785_join lin3e786_test lin3ex4_ostop lin3xs6_z_ex4_ostop lin3f02_site lin3f27_link lin3xs6_z_f27_link lin3f49_tail lin3f81_top lin3xs6_z_f81_top lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i22_rear lin3i30_ice lin3i30_top lin3xs6_z_i30_top lin3r_rules lin3v17_cstep lin3v19_floor lin3v22_cap lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3v23_size lin3w37_chain lin3xs6_z_w37_chain lin3w56_size lin3x04_size lin3x05_face lin3xs6_z_x05_face lin3x05_site lin3z07_cap.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide lin3f02_site.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e41_tow lin3e223_place lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e35_kap lin3e699_guard.
From L3 Require Import lin3f02_site lin3e112_cls lin3e714_train lin3xs6_z_e714_train.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3f49_tail lin3e584_row lin3e786_test lin3e112_cls.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e112_cls lin3f02_site lin3f27_link lin3xs6_z_f27_link lin3f49_tail lin3i30_top lin3xs6_z_i30_top lin3v17_cstep.
From L3 Require Import lin3ex4_ostep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Theorem child_stepOX lowa lowb n0 z (TD:tailRel) hh rc cb mg3 fr3 fo ws yhi res (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let Ct:=Pnx (dP (lin3e584_row.profile k (S z+(k-7-z)))) in
 k=z+7 -> k mod 4=0 -> 1<=z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> lin3x05_site.occCase k ->
 lin3ex4_ostop.siteLawOX n TD ->
 lin3xs6_z_w37_chain.childHeadX lowa lowb n TD hh rc cb mg3 fr3 ->
 lin3xs6_z_w37_chain.childRowsW lowa lowb n z hh cb mg3 fr3 fo yhi ws ->
 yhi+2*Ct+4<=lin3e714_train.limit (S Ct) ->
 (forall t u r kd hd y len,WkI n z t u -> lin3xs6_z_v23_chain.endSizeR lowa lowb n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len ->
   3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_v23_chain.childOutR lowa lowb n z hh rc cb res dst.
Proof.
 intros n k q Ct Ek K4 Z1 EP S2 RC Law Head Rows Lim Lo Start Nx.
 assert (K7:7<=k) by lia.
 destruct Nx as [(b & v & T & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner).
   { unfold lin3e769_width.outputRoute. destruct z as [|z'];[lia|reflexivity]. }
   rewrite Zo in W.
   destruct (lin3x05_face.entry_to_occ n b v _ _ z Inner src W EP S2 RC)
     as (c & R & U & edge & _ & Data & _ & Site & Reach).
   destruct (Law U edge Site) as (dst0 & Run & End). fold k q in End.
   destruct (lin3f49_tail.short_v k b v _ z Inner R U ltac:(discriminate) Data) as (_ & Stb & Seen).
   destruct (lin3xs6_z_w37_chain.child_endX lowa lowb n TD hh rc cb mg3 fr3 fo ws b v _ z yhi res R U dst0 K7 K4 Head Rows Lim Stb
     (seen_free _ _ _ _ Seen) (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Reach Run)) End
     (fun kd hd y len H=>Lo b v _ kd hd y len (or_introl Bv) H)) as (dst & Run2 & _ & Fin).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach (progress_trans _ _ _ _ Run Run2))|].
   refine (end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2).
   eexists b,v,_. exact (conj (or_introl Bv) (conj H1 H2)).
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   destruct (lin3x05_face.entry_to_occ_ice n true u _ _ z Inner src W EP' S2 RC)
     as (c & R & U & edge & _ & Data & _ & Site & Reach).
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (Law U edge Site) as (dst0 & Run & End). fold k q in End.
   destruct (lin3i14_f49_tail.short_v k true u _ z Inner R U ltac:(discriminate) Data)
     as (_ & Stb & (w & w' & EU & ER & _ & Ex)).
   pose proof (lin3i30_ice.ice_stable_orig u _ k z R (lin3i30_ice.ice_positive _ _ _ _ _ _ W) Ek Stb) as St0.
   assert (WI:WkI n z true (S u)) by (right;split;[reflexivity|exists u;split;[reflexivity|exact Af]]).
   destruct (lin3xs6_z_w37_chain.child_endX lowa lowb n TD hh rc cb mg3 fr3 fo ws true (S u) _ z yhi res R U dst0 K7 K4 Head Rows Lim St0
     (ex_intro _ w (ex_intro _ w' (conj EU (conj ER Ex))))
     (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Reach Run)) End
     (fun kd hd y len H=>Lo true (S u) _ kd hd y len WI H)) as (dst & Run2 & _ & Fin).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach (progress_trans _ _ _ _ Run Run2))|].
   refine (end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2).
   eexists true,(S u),_. exact (conj WI (conj H1 H2)).
Qed.
Theorem child_step_sizedOX lowa lowb n0 z (TD:tailRel) hh rc cb mg3 fr3 fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=3*P+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> lin3x05_site.occCase k ->
 lin3ex4_ostop.siteLawOX n TD ->
 lin3xs6_z_w37_chain.childHeadX lowa lowb n TD hh rc cb mg3 fr3 ->
 lin3xs6_z_w37_chain.childRowsW lowa lowb n z hh cb mg3 fr3 fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lowa lowb n z hh rc cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh EP S2 RC Law Head Rows Start Nx.
 destruct (lin3f02_site.four_single n K4) as (Ev & _).
 pose proof (proj1 Rows) as E.
 destruct (lin3v23_size.child_floor_stepR lowa lowb n z hh rc cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (lin3xs6_z_w37_chain.rows_yhiW lowa lowb n z hh cb mg3 fr3 fo yhi ws Rows) as Rows2.
 pose proof (lin3z07_cap.limit_room n z Ek E) as Lim.
 destruct (child_stepOX lowa lowb n0 z TD hh rc cb mg3 fr3 fo ws (lin3v22_cap.yhiOf n z) (lin3v19_floor.resOf n) src Ek K4 Z1 EP S2 RC
   Law Head Rows2 Lim Lo Start Nx) as (dst & Run & Out).
 exists dst. split;[exact Run|]. split;[exact Out|]. split;[exact Band|].
 split.
 - exact (lin3x04_size.hand_factsR36 lowa lowb n z hh rc cb Ek Ev E Hh C0 Rc).
 - intros kd hd y len H. exact (lin3x04_size.hand_winR36 lowa lowb n z hh rc cb kd hd y len Ek Ev E Hh C0 Rc H).
Qed.
Theorem child_step_sizedOX6 lowa lowb n0 z (TD:tailRel) hh rc cb mg3 fr3 fo ws yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=6*P+18 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> lin3x05_site.occCase k ->
 lin3ex4_ostop.siteLawOX n TD ->
 lin3xs6_z_w37_chain.childHeadX lowa lowb n TD hh rc cb mg3 fr3 ->
 lin3xs6_z_w37_chain.childRowsW lowa lowb n z hh cb mg3 fr3 fo yhi ws ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ lin3xs6_z_v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lowa lowb n z hh rc cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh EP S2 RC Law Head Rows Start Nx.
 destruct (lin3f02_site.four_single n K4) as (Ev & _).
 pose proof (proj1 Rows) as E.
 destruct (lin3v23_size.child_floor_stepR lowa lowb n z hh rc cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (lin3xs6_z_w37_chain.rows_yhiW lowa lowb n z hh cb mg3 fr3 fo yhi ws Rows) as Rows2.
 pose proof (lin3z07_cap.limit_room n z Ek E) as Lim.
 destruct (child_stepOX lowa lowb n0 z TD hh rc cb mg3 fr3 fo ws (lin3v22_cap.yhiOf n z) (lin3v19_floor.resOf n) src Ek K4 Z1 EP S2 RC
   Law Head Rows2 Lim Lo Start Nx) as (dst & Run & Out).
 exists dst. split;[exact Run|]. split;[exact Out|]. split;[exact Band|].
 split.
 - exact (lin3w56_size.hand_factsR6 lowa lowb n z hh rc cb Ek Ev E Hh C0 Rc).
 - intros kd hd y len H. exact (lin3w56_size.hand_winR6 lowa lowb n z hh rc cb kd hd y len Ek Ev E Hh C0 Rc H).
Qed.
