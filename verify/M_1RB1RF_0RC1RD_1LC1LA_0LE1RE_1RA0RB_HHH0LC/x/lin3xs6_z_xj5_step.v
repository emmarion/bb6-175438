(* lin3xs6_z_xj5_step: lin3xj5_step WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xj5_step. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e108_l1s lin3e112_cls lin3e112_join lin3e121_ind lin3e202_path lin3e20_zone lin3e218_space lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e37_lean lin3e38_lvl lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e584_row lin3e626_kind lin3e653_start lin3e659_bound lin3e663_drift lin3e663_rate lin3e668_law lin3e669_origin lin3e671_law lin3e690_price lin3e699_guard lin3e705_end lin3e706_join lin3e706_single lin3e707_token lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e719_rewind lin3e729_caller lin3e756_wide lin3e769_width lin3e785_join lin3e786_switch lin3e786_test lin3e91_chain lin3e93_sweep lin3e9_unit lin3f01_site lin3f02_site lin3f07_class lin3f07_parent lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f28_entry lin3f29_class lin3f29_tail lin3f30_class lin3f30_ten lin3f31_ten lin3xs6_z_f31_ten lin3f34_entry lin3f40_gap lin3f40_pay lin3xs6_z_f40_pay lin3f44_endv lin3f45_class lin3f49_data lin3f49_tail lin3f58_rear lin3f74_low lin3f77_gap lin3xs6_z_f77_gap lin3f79_base lin3f80_f17_row lin3xs6_z_f80_f17_row lin3f80_f74_low lin3xs6_z_f80_f74_low lin3f81_top lin3xs6_z_f81_top lin3f83_kind lin3xs6_z_f83_kind lin3f84_kind lin3xs6_z_f84_kind lin3f85_top lin3xs6_z_f85_top lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i22_rear lin3i30_ice lin3i30_top lin3xs6_z_i30_top lin3r_rules lin3v17_cstep lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v22_cap lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_rowt lin3xs6_z_v23_rowt lin3v23_size lin3w07_pair lin3xs6_z_w07_pair lin3x04_exits lin3xs6_z_x04_exits lin3x04_pass lin3xs6_z_x04_pass lin3x04_size lin3x05_face lin3xs6_z_x05_face lin3x05_guard lin3xs6_z_x05_guard lin3x05_one lin3x05_site lin3x05_word lin3xs6_z_x05_word lin3z07_cap.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide lin3f02_site.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e91_chain lin3e107_cfold lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e663_drift lin3e669_origin lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e259_index lin3e663_rate lin3e93_sweep.
From L3 Require Import lin3e719_rewind lin3e107_cfold lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e715_saved lin3e671_law lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e37_lean lin3e786_switch lin3e107_cfold lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3e107_cfold lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e786_switch lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e705_end lin3e91_chain lin3e699_guard lin3f01_site lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e107_cfold lin3f01_site lin3f02_site lin3e112_join lin3e112_cls lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e716_iter lin3e719_rewind lin3e504_hist lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3e715_saved lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row lin3e729_caller lin3e626_kind lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f29_tail lin3f30_ten lin3f34_entry lin3f31_ten lin3xs6_z_f31_ten lin3f49_tail lin3f49_data lin3e584_row lin3f30_class lin3e786_switch lin3e786_test lin3e705_end lin3e112_cls.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3e716_iter lin3e663_drift lin3e663_rate lin3f58_rear lin3f34_entry lin3f27_fold lin3e653_start.
From L3 Require Import lin3f40_gap lin3e626_kind lin3e112_cls lin3f02_site lin3f28_entry lin3f40_pay lin3xs6_z_f40_pay lin3f29_class lin3f30_class lin3f34_entry lin3f45_class lin3f49_data lin3f58_rear lin3f27_link lin3xs6_z_f27_link lin3f44_endv lin3f49_tail lin3f74_low lin3f77_gap lin3xs6_z_f77_gap lin3f31_ten lin3xs6_z_f31_ten lin3f85_top lin3xs6_z_f85_top lin3i30_top lin3xs6_z_i30_top lin3v17_cstep lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3x04_pass lin3xs6_z_x04_pass lin3x04_exits lin3xs6_z_x04_exits.
From L3 Require lin3w43_face lin3xs6_z_w43_face lin3x05_child lin3xs6_z_x05_child.
Import lin3x05_child lin3xs6_z_x05_child.
From L3 Require Import lin3xj5_step.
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
Local Opaque horizonX initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Open Scope nat_scope.
Local Notation occRear := lin3x05_site.occRear.
Local Notation rootDate := lin3e671_law.rootDate.
Section Low.
Variables lowa lowb : nat -> nat.
Local Notation low10R := (lin3xs6_z_v23_chain.low10R lowa lowb).
Local Notation endSizeR := (lin3xs6_z_v23_chain.endSizeR lowa lowb).
Local Notation childRowsR := (lin3xs6_z_v23_chain.childRowsR lowa lowb).
Local Notation childOutR := (lin3xs6_z_v23_chain.childOutR lowa lowb).
Theorem child_stepH n0 z mode hh rc cb mg3 fr3 fo yhi res (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let Ct:=Pnx (dP (lin3e584_row.profile k (S z+(k-7-z)))) in
 k=z+7 -> k mod 4=0 -> 1<=z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> lin3w43_face.enterOcc n ->
 siteLawO n mode ->
 childHeadO lowa lowb n mode hh rc cb mg3 fr3 ->
 childRowsR n z hh cb mg3 fr3 fo yhi ->
 yhi+2*Ct+4<=lin3e714_train.limit (S Ct) ->
 (forall t u r kd hd y len,WkI n z t u -> endSizeR n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len ->
   3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ childOutR n z hh rc cb res dst.
Proof.
 intros n k q Ct Ek K4 Z1 EP S2 RC Law Head Rows Lim Lo Start Nx.
 assert (K7:7<=k) by lia.
 destruct Nx as [(b & v & T & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner).
   { unfold lin3e769_width.outputRoute. destruct z as [|z'];[lia|reflexivity]. }
   rewrite Zo in W.
   destruct (lin3w43_face.entry_to_site n b v _ _ z Inner src W EP S2 RC)
     as (c & R & U & edge & _ & Data & _ & Site & Reach).
   destruct (Law U edge Site) as (dst0 & Run & End). fold k q in End.
   destruct (lin3f49_tail.short_v k b v _ z Inner R U ltac:(discriminate) Data) as (_ & Stb & Seen).
   destruct (child_endO lowa lowb n mode hh rc cb mg3 fr3 fo b v _ z yhi res R U dst0 K7 K4 Head Rows Lim Stb
     (seen_free _ _ _ _ Seen) (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Reach Run)) End
     (fun kd hd y len H=>Lo b v _ kd hd y len (or_introl Bv) H)) as (dst & Run2 & _ & Fin).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach (progress_trans _ _ _ _ Run Run2))|].
   refine (end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2).
   eexists b,v,_. exact (conj (or_introl Bv) (conj H1 H2)).
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   destruct (lin3w43_face.entry_to_site_ice n true u _ _ z Inner src W EP' S2 RC)
     as (c & R & U & edge & _ & Data & _ & Site & Reach).
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (Law U edge Site) as (dst0 & Run & End). fold k q in End.
   destruct (lin3i14_f49_tail.short_v k true u _ z Inner R U ltac:(discriminate) Data)
     as (_ & Stb & (w & w' & EU & ER & _ & Ex)).
   pose proof (lin3i30_ice.ice_stable_orig u _ k z R (lin3i30_ice.ice_positive _ _ _ _ _ _ W) Ek Stb) as St0.
   assert (WI:WkI n z true (S u)) by (right;split;[reflexivity|exists u;split;[reflexivity|exact Af]]).
   destruct (child_endO lowa lowb n mode hh rc cb mg3 fr3 fo true (S u) _ z yhi res R U dst0 K7 K4 Head Rows Lim St0
     (ex_intro _ w (ex_intro _ w' (conj EU (conj ER Ex))))
     (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Reach Run)) End
     (fun kd hd y len H=>Lo true (S u) _ kd hd y len WI H)) as (dst & Run2 & _ & Fin).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach (progress_trans _ _ _ _ Run Run2))|].
   refine (end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2).
   eexists true,(S u),_. exact (conj WI (conj H1 H2)).
Qed.
Theorem child_step_sizedH n0 z mode hh rc cb mg3 fr3 fo yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=3*P+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> lin3w43_face.enterOcc n ->
 siteLawO n mode ->
 childHeadO lowa lowb n mode hh rc cb mg3 fr3 ->
 childRowsR n z hh cb mg3 fr3 fo yhi ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ childOutR n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lowa lowb n z hh rc cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh EP S2 RC Law Head Rows Start Nx.
 destruct (lin3f02_site.four_single n K4) as (Ev & _).
 pose proof (proj1 Rows) as E.
 destruct (lin3v23_size.child_floor_stepR lowa lowb n z hh rc cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (lin3xs6_z_v23_chain.rows_yhiR lowa lowb n z hh cb mg3 fr3 fo yhi Rows) as Rows2.
 pose proof (lin3z07_cap.limit_room n z Ek E) as Lim.
 destruct (child_stepH n0 z mode hh rc cb mg3 fr3 fo (lin3v22_cap.yhiOf n z) (lin3v19_floor.resOf n) src Ek K4 Z1 EP S2 RC
   Law Head Rows2 Lim Lo Start Nx) as (dst & Run & Out).
 exists dst. split;[exact Run|]. split;[exact Out|]. split;[exact Band|].
 split.
 - exact (lin3x04_size.hand_factsR36 lowa lowb n z hh rc cb Ek Ev E Hh C0 Rc).
 - intros kd hd y len H. exact (lin3x04_size.hand_winR36 lowa lowb n z hh rc cb kd hd y len Ek Ev E Hh C0 Rc H).
Qed.
End Low.
Theorem child_step_genH n0 z mode hh cb (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> lin3w43_face.enterOcc n ->
 siteLawO n mode -> childStopO n mode hh cb -> C mod 4=1 -> 12<=C -> (lin3x05_guard.contact k<=4*4^Z.of_nat P)%Z -> C+4<=q ->
 secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb.
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc C0 Hh EP S2 RC Law Pass Mo L12 X4 Cq4 St SE Dec Start Nx.
 pose proof (head_occ n z mode hh cb Ek C0 Pass Mo L12 X4 Cq4 St SE) as Head.
 pose proof (botMg_bound v) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb Ek ltac:(fold k q;lia)) as LF.
 pose proof (lin3xs6_z_v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb (21+botMg v)%Z (botFront FE v) Ek ltac:(lia) LF Zc Dec) as Rows.
 exact (child_step_sizedH _ _ n0 z mode hh (3*P+9) cb _ _ _ _ src Ek K4 Z1 (proj2 C0) (le_n _) Hh EP S2 RC Law
   Head Rows Start Nx).
Qed.
