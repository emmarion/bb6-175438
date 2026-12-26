From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e112_cls lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e699_guard lin3e707_token lin3e714_train lin3e729_caller lin3e756_wide lin3e769_width lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3f01_guard lin3f01_site lin3f02_site lin3f03_guard lin3f18_sweep lin3f27_fold lin3f27_link lin3f49_tail lin3f81_top lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i22_rear lin3i30_ice lin3i30_top lin3r_rules lin3v17_cstep lin3v19_floor lin3v19_hbot lin3v22_cap lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_size lin3w07_pair lin3x04_site lin3x04_size lin3x04_stop lin3z07_cap.
From L3 Require Import lin3e785_join lin3e786_test lin3f03_guard lin3e756_wide lin3f02_site.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e35_kap lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e695_law lin3e671_law lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e668_law lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f01_site lin3f01_guard lin3f02_site lin3f03_guard lin3e112_cls lin3e659_bound lin3e504_hist lin3e714_train lin3e707_token lin3e696_law lin3e695_law lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3e729_caller lin3f27_link lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f49_tail lin3e584_row lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e112_cls lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f27_link lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3e112_cls lin3f02_site lin3f27_link lin3f49_tail lin3i30_top lin3v17_cstep lin3v19_hbot lin3x04_site.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Theorem child_stepL lowa lowb n0 z mode hh rc cb mg3 fr3 fo yhi res (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let Ct:=Pnx (dP (lin3e584_row.profile k (S z+(k-7-z)))) in
 k=z+7 -> k mod 4=0 -> 1<=z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 siteLaw n mode ->
 lin3v23_chain.childHead lowa lowb n mode hh rc cb mg3 fr3 ->
 lin3v23_chain.childRowsR lowa lowb n z hh cb mg3 fr3 fo yhi ->
 yhi+2*Ct+4<=lin3e714_train.limit (S Ct) ->
 (forall t u r kd hd y len,WkI n z t u -> lin3v23_chain.endSizeR lowa lowb n hh rc cb t u r z kd hd y /\ lin3f81_top.lenAt n z y len ->
   3*lin3e112_cls.qE (S n)+24<=y /\ res+21<=y) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ lin3v23_chain.childOutR lowa lowb n z hh rc cb res dst.
Proof.
 intros n k q Ct Ek K4 Z1 EP S2 RC Law Head Rows Lim Lo Start Nx.
 assert (K7:7<=k) by lia.
 destruct Nx as [(b & v & T & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner).
   { unfold lin3e769_width.outputRoute. destruct z as [|z'];[lia|reflexivity]. }
   rewrite Zo in W.
   destruct (lin3f49_tail.entry_to_site_v n b v _ _ z Inner src W EP S2 RC)
     as (c & R & U & site & mid & root & edge & _ & _ & _ & _ & Tail & Data & _ & _ & _ & _ & _ & Site & Reach).
   destruct (Law U edge Site) as (dst0 & Run & End). fold k q in End.
   destruct (lin3f49_tail.short_v k b v _ z Inner R U ltac:(discriminate) Data) as (_ & Stb & Seen).
   destruct (lin3v23_chain.child_endR lowa lowb n mode hh rc cb mg3 fr3 fo b v _ z yhi res R U dst0 K7 K4 Head Rows Lim Stb
     (seen_free _ _ _ _ Seen) (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Reach Run)) End
     (fun kd hd y len H=>Lo b v _ kd hd y len (or_introl Bv) H)) as (dst & Run2 & _ & Fin).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach (progress_trans _ _ _ _ Run Run2))|].
   refine (end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2).
   eexists b,v,_. exact (conj (or_introl Bv) (conj H1 H2)).
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   destruct (lin3i14_f49_tail.entry_to_site_v n true u _ _ z Inner src W EP' S2 RC)
     as (c & R & U & site & mid & root & edge & _ & _ & _ & _ & Tail & Data & _ & _ & _ & _ & _ & Site & Reach).
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (Law U edge Site) as (dst0 & Run & End). fold k q in End.
   destruct (lin3i14_f49_tail.short_v k true u _ z Inner R U ltac:(discriminate) Data)
     as (_ & Stb & (w & w' & EU & ER & _ & Ex)).
   pose proof (lin3i30_ice.ice_stable_orig u _ k z R (lin3i30_ice.ice_positive _ _ _ _ _ _ W) Ek Stb) as St0.
   assert (WI:WkI n z true (S u)) by (right;split;[reflexivity|exists u;split;[reflexivity|exact Af]]).
   destruct (lin3v23_chain.child_endR lowa lowb n mode hh rc cb mg3 fr3 fo true (S u) _ z yhi res R U dst0 K7 K4 Head Rows Lim St0
     (ex_intro _ w (ex_intro _ w' (conj EU (conj ER Ex))))
     (progress_trans _ _ _ _ Start (progress_trans _ _ _ _ Reach Run)) End
     (fun kd hd y len H=>Lo true (S u) _ kd hd y len WI H)) as (dst & Run2 & _ & Fin).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach (progress_trans _ _ _ _ Run Run2))|].
   refine (end_state_mono _ _ _ _ _ _ Fin). intros kd hd y len (H1 & H2).
   eexists true,(S u),_. exact (conj WI (conj H1 H2)).
Qed.
Theorem child_step_sizedL lowa lowb n0 z mode hh rc cb mg3 fr3 fo yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=3*P+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 siteLaw n mode ->
 lin3v23_chain.childHead lowa lowb n mode hh rc cb mg3 fr3 ->
 lin3v23_chain.childRowsR lowa lowb n z hh cb mg3 fr3 fo yhi ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lowa lowb n z hh rc cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh EP S2 RC Law Head Rows Start Nx.
 destruct (lin3f02_site.four_single n K4) as (Ev & _).
 pose proof (proj1 Rows) as E.
 destruct (lin3v23_size.child_floor_stepR lowa lowb n z hh rc cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (lin3v23_chain.rows_yhiR lowa lowb n z hh cb mg3 fr3 fo yhi Rows) as Rows2.
 pose proof (lin3z07_cap.limit_room n z Ek E) as Lim.
 destruct (child_stepL lowa lowb n0 z mode hh rc cb mg3 fr3 fo (lin3v22_cap.yhiOf n z) (lin3v19_floor.resOf n) src Ek K4 Z1 EP S2 RC
   Law Head Rows2 Lim Lo Start Nx) as (dst & Run & Out).
 exists dst. split;[exact Run|]. split;[exact Out|]. split;[exact Band|].
 split.
 - exact (lin3x04_size.hand_factsR36 lowa lowb n z hh rc cb Ek Ev E Hh C0 Rc).
 - intros kd hd y len H. exact (lin3x04_size.hand_winR36 lowa lowb n z hh rc cb kd hd y len Ek Ev E Hh C0 Rc H).
Qed.
Theorem child_step_genZL n0 z mode hh cb (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 siteLaw n mode ->
 childStopH n mode hh cb -> rootFirst k C -> 12<=C -> C+3<=q ->
 (C mod 4=0 \/ C mod 4=1 /\ 0<wideMarker d r2 m) -> secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb.
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc C0 Hh EP S2 RC Law Pass Rfi C12 Cq3 Ph St SE Dec Start Nx.
 assert (Head:lin3v23_chain.childHead lin3v23_rows.lowaS lin3v23_head.lowbZ n mode hh (3*P+9) cb (21+botMg v)%Z (botFront FE v)).
 { destruct Ph as [Ph|(Ph & Wp)].
   - exact (lin3v23_head.head_low n z mode hh cb FE Ek C0 Pass Rfi C12 Cq3 (or_introl (conj Ph eq_refl)) St SE).
   - exact (lin3v23_head.head_low n z mode hh cb FV Ek C0 Pass Rfi C12 Cq3 (or_intror (conj Ph (conj eq_refl Wp))) St SE). }
 pose proof (botMg_bound v) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb Ek ltac:(fold k q;lia)) as LF.
 pose proof (lin3v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb (21+botMg v)%Z (botFront FE v) Ek ltac:(lia) LF Zc Dec) as Rows.
 exact (child_step_sizedL _ _ n0 z mode hh (3*P+9) cb _ _ _ _ src Ek K4 Z1 (proj2 C0) (le_n _) Hh EP S2 RC Law
   Head Rows Start Nx).
Qed.
Theorem child_step_gen4L n0 z mode hh rc cb (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 let v:=returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 siteLaw n mode -> childStopH n mode hh cb -> childRootH n rc cb -> secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh rc cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh rc cb.
Proof.
 intros n k q v Ek K4 Z1 Zc C0 Hh EP S2 RC Law Pass Root St SE Dec Start Nx.
 assert (K7:7<=k) by lia.
 pose proof (lin3w07_pair.child_second_any n z Ek SE) as Sec.
 pose proof (lin3v23_rows.head_std n mode hh rc cb _ _ K7 C0 Pass Root St Sec) as Head.
 pose proof (botMg_bound v) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh cb Ek ltac:(fold k q;lia)) as LF.
 pose proof (lin3v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_rows.lowbS n z hh cb (21+botMg v)%Z (botFront FE v) Ek ltac:(lia) LF Zc Dec) as Rows.
 pose proof (proj2 (proj1 (proj2 Root))) as Rc. cbv zeta in Rc.
 exact (child_step_sizedL _ _ n0 z mode hh rc cb _ _ _ _ src Ek K4 Z1 (proj2 C0) ltac:(unfold k,n in *;lia) Hh EP S2 RC Law
   Head Rows Start Nx).
Qed.
Lemma pk_big k : 7<=k -> 422<=PK k.
Proof. intro K. destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _). unfold PK. lia. Qed.
Theorem child_step_one_low n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 chooseStop k q=CrossOne -> tailArith k q CrossOne -> 0<wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q -> seedGap k ->
 rootFirst k C -> 12<=C -> C+3<=q -> (C mod 4=0 \/ C mod 4=1 /\ 0<wideMarker d r2 m) -> secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (18+4*q) (3*P+9) (PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (18+4*q) (3*P+9) (PK k+4).
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc EP S2 RC Cs Ta Lm Sg Rfi C12 Cq3 Ph St SE Dec Start Nx.
 assert (K7:7<=k) by lia. pose proof (pk_big k K7) as PKb.
 assert (C0:33<=PK k+4<=4*PK k+9) by lia. assert (C1:32<=PK k+4) by lia.
 assert (Hh:8*q+36<=2*(18+4*q)<=8*q+42) by lia.
 assert (Tg:lin3f01_site.tailGuard n q CrossOne).
 { pose proof (lin3f03_guard.last_four n K7) as G. cbv zeta in G. fold k q in G. rewrite Cs in G.
   exact (G (lin3f03_guard.arith_four k q CrossOne Ta)). }
 pose proof (site_law_guard n CrossOne K7 K4 Cs Tg) as Law.
 exact (child_step_genZL n0 z CrossOne (18+4*q) (PK k+4) src Ek K4 Z1 Zc C0 Hh EP S2 RC Law
   (lin3x04_stop.child_stop_one n z Ek K4 Cs Ta Lm RC Sg) Rfi C12 Cq3 Ph St SE Dec Start Nx).
Qed.
