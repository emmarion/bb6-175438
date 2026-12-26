From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e35_kap lin3e41_tow lin3e437_six lin3e554_source lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e699_guard lin3e705_end lin3e707_token lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3f01_guard lin3f01_site lin3f02_site lin3f03_guard lin3f18_sweep lin3f27_fold lin3f27_link lin3i22_rear lin3i25_band lin3r_rules lin3v05_band lin3v08_fold lin3v15_turn lin3v17_lopen lin3v17_lsize lin3v19_floor lin3v19_hbot lin3v22_cap lin3v23_chain lin3v23_head lin3v23_rows lin3v23_size lin3w07_pair lin3z07_cap.
From L3 Require Import lin3e785_join lin3e786_test lin3f03_guard lin3e756_wide lin3f02_site.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e41_tow lin3e223_place lin3e659_bound lin3e671_law.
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
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3f02_site lin3f03_guard lin3e659_bound lin3e707_token lin3e696_law lin3e695_law lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3e729_caller lin3f27_link lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e785_join lin3e756_wide lin3f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e584_row lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end lin3f18_sweep.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3f27_link lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f02_site lin3f27_link lin3v19_hbot.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Lemma low_floorR lowa lowb n z hh cb :
 let k:=level n in let q:=lastTurn k in let D:=dP (lin3e584_row.profile k (S z)) in
 k=z+7 -> 2*hh<=8*q+42 -> 2*D+64<=lin3v23_chain.low10R lowa lowb n hh cb.
Proof.
 intros k q D K Hh.
 pose proof (lin3v19_floor.base_floor n z hh K Hh) as BF. cbv zeta in BF. fold k D in BF.
 destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & _ & _ & FL & _). cbv zeta in FL.
 unfold lin3v23_chain.low10R.
 match goal with |- _<=Nat.max ?a ?b =>
   pose proof (Nat.le_max_r a b) as MX;
   assert (BX:lin3v19_hbot.baseH n hh<=b) by (rewrite <-!Nat.add_assoc;apply Nat.le_add_r);
   revert MX BX;generalize (Nat.max a b),b end.
 intros mx bb MX BX. lia.
Qed.
Definition handOKR lowa lowb n z hh rc cb : Prop :=
 lin3i25_band.irrBand (S n) (lin3v19_floor.resOf n) /\
 lin3v17_lopen.handFacts (S n) (lin3v23_chain.childSizeR lowa lowb n z hh rc cb) /\
 (forall kd hd y len,lin3v23_chain.childSizeR lowa lowb n z hh rc cb kd hd y len -> exists v,y=S v /\ lin3v17_lsize.handWin (S n) v).
Theorem child_step_sizedR lowa lowb n0 z mode hh rc cb mg3 fr3 fo yhi (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 k=z+7 -> k mod 4=0 -> 1<=z -> cb<=4*PK k+9 -> rc<=3*P+9 -> 8*q+38<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k (lin3e671_law.rootDate k) ->
 chooseStop k q=mode -> lin3f01_site.tailGuard n q mode ->
 lin3v23_chain.childHead lowa lowb n mode hh rc cb mg3 fr3 ->
 lin3v23_chain.childRowsR lowa lowb n z hh cb mg3 fr3 fo yhi ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\ lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst /\
  handOKR lowa lowb n z hh rc cb.
Proof.
 intros n k q P Ek K4 Z1 C0 Rc Hh EP S2 RC Cs Guard Head Rows Start Nx.
 destruct (lin3f02_site.four_single n K4) as (Ev & _).
 pose proof (proj1 Rows) as E.
 destruct (lin3v23_size.child_floor_stepR lowa lowb n z hh rc cb Ek Ev ltac:(fold k q;lia)) as (Band & Lo).
 pose proof (lin3v23_chain.rows_yhiR lowa lowb n z hh cb mg3 fr3 fo yhi Rows) as Rows2.
 pose proof (lin3z07_cap.limit_room n z Ek E) as Lim.
 destruct (lin3v23_chain.child_stepR lowa lowb n0 z mode hh rc cb mg3 fr3 fo (lin3v22_cap.yhiOf n z) (lin3v19_floor.resOf n) src Ek K4 Z1 EP S2 RC Cs
   Guard Head Rows2 Lim Lo Start Nx) as (dst & Run & Out).
 exists dst. split;[exact Run|]. split;[exact Out|]. split;[exact Band|].
 split.
 - exact (lin3v23_size.hand_factsR lowa lowb n z hh rc cb Ek Ev E Hh C0 Rc).
 - intros kd hd y len H. exact (lin3v23_size.hand_winR lowa lowb n z hh rc cb kd hd y len Ek Ev E Hh C0 Rc H).
Qed.
Theorem child_step_genZ n0 z mode hh cb (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z -> 33<=cb<=4*PK k+9 -> 8*q+38<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 chooseStop k q=mode -> lin3f01_site.tailGuard n q mode ->
 childStopH n mode hh cb -> rootFirst k C -> 12<=C -> C+3<=q ->
 (C mod 4=0 \/ C mod 4=1 /\ 0<wideMarker d r2 m) -> secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb (lin3v19_floor.resOf n) dst /\
  handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb.
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc C0 Hh EP S2 RC Cs Guard Pass Rfi C12 Cq3 Ph St SE Dec Start Nx.
 assert (Head:lin3v23_chain.childHead lin3v23_rows.lowaS lin3v23_head.lowbZ n mode hh (3*P+9) cb (21+botMg v)%Z (botFront FE v)).
 { destruct Ph as [Ph|(Ph & Wp)].
   - exact (lin3v23_head.head_low n z mode hh cb FE Ek C0 Pass Rfi C12 Cq3 (or_introl (conj Ph eq_refl)) St SE).
   - exact (lin3v23_head.head_low n z mode hh cb FV Ek C0 Pass Rfi C12 Cq3 (or_intror (conj Ph (conj eq_refl Wp))) St SE). }
 pose proof (botMg_bound v) as B.
 pose proof (low_floorR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb Ek ltac:(fold k q;lia)) as LF.
 pose proof (lin3v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb (21+botMg v)%Z (botFront FE v) Ek ltac:(lia) LF Zc Dec) as Rows.
 exact (child_step_sizedR _ _ n0 z mode hh (3*P+9) cb _ _ _ _ src Ek K4 Z1 (proj2 C0) (le_n _) Hh EP S2 RC Cs Guard
   Head Rows Start Nx).
Qed.
Theorem child_step_four_low n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 chooseStop k q=CrossFour -> tailArith k q CrossFour -> seedGap k ->
 rootFirst k C -> 12<=C -> C+3<=q ->
 (C mod 4=0 \/ C mod 4=1 /\ 0<wideMarker d r2 m) -> secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (3*P+9) (4*PK k+9) (lin3v19_floor.resOf n) dst /\
  handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (21+4*q) (3*P+9) (4*PK k+9).
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc EP S2 RC Cs Ta Sg Rfi C12 Cq3 Ph St SE Dec Start Nx.
 assert (K7:7<=k) by lia.
 assert (Tg:lin3f01_site.tailGuard n q CrossFour).
 { pose proof (lin3f03_guard.last_four n K7) as G. cbv zeta in G. fold k q in G. rewrite Cs in G.
   exact (G (lin3f03_guard.arith_four k q CrossFour Ta)). }
 assert (U4:4<=turnsLeft (S n) (19+4*q)).
 { pose proof (lin3v15_turn.turns_four_any n z Ek) as U. unfold lin3v08_fold.uT in U. fold k q in U.
   unfold turnsLeft in *.
   refine (Nat.le_trans _ _ _ U (Nat.Div0.div_le_mono _ _ 2 _)). lia. }
 assert (PKb:422<=PK k).
 { destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _). unfold PK. lia. }
 assert (C0:33<=4*PK k+9<=4*PK k+9) by lia.
 assert (Hh:8*q+38<=2*(21+4*q)<=8*q+42) by lia.
 exact (child_step_genZ n0 z CrossFour (21+4*q) (4*PK k+9) src Ek K4 Z1 Zc C0 Hh EP S2 RC Cs Tg
   (child_stop_fourH n K7 K4 Cs Ta RC Sg) Rfi C12 Cq3 Ph St SE Dec Start Nx).
Qed.
