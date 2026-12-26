(* lin3ya0_z_w48_c_w39_tight: lin3w48_c_w39_tight, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e38_lvl lin3e437_six lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e699_guard lin3e705_end lin3e707_token lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e729_caller lin3e756_wide lin3e785_join lin3e786_fields lin3e786_switch lin3e786_test lin3e787_stop lin3e83_law lin3e93_sweep lin3f01_guard lin3f01_site lin3f03_guard lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f40_pay lin3xs6_z_f40_pay lin3f79_base lin3i06_rear lin3xs6_z_i06_rear lin3i08_join lin3i22_rear lin3r_rules lin3v05_end lin3v08_fold lin3xs6_z_v08_fold lin3v15_turn lin3xs6_z_v15_turn lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v22_root lin3xs6_z_v22_root lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w14_stop lin3xs6_z_w14_stop lin3w24_slot lin3xs6_z_w24_slot lin3w24_tight lin3xs6_z_w24_tight lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w17_step lin3ya0_z_w48_c_w17_step lin3w48_c_w24_two lin3ya0_z_w48_c_w24_two lin3x04_site lin3x04_step lin3xs6_z_x04_step.
From L3 Require Import lin3e785_join lin3e786_test lin3f03_guard lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e659_bound lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e695_law lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e695_law lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e786_fields lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e696_law lin3e671_law lin3e786_fields lin3e786_switch lin3e223_place lin3e83_law lin3e35_kap lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3f01_site lin3f01_guard lin3f03_guard lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f16_older lin3xs6_z_f16_older lin3e696_law lin3e695_law lin3e786_fields lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f03_guard lin3e705_end.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start.
From L3 Require Import lin3f40_pay lin3xs6_z_f40_pay lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot lin3x04_site.
From L3 Require Import lin3w14_stop lin3xs6_z_w14_stop.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w39_tight.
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
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Open Scope nat_scope.
Lemma root_bottom_T0 k U y e :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> 12<=C -> C mod 4=0 ->
 Pnx P+36<=y -> y+3*P+12<=limit P ->
 (margin 19 (p4 P) KE 0 y 3 e \/ tightRoot k /\ margin 19 (p4 P) KV 0 (S y) 3 e) ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\
  frontAt (19+1) (Pnx P) FE y' e' /\ y<=y'<=y+3*P+9 /\
  den (rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros C P K L12 M Y Lim [A|[_ A]].
 - exact (lin3xs6_z_v22_root.root_bottom_front k U 19 FE y e K L12 (or_introl (conj M eq_refl))
     ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y Lim A).
 - pose proof (lin3e671_law.root_date k K) as F. fold C in F.
   pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
   destruct (lin3v22_root.root_guard_zero2 k C K F L12 M) as (Bg & Mg & Fr). fold P in Bg.
   destruct (lin3xs6_z_w24_slot.slot_from_V 19 P _ y e ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia)
     ltac:(lia) (or_introl Bg) Y Lim A) as (obj & len & e' & y' & Run & End & W & Dn).
   rewrite Mg,Fr in End.
   exists obj,len,e',y'. split;[exact Run|]. split;[exact End|]. split;[exact W|].
   rewrite (lin3i08_join.bottom_slots k U). exact (Dn _).
Qed.
Local Opaque lin3e716_iter.rearAfter horizonX.
Local Transparent secondOut lin3e668_law.finalCall lin3e223_place.upperP.
Theorem head_low_T0 n z mode hh cb :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> 33<=cb<=4*PK k+9 -> childStopT n mode hh cb ->
 rootFirst k C -> 12<=C -> C+3<=q ->
 C mod 4=0 ->
 secondToll k=true -> lin3w24_tight.secondEndsP n ->
 lin3xs6_z_v23_chain.childHead lin3v23_rows.lowaS lin3v23_head.lowbZ n mode hh (3*P+9) cb (21+botMg v)%Z (botFront FE v).
Proof.
 intros k q C P d r2 m x v Kz C0 Pass First L12 Cq3 Ph Toll SE. set (fr':=FE).
 assert (K7:7<=k) by lia.
 destruct (lin3xs6_z_w24_tight.child_second_tight n z false Kz SE) as (R3 & Sec). cbv zeta in Sec. fold k C P d r2 m x v in R3,Sec.
 unfold lin3xs6_z_v23_chain.childHead. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 destruct (Pass U h a t g R Fb Td Pay) as (Eh & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I,Lt.
 set (uu:=turnsLeft (S n) h) in *.
 pose proof (turns_small n h) as U1. fold k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-C)<=P0K k+1) by lia.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F1'. change (976<=P) in F1'.
 assert (EP:P=4*PK k+8) by (unfold P,upperP,Pnx;lia).
 assert (E4:4*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F1' C0;unfold Pnx;lia).
 assert (Yhi:y+3*P+12<=limit P).
 { unfold limit. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1.
   pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2.
   assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
   clear -Up M1 M2 EP EK C0. nia. }
 destruct (root_bottom_T0 k U y e K7 L12 Ph Y4 Yhi Rw)
   as (o2 & l2 & e2 & y2 & Path & Mg & Wy & I2).
 fold C P in Mg,Wy,I2.
 pose proof (lin3xs6_z_i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg) as Mg21.
 assert (Cq:C<=P0K k) by lia.
 assert (Mc:m<=C) by (unfold m,finalCall;pose proof (Nat.Div0.mul_div_le (C-12) 4);lia).
 assert (Lim:y2+m<=limit (Pnx P)).
 { clear -Yhi Wy Mc Cq. unfold limit,P,upperP,Pnx,PK in *. rewrite Nat.pow_2_r in *. nia. }
 destruct (lin3xs6_z_v23_head.second_gaps_front 21 k C fr' y2 e2 ltac:(lia) K7 ltac:(lia) Lim Mg21) as (o3 & l3 & e3 & Path3 & Mg3 & Wm & I3).
 fold d r2 m x in Mg3,Wm,I3. fold P in Mg3.
 set (w:=wideMarker d r2 m) in *.
 pose proof (gapAdj_le fr' w) as Adj.
 assert (AF:afterGaps fr' w=FE) by reflexivity.
 rewrite AF in Mg3.
 assert (Y5:4*P+45<=y) by (clear -Low E4 C0;lia).
 assert (Y3:4*P+45<=y2+w-gapAdj fr' w<=limit P+P+2+m/2) by (clear -Y5 Wy Yhi Wm Adj;lia).
 destruct (Sec _ e3 Y3 Mg3) as (o4 & l4 & e4 & y4 & Run4 & M4 & W4 & D4).
 subst uu. rewrite Eh in Low,Up.
 split;[exact Eh|].
 exists e4,y4,(fun zz:side=>obj (o2 (o3 (o4 zz)))),(len+(l2+(l3+l4))).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path3 Run4)))|].
 split;[exact R3|]. split;[exact M4|].
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v23_rows.lowaS,lin3v23_head.lowbZ,baseH. cbv zeta. fold k q C P m x.
   split;[apply Nat.max_lub;[clear -Y3 W4;lia|clear -Low Wy Adj W4;lia]|clear -Y3 W4;lia]. }
 split;[unfold baseH;cbv zeta;fold k q C P;clear -Up Wy Wm Adj W4;lia|].
 rewrite I,I2. unfold secondOut. cbv zeta. rewrite Toll. rewrite I3. rewrite <-(D4 U). reflexivity.
Qed.
Theorem child_step_genT0 n0 z mode hh cb (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 siteLaw n mode ->
 childStopT n mode hh cb -> rootFirst k C -> 12<=C -> C+3<=q ->
 C mod 4=0 -> secondToll k=true ->
 lin3w24_tight.secondEndsP n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb.
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc C0 Hh EP S2 RC Law Pass Rfi C12 Cq3 Ph St SE Dec Start Nx.
 assert (Head:lin3xs6_z_v23_chain.childHead lin3v23_rows.lowaS lin3v23_head.lowbZ n mode hh (3*P+9) cb (21+botMg v)%Z (botFront FE v)).
 { exact (head_low_T0 n z mode hh cb Ek C0 Pass Rfi C12 Cq3 Ph St SE). }
 pose proof (botMg_bound v) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb Ek ltac:(fold k q;lia)) as LF.
 pose proof (lin3xs6_z_v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb (21+botMg v)%Z (botFront FE v) Ek ltac:(lia) LF Zc Dec) as Rows.
 exact (lin3xs6_z_x04_step.child_step_sizedL _ _ n0 z mode hh (3*P+9) cb _ _ _ _ src Ek K4 Z1 (proj2 C0) (le_n _) Hh EP S2 RC Law
   Head Rows Start Nx).
Qed.
Theorem child_step_two_T0 n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 rootFirst k C -> 12<=C -> C+3<=q ->
 C mod 4=0 -> secondToll k=true ->
 lin3w24_tight.secondEndsP n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (19+4*q) (3*P+9) (2*PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (19+4*q) (3*P+9) (2*PK k+4).
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc EP S2 RC Cs Ta Rfi C12 Cq3 Ph St SE Dec Start Nx.
 assert (K7:7<=k) by lia.
 assert (Tg:lin3f01_site.tailGuard n q CrossTwo).
 { pose proof (lin3f03_guard.last_four n K7) as G. cbv zeta in G. fold k q in G. rewrite Cs in G.
   exact (G (lin3f03_guard.arith_four k q CrossTwo Ta)). }
 assert (U4:4<=turnsLeft (S n) (19+4*q)).
 { pose proof (lin3v15_turn.turns_four_any n z Ek) as U. unfold lin3v08_fold.uT in U. fold k q in U.
   unfold turnsLeft in *.
   refine (Nat.le_trans _ _ _ U (Nat.Div0.div_le_mono _ _ 2 _)). lia. }
 assert (PKb:422<=PK k).
 { destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _). unfold PK. lia. }
 assert (C0:33<=2*PK k+4<=4*PK k+9) by lia.
 assert (Hh:8*q+36<=2*(19+4*q)<=8*q+42) by lia.
 exact (child_step_genT0 n0 z CrossTwo (19+4*q) (2*PK k+4) src Ek K4 Z1 Zc C0 Hh EP S2 RC
   (lin3x04_site.site_law_guard n CrossTwo K7 K4 Cs Tg)
   (child_stopT_two n K7 K4 Cs Ta U4 Rfi) Rfi C12 Cq3 Ph St SE Dec Start Nx).
Qed.
Theorem child_level_step_twoT0 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3f01_guard.tailArith k q lin3e787_stop.CrossTwo ->
 lin3e695_law.rootFirst k C -> 12<=C -> C+3<=q -> C mod 4=0 ->
 pK k=X -> Z.of_nat (lin3e668_law.finalCall C)=F ->
 lin3ya0_z_w48_c_w24_two.paidT k X F U2=true -> lin3ya0_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true -> lin3w48_c_w14_facts.childT k U4 us z=true ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (19+4*q) (3*P+9) (2*PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (19+4*q) (3*P+9) (2*PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Zc Stop Ar First C12 Cq3 M0 EX EF Tp T Ct Last Start Nx.
 assert (K7:7<=k) by (clear - Ek;lia).
 destruct (lin3ya0_z_w48_c_w24_two.paid_facts k X F U2 K7 EX EF Tp) as (E2 & St & S2 & Ends).
 exact (child_step_two_T0 n0 z src Ek K4 Z1 Zc
   (lin3ya0_z_w48_c_w17_rest.level_entry k z X U2 U3 U4 us K7 Ek EX E2 T) S2 (or_introl First) Stop Ar
   First C12 Cq3 M0 St Ends (lin3ya0_z_w48_c_w17_step.child_dec_rest n z X U2 U3 U4 us Ek K7 EX E2 T Ct _ Last) Start Nx).
Qed.
End WidthS.
