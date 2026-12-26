(* lin3xs6_z_w24_low: lin3w24_low WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w24_low. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e38_lvl lin3e437_six lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e699_guard lin3e705_end lin3e714_train lin3xs6_z_e714_train lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_seed lin3f10_guard lin3xs6_z_f10_guard lin3f16_older lin3xs6_z_f16_older lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3f79_base lin3i06_rear lin3xs6_z_i06_rear lin3i22_rear lin3r_rules lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v22_root lin3xs6_z_v22_root lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w24_tight lin3xs6_z_w24_tight lin3x04_site lin3x04_step lin3xs6_z_x04_step.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e659_bound lin3e671_law lin3e714_train lin3xs6_z_e714_train.
Import ListNotations.
From L3 Require Import lin3e695_law.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3e695_law lin3e671_law.
From L3 Require Import lin3e668_law lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard.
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
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e223_place lin3e35_kap lin3e705_end lin3e699_guard.
From L3 Require Import lin3e705_end lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e787_seed lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e696_law lin3e695_law.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e705_end.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3w24_low.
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
Local Notation FV := lin3f27_link.FV.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Local Opaque lin3e716_iter.rearAfter horizonX.
Local Transparent secondOut.
Theorem head_low_tight n z mode hh cb fr' :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=returnFields d r2 x in
 k=z+7 -> 33<=cb<=4*PK k+9 -> childStopH n mode hh cb ->
 rootFirst k C -> 12<=C -> C+3<=q ->
 (C mod 4=0 /\ fr'=FE \/ C mod 4=1 /\ fr'=FV /\ 0<wideMarker d r2 m) ->
 secondToll k=true -> lin3w24_tight.secondEndsP n ->
 lin3xs6_z_v23_chain.childHead lin3v23_rows.lowaS lin3v23_head.lowbZ n mode hh (3*P+9) cb (21+botMg v)%Z (botFront FE v).
Proof.
 intros k q C P d r2 m x v Kz C0 Pass First L12 Cq3 Ph Toll SE.
 assert (K7:7<=k) by lia.
 destruct (lin3xs6_z_w24_tight.child_second_tight n z false Kz SE) as (R3 & Sec). cbv zeta in Sec. fold k C P d r2 m x v in R3,Sec.
 unfold lin3xs6_z_v23_chain.childHead. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 destruct (seedAt k U) as [[u m0] base] eqn:Seed.
 destruct (Pass U h a t g R Fb u m0 base Seed Td Pay) as (Eh & Cu & Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I,Cu,Lt.
 set (uu:=turnsLeft (S n) h) in *.
 pose proof (turns_small n h) as U1. fold k uu in U1.
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 unfold seedAt in Seed. cbv zeta in Seed. fold k C in Seed.
 destruct (first_dec k C) as [X|NF];[|contradiction].
 injection Seed as Eu _ <-.
 rewrite <-Eu in Low,Up,Lt,Tq.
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
 assert (Ph':C mod 4=0 /\ fr'=FE \/ C mod 4=1 /\ fr'=FV) by (destruct Ph as [H|(H1 & H2 & _)];[left;exact H|right;exact (conj H1 H2)]).
 destruct (lin3xs6_z_v22_root.root_bottom_front k U 19 fr' y e K7 L12 Ph' ltac:(unfold rOK;lia) ltac:(unfold rOK;lia) Y4 Yhi Rw)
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
 assert (AF:afterGaps fr' w=FE).
 { destruct Ph as [(_ & ->)|(_ & -> & Wp)];[reflexivity|]. destruct w;[inversion Wp|reflexivity]. }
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
Theorem child_step_genZT n0 z mode hh cb (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in
 let C:=lin3e671_law.rootDate k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in
 let v:=returnFields d r2 (horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z -> 33<=cb<=4*PK k+9 -> 8*q+36<=2*hh<=8*q+42 ->
 lin3e785_join.entryPrices k z Inner -> lin3e786_test.secondOK k=true -> rootCase k C ->
 lin3x04_site.siteLaw n mode ->
 childStopH n mode hh cb -> rootFirst k C -> 12<=C -> C+3<=q ->
 (C mod 4=0 \/ C mod 4=1 /\ 0<wideMarker d r2 m) -> secondToll k=true ->
 lin3w24_tight.secondEndsP n -> lin3v23_rows.childDec4 n z (botFront FE v) ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (3*P+9) cb.
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc C0 Hh EP S2 RC Law Pass Rfi C12 Cq3 Ph St SE Dec Start Nx.
 assert (Head:lin3xs6_z_v23_chain.childHead lin3v23_rows.lowaS lin3v23_head.lowbZ n mode hh (3*P+9) cb (21+botMg v)%Z (botFront FE v)).
 { destruct Ph as [Ph|(Ph & Wp)].
   - exact (head_low_tight n z mode hh cb FE Ek C0 Pass Rfi C12 Cq3 (or_introl (conj Ph eq_refl)) St SE).
   - exact (head_low_tight n z mode hh cb FV Ek C0 Pass Rfi C12 Cq3 (or_intror (conj Ph (conj eq_refl Wp))) St SE). }
 pose proof (botMg_bound v) as B.
 pose proof (lin3v23_low.low_floorR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb Ek ltac:(fold k q;lia)) as LF.
 pose proof (lin3xs6_z_v23_rows.child_rows_dec4 lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh cb (21+botMg v)%Z (botFront FE v) Ek ltac:(lia) LF Zc Dec) as Rows.
 exact (lin3xs6_z_x04_step.child_step_sizedL _ _ n0 z mode hh (3*P+9) cb _ _ _ _ src Ek K4 Z1 (proj2 C0) (le_n _) Hh EP S2 RC Law
   Head Rows Start Nx).
Qed.
