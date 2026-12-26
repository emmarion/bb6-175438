(* lin3ya8_z_xs9_head: lin3xs9_head over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e111_marg lin3e137_cnt lin3e227_upper lin3e27_geo lin3e570_row lin3e573_order lin3e653_find lin3e653_site lin3e699_pin lin3e712_rest lin3e716_iter lin3f01_enter lin3f01_trail.
From L3 Require lin3ya8_z_xs9_part lin3xs6_z_w39_tight lin3xs6_z_w14_head lin3v23_head lin3xs6_z_v23_head lin3v23_unpaid lin3v23_rows lin3xs6_z_w37_chain lin3e786_fields lin3v18_second lin3xs6_z_f55_rows.
From L3 Require lin3e671_law lin3f27_link lin3xs6_z_f55_rows lin3f79_base lin3xs6_z_f80_f55_rows lin3xs6_z_i06_rear lin3v18_second lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_rows lin3v23_unpaid lin3xs6_z_w37_chain.
From L3 Require Import lin3e785_join lin3e786_test lin3e756_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e659_bound lin3e671_law lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e695_law lin3e93_sweep.
From L3 Require Import lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e695_law lin3e671_law lin3e93_sweep.
From L3 Require Import lin3e668_law lin3e37_lean lin3e786_switch lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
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
From L3 Require Import lin3e696_law lin3e671_law lin3e786_switch lin3e37_lean lin3e108_l1s lin3e223_place lin3e35_kap lin3e705_end lin3e699_guard lin3e93_sweep.
From L3 Require Import lin3e705_end lin3e706_single lin3e706_join lin3e112_join lin3f10_guard lin3xs6_z_f10_guard lin3e714_reserve lin3xs6_z_e714_reserve lin3e659_bound lin3e787_seed lin3e714_train lin3xs6_z_e714_train lin3f16_older lin3xs6_z_f16_older lin3e696_law lin3e695_law lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch lin3e668_law lin3f16_older lin3xs6_z_f16_older lin3e93_sweep.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3e93_sweep.
From L3 Require Import lin3e653_start lin3e20_zone lin3e785_join lin3e756_wide lin3f27_link lin3xs6_z_f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test lin3e695_law lin3e705_end.
From L3 Require Import lin3f55_rows lin3xs6_z_f55_rows lin3f27_link lin3xs6_z_f27_link lin3e659_bound lin3e729_caller lin3f27_fold lin3e653_start.
From L3 Require Import lin3f40_pay lin3xs6_z_f40_pay lin3f27_link lin3xs6_z_f27_link lin3v19_hbot lin3xs6_z_v19_hbot.
From L3 Require Import lin3xs9_head.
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
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation tailRel := (list run->nat->nat->nat->N->list run->Prop).
Local Notation stopAny := lin3ya8_z_xs9_part.stopAny.
Local Notation rootAny := lin3ya8_z_xs9_part.rootAny.
Lemma root_any01 k U fr' y e :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 7<=k -> 12<=C -> C mod 4=0 /\ fr'=FE \/ C mod 4=1 /\ fr'=FV -> Pnx P+36<=y -> y+3*P+12<=limit P -> lin3ya8_z_xs9_part.rootArrive k y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt (19+1) (Pnx P) fr' y' e' /\ y<=y'<=y+3*P+9 /\
  den (lin3e786_fields.rootBottom k U) 0inf=obj (den (secondOut k C U) 0inf).
Proof.
 intros C P K L12 [(M & ->)|(M & ->)] Y Lim A;[exact (lin3xs6_z_w39_tight.root_bottom_T0 k U y e K L12 M Y Lim A)|exact (lin3xs6_z_w14_head.root_bottom_T k U y e K L12 M Y Lim A)].
Qed.
Local Transparent secondOut.
Theorem head_any01 n (TD:tailRel) hh cb fr' mg3 fr3 :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=returnFields d r2 x in
 7<=k -> 33<=cb<=4*PK k+9 -> stopAny n TD hh cb ->
 rootFirst k C -> 12<=C -> C+3<=q ->
 (C mod 4=0 /\ fr'=FE \/ C mod 4=1 /\ fr'=FV /\ 0<wideMarker d r2 m) ->
 secondToll k=true -> lin3xs6_z_v23_head.childSecondF n false mg3 fr3 ->
 lin3xs6_z_w37_chain.childHeadX lin3v23_rows.lowaS lin3v23_head.lowbZ n TD hh (3*P+9) cb mg3 fr3.
Proof.
 intros k q C P d r2 m x v K7 C0 Pass First L12 Cq3 Ph Toll (R3 & Sec). cbv zeta in Sec. fold k C P d r2 m x v in R3,Sec.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 destruct (Pass U h a t g R Fb Td Pay) as (Lt & e & y & obj & len & Run & Rw & Low & Up & I).
 fold k q C P in Run,Rw,Low,Up,I,Lt.
 set (uu:=turnsLeft (S n) hh) in *.
 pose proof (turns_small n hh) as U1. fold k uu in U1.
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
 assert (Ph':C mod 4=0 /\ fr'=FE \/ C mod 4=1 /\ fr'=FV) by (destruct Ph as [H|(H1 & H2 & _)];[left;exact H|right;exact (conj H1 H2)]).
 destruct (root_any01 k U fr' y e K7 L12 Ph' Y4 Yhi Rw)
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
 subst uu.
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
Local Opaque secondOut.
Local Notation rowFrontU := lin3f27_link.rowFront.
Theorem any_low n (TD:tailRel) hh rc c0 U h a t g R Fb lo hi :
 let m':=S n in let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=lin3v18_second.spentFields k in
 7<=k -> 33<=c0<=4*PK k+9 -> stopAny n TD hh c0 -> rootAny n rc c0 ->
 secondToll k=false -> x mod 2=0 ->
 lin3xs6_z_f55_rows.rowGuard2 21 d r2 (S x) (S m) v lin3f27_link.F1 lo hi ->
 lo<=4*P+45 -> limit P+P+2<=hi ->
 TD U h a t g R -> (L6K k<=g)%N ->
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  frontAt (21+botMg v) (Pnx (Pnx P)) (rowFrontU d r2 (S x) (S m) v lin3f27_link.F1) y e /\
  baseH n hh+c0+rc<=y<=baseH n hh+c0+3+2*P0K k+rc+rowGrow d r2 (S x) (S m) /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf=obj (den U 0inf).
Proof.
 intros m' k q C P d r2 m x v K7 C0 Pass Root Toll Ev G Lo Hi TDu Pay.
 destruct (lin3ya8_z_xs9_part.any_bottom n TD hh rc c0 U h a t g R Fb K7 C0 Pass Root TDu Pay)
   as (Lt & e & y & obj & len & Run & Mg & ((Ylo & Yhi) & Yc & Yu) & I).
 fold m' k q C P in Run,Mg,Ylo,Yhi,I,Lt.
 rewrite (lin3v18_second.second_low_even k C U Toll Ev) in I. fold d r2 x m v in I.
 destruct (lin3xs6_z_f80_f55_rows.row_link2 21 d r2 (S x) (S m) v lin3f27_link.F1 lo hi y e G ltac:(clear -Ylo Yhi Lo Hi;lia) Mg)
   as (o1 & l1 & e1 & y1 & Run1 & M1 & W1 & D1).
 exists e1,y1. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run1)|]. split;[exact M1|].
 split;[fold k P in Yc,Yu;clear -Yc Yu W1;lia|].
 rewrite I,D1. reflexivity.
Qed.
Theorem head_any_unpaid n (TD:tailRel) hh rc cb lo hi :
 let k:=level n in let q:=lastTurn k in
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 let d:=secondD k in let r2:=initialUpper k in let m:=finalCall C in let x:=horizonX k in
 let v:=lin3v18_second.spentFields k in
 7<=k -> 33<=cb<=4*PK k+9 -> stopAny n TD hh cb -> rootAny n rc cb ->
 secondToll k=false -> x mod 2=0 -> x<m ->
 lin3xs6_z_f55_rows.rowGuard2 21 d r2 (S x) (S m) v F1 lo hi -> lo<=4*P+45 -> limit P+P+2<=hi ->
 lin3xs6_z_w37_chain.childHeadX lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n TD hh rc cb (21+botMg v)%Z (rowFrontU d r2 (S x) (S m) v F1).
Proof.
 intros k q C P d r2 m x v K7 C0 Pass Root St Ev Xm G Lo Hi.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. fold k q C P d r2 m x v.
 intros U h a t g R Fb Td Pay.
 pose proof (proj1 (proj2 Root)) as Rc. cbv zeta in Rc. fold k P in Rc.
 destruct (lin3ya8_z_xs9_part.any_bottom n TD hh rc cb U h a t g R Fb K7 C0 Pass Root Td Pay) as (Lt & _).
 fold k q C in Lt.
 destruct (any_low n TD hh rc cb U h a t g R Fb lo hi K7 C0 Pass Root St Ev G Lo Hi Td Pay)
   as (e & y & obj & len & Run & M & (Yl & Yu) & I).
 fold k q C P d r2 m x v in M,Yl,Yu,I.
 pose proof (lin3v23_unpaid.base_limit n hh cb K7 Lt (proj2 C0)) as BL. cbv zeta in BL. fold k P in BL.
 pose proof (lin3v23_unpaid.low_grow k C K7 Xm) as LG. cbv zeta in LG. fold d r2 m x P in LG.
 exists e,y,obj,len.
 split;[exact Run|]. split;[pose proof (botMg_bound v);unfold rOK;lia|]. split;[exact M|].
 split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v23_unpaid.lowaU,lin3v23_unpaid.lowbU. cbv zeta. fold k P.
   split;[apply Nat.max_lub;[lia|clear -Yl Rc;lia]|clear -Yu BL LG Rc;lia]. }
 split;[clear -Yu LG;lia|exact I].
Qed.
