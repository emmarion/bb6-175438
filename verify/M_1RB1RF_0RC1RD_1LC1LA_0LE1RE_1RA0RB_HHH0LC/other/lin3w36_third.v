From L3 Require lin3e20_zone lin3e221_loop lin3e227_upper lin3e38_lvl lin3e39_inst lin3e39_ncfz lin3e40_w4 lin3e40_x lin3e41_fin lin3e41_tow lin3e42_fast lin3e565_tail lin3e566_law lin3e570_row lin3e572_depth lin3e572_real lin3e653_start lin3e659_bound lin3e665_align lin3e695_line lin3e695_turn lin3e714_train lin3e729_ready lin3e735_plain lin3e766_base lin3e766_rows lin3e767_rows lin3e768_choose lin3e769_test lin3e772_rows lin3e775_choice lin3e776_step lin3e9_unit lin3f10_guard lin3f27_fold lin3f27_link lin3f34_rows lin3f56_lean lin3f57_third lin3f58_third lin3f62_scale lin3i49_final lin3v23_rows lin3v23_rowt lin3w07_rowp lin3w18_low lin3w36_chain lin3w36_row.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e659_bound lin3e714_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e39_inst.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e42_fast lin3f10_guard.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_fin lin3e42_fast lin3e653_start lin3e565_tail lin3e570_row lin3e714_train.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e714_train.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
From L3 Require Import lin3f27_link lin3f27_fold.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e20_zone lin3e768_choose lin3e772_rows lin3e776_step lin3e767_rows lin3e766_rows lin3e766_base lin3f27_link lin3f27_fold.
Import ListNotations.
From L3 Require Import lin3f34_rows lin3e775_choice lin3e769_test lin3e695_turn.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3f27_link lin3e659_bound lin3f56_lean lin3e665_align lin3e695_turn lin3e566_law lin3e41_fin lin3e40_w4 lin3e572_real lin3e729_ready lin3e768_choose lin3e769_test lin3e775_choice lin3f58_third lin3f62_scale lin3f34_rows lin3e735_plain lin3e695_line lin3f57_third lin3f27_fold lin3e653_start lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt lin3e653_site.fourthAge.
From L3 Require Import lin3f27_link lin3e695_line.
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Open Scope nat_scope.
Local Notation crossOf := lin3w36_row.crossOf.
Definition thirdOdd k : Prop :=
 let d:=d4K k 0 0 0 in let r:=thirdValue k 0 in let y:=horizonY k in let m:=thirdLength (horizonX k) in let P:=PL k 3 in
 y mod 2=1 /\ S y<m /\ 2*(8*k+64)<=y /\ (rowPrice d r y<=AP P)%Z /\ (rowPrice d r y<tollL P)%Z /\
 (tollL P<=rowPrice d r (S y))%Z /\ wideMarker d r (S y)+2<=S y/2 /\ 0<wideMarker d r (m-1).
Definition thirdLowRow k : rowD :=
 let d:=d4K k 0 0 0 in let r:=thirdValue k 0 in let y:=horizonY k in
 (d,r,S y,thirdLength (horizonX k),crossOf d r y).
Definition lowFr k := if horizonY k mod 4 =? 1 then FV else F1.
Section Third.
Variable k:nat.
Hypothesis K : 7<=k.
Hypothesis O : thirdOdd k.
Local Notation d := (d4K k 0 0 0).
Local Notation r := (thirdValue k 0).
Local Notation y := (horizonY k).
Local Notation m := (thirdLength (horizonX k)).
Lemma lv3 : LvD d.
Proof. exact (proj1 (proj1 (lin3e735_plain.plain_third k K))). Qed.
Lemma marked3 : lin3e695_turn.markedFrom d r y.
Proof.
 destruct O as (_ & J & _).
 destruct (lin3e729_ready.ready_third k _ _ K (lin3e653_start.computed_second k K) (lin3e653_start.computed_third k K) ltac:(lia)) as (_ & _ & _ & _ & _ & Mk).
 exact Mk.
Qed.
Lemma durable3 : lin3e665_align.durable d r (S y).
Proof.
 destruct O as (Od & J & B & _).
 pose proof (lin3w18_low.aligned_next d r y lv3 ltac:(lia) Od marked3) as Al.
 refine (lin3e665_align.later_aligned d r (S y) lv3 _ (lin3e41_fin.hres4_T k ltac:(lia)) Al).
 split;[exact (regPL k 3 ltac:(lia))|]. split;[reflexivity|].
 exact (conj (proj2 (lin3e40_x.clsX_D lin3e39_ncfz.ucb3 (or_introl eq_refl))) (lin3e40_w4.wokG4_K k ltac:(lia))).
Qed.
Lemma clear3 : lin3f56_lean.clearOK d r (S y).
Proof. destruct O as (_ & _ & B & _). exact (lin3f62_scale.third_clear k (S y) K ltac:(lia)). Qed.
Lemma reg3 : RegA (dP d).
Proof. exact (regA_PL k 3 ltac:(lia)). Qed.
Lemma nine3 : 9<=y.
Proof. destruct O as (_ & _ & B & _). lia. Qed.
Local Ltac feed3 K := first [assumption|exact reg3|exact (lin3e735_plain.plain_third _ K)|exact (lin3f58_third.third_money _)|exact (eq_refl:dlam (d4K _ 0 0 0)=lamT 2)
 |exact (lin3f57_third.third_rapid k ltac:(lia))|exact (lin3e695_line.third_lined _ K)|exact marked3|exact (lin3e41_fin.hres4_T k ltac:(lia))
 |exact durable3|exact nine3|exact clear3|intros a I;exact (lin3f58_third.third_funded _ a K I)].
Theorem grow3 : rowGrow d r (S y) m<=rowGrow d r y m.
Proof.
 pose proof O as O'. destruct O' as (Od & J & B & Cap & Tl & Pd & Ma & Mb). eapply lin3w36_row.low_grow;feed3 K.
Qed.
Theorem guard3 mg fr lo hi :
 rOK mg -> rOK (mg+2) -> 64<=lo -> Pnx (PL k 3)+37<=lo -> hi+rowGrow d r y m+3<=limit (PL k 3) ->
 lin3w07_rowp.rowGuard3 mg d r (S y) m (crossOf d r y) fr lo hi.
Proof.
 intros R0 R2 L64 Lo Hi. pose proof O as O'. destruct O' as (Od & J & B & Cap & Tl & Pd & Ma & Mb).
 pose proof grow3 as G. assert (Hi2:hi+rowGrow d r (S y) m+3<=limit (dP d)) by (change (dP d) with (PL k 3);clear -G Hi;lia).
 eapply lin3w36_row.cross_guard;feed3 K.
Qed.
Theorem front3 fr : rowFront d r (S y) m (crossOf d r y) fr=lowFr k.
Proof.
 pose proof O as O'. destruct O' as (Od & J & B & Cap & Tl & Pd & Ma & Mb). eapply lin3w36_row.cross_front;feed3 K.
Qed.
Theorem extra_odd : lin3e768_choose.extra k=false.
Proof.
 destruct O as (Od & _). unfold lin3e768_choose.extra,lin3e768_choose.missing. cbv zeta. rewrite Od.
 change (1 =? 0) with false. rewrite Bool.andb_false_r. reflexivity.
Qed.
Theorem third_runs_low T : lin3e766_base.thirdRuns k T=rowsRuns [thirdLowRow k] T.
Proof.
 pose proof O as O'. destruct O' as (Od & J & B & Cap & Tl & Pd & Ma & Mb).
 unfold lin3e766_base.thirdRuns. cbn [rowsRuns thirdLowRow]. unfold thirdLowRow.
 cbn [lin3e572_depth.desc lin3e572_real.thirdData]. rewrite (lin3i49_final.third_base k K).
 eapply lin3w36_row.low_runs;feed3 K.
Qed.
End Third.
Theorem rear_low k z : k=z+7 -> 7<=k -> thirdOdd k -> rowNormal (fourthRow k) -> List.Forall rowNormal (behindRows k z) ->
 lin3w36_chain.rearIs k z (thirdLowRow k::fourthRow k::behindRows k z).
Proof.
 intros Kz K O N4 NB w R. pose proof (extra_odd k O) as X.
 assert (E0:k-7-z=0) by lia. rewrite E0.
 assert (TS:takeShort k=false) by (unfold takeShort;rewrite X;reflexivity).
 assert (BC:bandCheck k=true) by (unfold bandCheck;cbv zeta;rewrite X;reflexivity).
 unfold shortRows. rewrite TS. unfold mergeRows. rewrite BC. unfold lin3e768_choose.rear. rewrite X,E0.
 unfold lin3e767_rows.aboveSaved. cbn [lin3e766_rows.shiftRuns].
 rewrite (lin3f34_rows.above_rows _ _ _ N4 NB),(third_runs_low k K O),<-!lin3f34_rows.rowsRuns_app. reflexivity.
Qed.
Definition childDecL n z : Prop :=
 let k:=level n in
 thirdOdd k /\ rowNormal (fourthRow k) /\ List.Forall rowNormal (behindRows k z) /\
 lin3v23_rows.rowsDec4 (lowFr k) (fourthRow k::behindRows k z) /\
 afterGaps (lin3v23_rowt.rowsFront4 (lowFr k) (fourthRow k::behindRows k z)) 5=F1.
