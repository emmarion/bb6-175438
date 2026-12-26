From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e108_l1s lin3e130_ind lin3e221_loop lin3e331_unit lin3e332_append lin3e35_kap lin3e395_band lin3e478_moves lin3e707_start lin3e707_train lin3e758_meter lin3e760_fold lin3e93_sweep lin3e96_ind lin3h94_fold lin3h94_lead lin3h94_tail lin3i03_meter lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.capital lin3e570_row.rowPrice lin3e573_order.valueAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e671_law.rootDate.
From L3 Require Import lin3e96_ind lin3e707_train lin3e707_start lin3e35_kap lin3e130_ind lin3e108_l1s lin3e478_moves lin3e332_append lin3e331_unit lin3b2_rle lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3h94_tail lin3h94_fold lin3h94_lead lin3e760_fold lin3e758_meter lin3i03_meter.
Local Open Scope nat_scope.
Definition frontP m Fb (d:sst) : Prop := vtrain (sEA m Fb) (front m)=Some d /\ snug (S m+2) K1 0 (PK (S m+2)+7) 2 d.
Definition frontM (M:Z) m Fb (rear:list run) (dst:Q*tape) : Prop := metAt M m (frontP m Fb) (den rear) dst.
Theorem met_pass_frontO o n Fb h a t g R src :
 let m:=S n in let k:=level n in
 Nat.even m=true -> leftCountO o m=1 ->
 metFold m Fb (tailSeedO o m+1) (trlG k g (finalPlanO o n h)) (rearRunsO o n h a t g R) src ->
 exists dst,src -[tm]->* dst /\ frontM (lin3e395_band.initial_width m Fb) m Fb (rearRunsO o n h a t g R) dst.
Proof.
 intros m k E L F.
 assert (J:finalPlanO o n h<>[]).
 { unfold finalPlanO. intro C. apply (f_equal (@length _)) in C.
   rewrite plan_length in C. discriminate. }
 rewrite (reset_G k g _ J) in F.
 unfold tailSeedO in F. rewrite E,L in F.
 destruct F as (W & u0 & A & -> & Mt).
 destruct (lead_passO o m Fb E L) as (d & P & D).
 destruct (trainM_ok _ _ _ P) as [H Cost].
 destruct (H _ _ A (Lpin m) u0 (den (rearRunsO o n h a t g R) 0inf))
    as (W' & G' & u & V & Y & Eq).
 unfold front in Y. rewrite <- markers in Y.
 eexists. split;[exact Y|].
 exists d,W',G',u. split;[exact (conj P D)|]. split;[exact V|]. split;[reflexivity|].
 exact (meter_move _ _ _ _ _ _ _ _ _ _ Mt (Cost (ex_intro _ W (ex_intro _ _ A))) Eq).
Qed.
