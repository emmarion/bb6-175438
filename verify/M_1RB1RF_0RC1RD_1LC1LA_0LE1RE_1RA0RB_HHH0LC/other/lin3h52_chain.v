From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e525_tick lin3e93_sweep lin3h05_origin lin3h09_side lin3h12_route lin3h13_start lin3h14_open lin3h15_base lin3h15_e504_hist lin3h15_e505_pay lin3h15_e505_step lin3h15_e525_plan lin3h15_line lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3h18_cycle lin3h52_root lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e20_zone lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent lin3e257_gate.outR.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h09_side lin3h12_route lin3h15_base lin3h15_line lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_plan lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone lin3h14_open.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3h15_e505_pay lin3h16_e507_seq lin3h17_e546_gate lin3h17_e546_cut lin3h18_cycle lin3h13_start lin3h52_root.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma actions_extD P f f' k : forall u a s g z b e h w,
 (forall i, u<=i<u+k -> f i=f' i) ->
 routeActionsD P f u k a s g z b e h w -> routeActionsD P f' u k a s g z b e h w.
Proof.
 induction k as [|k IH];intros u a s g z b e h w E T;[exact T|].
 destruct T as (a1 & s1 & g1 & z1 & St & T). exists a1,s1,g1,z1.
 rewrite <-(E u ltac:(lia)). split;[exact St|].
 apply IH;[|exact T]. intros i Hi. apply E. lia.
Qed.
Local Opaque lin3e227_relay.balanceAt.
Local Opaque exitPay.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation root_liftD := (@lin3h52_root.root_liftD LINE_).
Definition amtD ka D : Z :=
 further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D (refund ka (D-2))).
Definition rowD ka D (z:list lev) : list lev := line ka (2*D+3) (lastRow ka D (refund ka (D-2))) z.
Lemma amtD_eq ka D : amtD ka D=
 further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D (refund ka (D-2))).
Proof. reflexivity. Qed.
Lemma rowD_eq ka D z : rowD ka D z=line ka (2*D+3) (lastRow ka D (refund ka (D-2))) z.
Proof. reflexivity. Qed.
Theorem root_chainD ka q : forall D u (fn:nat->Z) a p y z b e h w,
 7<=ka -> matureLine ka -> 2<=D -> (forall i, i<q -> ka+7<=spanT (D+2*i)) ->
 rootLimit ka (2*(D+2*q)+3) -> rowReady ka D (refund ka (D-2)) ->
 (forall i, i<q -> fn (u+i)=amtD ka (D+2*i)) ->
 routeActionsD (Pnx (upperP ka)) fn u q a p y z b e h w ->
 routeActionsD (upperP ka) (due ka) (2*D+3) (4*q) a p y (rowD ka D z) b e h (rowD ka (D+2*q) w) /\
 rowReady ka (D+2*q) (refund ka (D+2*q-2)).
Proof.
 induction q as [|q IH];intros D u fn a p y z b e h w K ML D2 Sp H Y E T.
 - destruct T as (-> & -> & -> & ->). replace (D+2*0) with D by lia.
   split;[exact (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))|exact Y].
 - destruct T as (a1 & s1 & g1 & z1 & St & T). assert (K6:6<=ka) by lia.
   pose proof (E 0 ltac:(lia)) as E0. replace (u+0) with u in E0 by lia. replace (D+2*0) with D in E0 by lia.
   rewrite E0,amtD_eq in St.
   pose proof (Sp 0 ltac:(lia)) as S0. replace (D+2*0) with D in S0 by lia.
   destruct (root_liftD ka D (refund ka (D-2)) a p y z a1 s1 g1 z1 K ML S0
     (prior_limit ka (2*D+7) (2*(D+2*S q)+3) K6 ltac:(lia) H) Y St) as (A1 & Y1).
   assert (X:D+2-2=D) by lia.
   destruct (IH (D+2) (S u) fn a1 s1 g1 z1 b e h w K ML ltac:(lia)) as (A2 & Y2).
   + intros i Hi. replace (D+2+2*i) with (D+2*S i) by lia. apply Sp. lia.
   + replace (2*(D+2+2*q)+3) with (2*(D+2*S q)+3) by lia. exact H.
   + rewrite X. exact Y1.
   + intros i Hi. replace (S u+i) with (u+S i) by lia. replace (D+2+2*i) with (D+2*S i) by lia. apply E. lia.
   + exact T.
   + replace (D+2*S q) with (D+2+2*q) by lia. split;[|exact Y2]. rewrite !rowD_eq in *.
     replace (4*S q) with (4+4*q) by lia.
     refine (actions_joinD _ _ 4 (2*D+3) (4*q) _ _ _ _ _ _ _ _ _ _ _ _ A1 _).
     rewrite X in A2. replace (2*D+3+4) with (2*(D+2)+3) by lia.
     replace (2*D+7) with (2*(D+2)+3) by lia. exact A2.
Qed.
End Line.
Lemma due_lineT ka J : @due true ka J=lineT ka J.
Proof. rewrite (@lin3h15_e525_plan.amount_at true). reflexivity. Qed.
Theorem root_runG n FbN tail q (fn:nat->Z) u D a p y z b e h w (mid:Q*tape) :
 let ka:=level n in
 7<=ka<=17 -> first_dateO true ka=0 -> (0<q -> roomAtO true n (2*D+3+4*q-1)) ->
 2<=D -> @rootLimit true ka (2*(D+2*q)+3) -> @rowReady true ka D (@refund true ka (D-2)) ->
 (forall i, i<q -> fn (u+i)=@amtD true ka (D+2*i)) ->
 routeActionsD (Pnx (upperP ka)) fn u q a p y z b e h w ->
 (38*p4 e<=Z.of_nat y)%Z ->
 irrFar n FbN a p y tail (2*D+3) (@rowD true ka D z) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN b e h tail (2*(D+2*q)+3) (@rowD true ka (D+2*q) w) dst /\
  @rowReady true ka (D+2*q) (@refund true ka (D+2*q-2)) /\
  (Z.of_nat y-24*p4 e<=Z.of_nat h)%Z /\ h<=y.
Proof.
 intros ka K Yg Room D2 L Y E T Res Far.
 assert (Sp:forall i, i<q -> ka+7<=@lin3h16_e511_scale.spanT true (D+2*i)).
 { intros i Hi. unfold lin3h16_e511_scale.spanT. change (@lineOg true) with 1. lia. }
 destruct (@root_chainD true ka q D u fn a p y z b e h w ltac:(lia) (mature_origin ka ltac:(lia)) D2 Sp L Y E T) as (A & Y2).
 destruct (scheduleY n FbN tail (4*q) (2*D+3) a p y _ b e h _ mid
     ltac:(fold ka;rewrite Yg;lia) ltac:(intro Hq;apply Room;lia)
     (actions_extD _ _ _ _ _ _ _ _ _ _ _ _ _ (fun i _=>due_lineT ka i) A) Res Far) as (dst & Run & Far2 & Lo & Hi).
 exists dst. split;[exact Run|]. replace (2*D+3+4*q) with (2*(D+2*q)+3) in Far2 by lia.
 exact (conj Far2 (conj Y2 (conj Lo Hi))).
Qed.
