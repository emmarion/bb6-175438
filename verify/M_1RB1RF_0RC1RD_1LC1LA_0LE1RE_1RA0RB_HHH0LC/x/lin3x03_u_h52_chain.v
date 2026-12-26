From L3 Require lin3e20_zone lin3e223_place lin3h12_route lin3h15_base lin3h15_e504_hist lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3h18_cycle lin3h52_chain lin3x03_pay lin3x03_u_h52_root.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e20_zone.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3h12_route lin3h15_base lin3h15_e504_hist lin3h16_e511_scale lin3h17_e512_turn lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3h17_e546_gate lin3h17_e546_cut lin3h18_cycle.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Opaque lin3h15_e505_pay.exitPay.
Local Opaque due.
From L3 Require Import lin3h52_chain.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation root_liftD := (@lin3x03_u_h52_root.root_liftD LINE_).
Local Notation matureLine := lin3x03_pay.anyLevel.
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
