From BusyCoq Require BB62 Individual62.
From L3 Require lin3e20_zone lin3e233_train lin3e242_limit lin3e577_tick lin3e582_flow lin3e583_pass lin3h12_route.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h12_route lin3e233_train lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e242_limit.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Definition farPred := nat -> list lev -> Q*tape -> Prop.
Lemma route_stillD P r a s g z b e h w : routeAtD P r a s g z b e h w -> s=e ->
 lin3e577_tick.goesUp P r z w /\ a=b /\ g=h.
Proof.
 intros H E. pose proof (lin3h12_route.route_orderD _ _ _ _ _ _ _ _ _ _ H) as [(_ & Eg & Ea)|(L & _)];[|exfalso;lia].
 split;[|exact (conj Ea Eg)].
 destruct H as [death s0 g0 z0 w0 U|d ds row ss p b0 j E0 H0 S0a|ds ss C x v p g0 q D B Dr Sc].
 - exact U.
 - exfalso. unfold lin3e233_train.z3 in E. lia.
 - exfalso. unfold finalSize in E. lia.
Qed.
Lemma still_actions P f k : forall u a s g z w (b:bool) (p:nat),
 routeActionsD P f u k a s g z a s g w -> lin3e583_pass.routeActions P f u k b p z b p w.
Proof.
 induction k as [|k IH];intros u a s g z w b p T.
 - destruct T as (_ & _ & _ & ->). repeat split.
 - destruct T as (a1 & s1 & g1 & z1 & St & T).
   pose proof (lin3h12_route.actions_orderD _ _ _ _ _ _ _ _ _ _ _ _ T) as O1.
   pose proof (lin3h12_route.route_orderD _ _ _ _ _ _ _ _ _ _ St) as [(E & _)|(L & _)];[|exfalso;lia].
   destruct (route_stillD _ _ _ _ _ _ _ _ _ _ St E) as (U & Ea & Eg). subst a1 s1 g1.
   exists b,p,z1. split;[exact (lin3e582_flow.ascendAt _ _ b p z z1 U)|exact (IH _ _ _ _ _ _ b p T)].
Qed.
