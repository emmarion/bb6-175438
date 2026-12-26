From L3 Require lin3e11_inv lin3e223_place lin3e259_index lin3e34_tr lin3e41_tow lin3e504_class lin3e505_clock lin3e525_tick lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr lin3e41_tow lin3e223_place.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e9_unit.
Local Open Scope Z_scope.
Local Opaque lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi lin3e93_sweep.p4.
Local Open Scope nat_scope.
Local Opaque lin3e190_merge.mass lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast bigToken lin3e257_gate.outR.
From L3 Require Import lin3e504_class lin3e505_clock lin3e525_tick.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Local Opaque lin3e257_exit.exitR lin3e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
From L3 Require Import lin3e259_index lin3e11_inv.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitValue lin3e229_hit.hitY.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e258_forecast.forecast.
Local Open Scope nat_scope.
Local Opaque lin3e258_forecast.forecast.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque KR.
Definition solid P := Forall (fun x=>(4100<=KR P+4-3*x)%Z).
Lemma budget_solid f r rs :
 budgeted f r rs -> solid (dP f) rs /\ solid (dP f) (newL (dP f) r rs).
Proof.
 intros [(_ & _ & _ & _ & _ & H & _) [_ [B C]]].
 split;unfold solid;rewrite Forall_forall in *.
 - intros x T. apply H. exact (B x T).
 - intros x T. apply H. exact (proj1 (C x T)).
Qed.
Lemma uniquely_read P rs us :
 solid P rs -> gapsOf P rs=gapsOf P us -> rs=us.
Proof.
 intro F. revert us. induction F as [|x l H T IH];intros [|y t] E;try discriminate;[reflexivity|].
 injection E as A B. change (Z.to_N (KR P+4-3*x)=Z.to_N (KR P+4-3*y)) in A. f_equal;[lia|exact (IH _ B)].
Qed.
Definition rootShape ka Q z :=
 let P:=upperP ka in
 exists rs G a b t,
 z=lvOf P (rs,G,a,b)::t /\ solid P rs /\
 rs=writes ka Q (markerAt 2 Q) /\
 ordinary Q (length rs,G,a,b).
Lemma read_root ka Q rs G a b t :
 rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t) ->
 rs=writes ka Q (length rs) /\ ordinary Q (length rs,G,a,b).
Proof.
 intros (us & U & i & j & s & Eq & F & E & O).
 change ((gapsOf (upperP ka) rs++[G],a,b)::t=(gapsOf (upperP ka) us++[U],i,j)::s) in Eq.
 injection Eq as X -> -> _.
 apply (f_equal (@removelast N)) in X. rewrite !removelast_last in X.
 symmetry in X. pose proof (uniquely_read _ _ _ F X). subst rs.
 split;[|exact O]. destruct O as [_ B]. change (length us=markerAt 2 Q) in B.
 rewrite B. exact E.
Qed.
