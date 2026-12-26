From L3 Require lin3e238_poly lin3e238_range lin3e27_geo lin3e511_scale.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e511_scale.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e511_scale.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e223_place.upperP lin3e230_cost.thirdGap.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap.
From L3 Require Import lin3e238_poly lin3e238_range.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Opaque lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 lin3e237_amount.budget3.
Local Open Scope Z_scope.
Definition boost := 10+(lam2-1)*lift3 0.
Definition bump d := boost*weight d (d-1).
Definition smallPart d := 6400+87*bump d.
Definition highPart d := 32000+30*bump d.
Lemma lift_zero a : exists b,lift3 a=lift3 0+a*b.
Proof.
 exists ((365464800995110093780927098983457557850227834880000*a^2-
 41793060022660695585263629879170058240*a-9558566851143244999296128)*weight3).
 unfold lift3,slope3. ring.
Qed.
Lemma adjust u k l f p a w M b c :
 15*u= -f-(87+30*a)*w+M*b -> 15*k=(lam2-1)*f+M*c ->
 f=5960*a+115 -> 3*p=184*a-40 ->
 15*(-3*(4*p+8)-9-(18*p+17+10*u+l*vL lam2 k u))=
 6400+87*((10+(lam2-1)*l)*w)+a*(32000+30*((10+(lam2-1)*l)*w))
 -M*(10*b+l*((lam2-1)*b+c)).
Proof.
 intros U K -> P.
 replace (15*(-3*(4*p+8)-9-(18*p+17+10*u+l*vL lam2 k u))) with
   (-150*(3*p)-750-10*(15*u)-l*((lam2-1)*(15*u)+15*k)) by (unfold vL;ring).
 rewrite P,U,K. ring.
Qed.
Local Transparent lin3e223_place.upperP.
