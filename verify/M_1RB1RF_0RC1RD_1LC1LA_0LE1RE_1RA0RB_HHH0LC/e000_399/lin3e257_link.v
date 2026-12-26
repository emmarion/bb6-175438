From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e255_tick lin3e41_cyc lin3e255_clock lin3e34_tr lin3e38_up lin3e257_div lin3e230_cost lin3e257_gate lin3e39_sz lin3e257_budget lin3e39_link.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition returnedD d r rs a : lst :=
 (removelast (newLv (KR (dP d)) r rs),(Z.to_N a-2)%N,None,None).
Local Opaque KR token bill.
Lemma routed d e rs G g gf z r u :
 let s:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=last (newLv (KR P) r rs) 0 in let a:=token P x g in
 LvD d -> ChD d e -> initialD d e s z u ->
 Firstd d r rs -> roomR d r (length rs) -> 2<=a ->
 thirdGap P gf-bill P x g/15=u /\
 (InvLd d (returnedD d r rs a) -> betweenD d e (returnedD d r rs a) (scaleR e u)).
Proof.
 intros s P x a D (_ & L & K & W) (B & _) F C Y.
 rewrite L,K in W. unfold scaleR,scG. rewrite L,K.
 destruct (exact_fees P x g) as [E U].
 exact (match linkD_carry (dcl d) P (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D (dh e) (dc e) (dlo e)
    W (FF_LfG P) rs G g gf u r a (bill P x g/15) B F C E U with
    | conj eqU more=>conj eqU (more Y) end).
Qed.
Lemma after_tick d ds s t r out :
 TowD (d::ds) -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 tick (d::ds) r (s::t) out ->
 TInv (d::ds) out /\ exists z t', out=z::t' /\
 match rsOf z with []=>True|x::_=>x=r end.
Proof.
 intros D I F T.
 destruct (upT_ok closedTop (d::ds) (dP d) D eq_refl ltac:(intros;discriminate)
     0 r (s::t) [] 0%N out [] T I F) as (_ & H & M).
 split;[exact H|]. destruct out as [|z t'];[destruct M;discriminate|].
 exists z,t'. exact (conj eq_refl (proj1 (proj2 M))).
Qed.
