From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e257_gate lin3e257_link lin3e258_forecast lin3e261_pay lin3e273_local lin3e273_row lin3e34_tr lin3e38_up lin3e39_link lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e39_link lin3e257_gate lin3e257_budget lin3e257_link lin3e258_forecast lin3e257_free lin3e261_pay.
Import ListNotations.
From L3 Require Import lin3e257_counts lin3e273_local lin3e273_row.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma outgoing_link d e ds post z t u :
 ChD d e -> betweenD d e post (scaleR e u) ->
 (match rsOf z with []=>True | x::_=>x=u end) ->
 LKd d (e::ds) post (z::t).
Proof.
 intros (_ & L & K & _) B H.
 exists (scaleR e u). split;[exact B|].
 destruct (rsOf z) as [|x xs];[exact I|].
 unfold scaleR,scG. rewrite L,K,H. reflexivity.
Qed.
Local Opaque outR lin3e9_unit.KR lin3e257_div.token forecast betweenD.
Theorem lift_action d e ds r rs G g gf z t out :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 payable d r v -> acts e ds (forecast d r v) z t out ->
 acts d (e::ds) r s (z::t) (retained d r rs v::out).
Proof.
 intros s v B U (D & C & T) I0 F.
 pose proof (proj1 I0) as H.
 destruct (link_exists _ _ _ _ _ _ C I0) as (u & J).
 pose proof (paid_forecast d e rs G g gf z u r D C H F J B) as E.
 fold s v in E. subst u.
 destruct (U T (proj2 (proj2 I0)) (initial_first _ _ _ _ _ C J))
    as (I1 & (a & b & -> & Hd) & A).
 destruct (paid_room _ _ _ _ _ _ D H F B) as (M & X & Y & L & _).
 fold s v in L.
 assert (Z0:above d r v (zoneT (e::ds) (z::t) []) (zoneT (e::ds) (a::b) [])).
 { specialize (A (Z.to_N (payment d r v))). rewrite Z2N.id in A by lia.
   unfold above. rewrite <- (proj1 C). exact A. }
 destruct (paid_row d r rs G g gf _ _ D H F B Z0) as (V & Hd0 & R).
 pose proof (proj2 (routed d e rs G g gf z r _ D C J F M
   (proj1 (proj2 (proj2 Y))))) as W.
 rewrite X in W.
 split.
 - split;[exact V|]. split;[|exact I1].
   exact (outgoing_link d e ds _ a b (forecast d r v) C (W V) Hd).
 - split;[do 2 eexists;exact (conj eq_refl Hd0)|exact R].
Qed.
