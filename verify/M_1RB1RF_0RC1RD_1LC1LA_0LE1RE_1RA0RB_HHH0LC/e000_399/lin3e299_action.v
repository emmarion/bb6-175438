From L3 Require lin3e20_zone lin3e257_budget lin3e257_counts lin3e257_free lin3e257_link lin3e258_forecast lin3e261_pay lin3e273_lift lin3e273_local lin3e273_row lin3e299_loose lin3e30_carry lin3e34_tr lin3e38_up lin3e41_tow lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e257_budget lin3e257_link lin3e258_forecast lin3e257_free lin3e261_pay lin3e257_counts lin3e30_carry lin3e273_local lin3e273_row lin3e273_lift lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e299_loose lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition leaves d ds r s t out z' :=
 TowD (d::ds) -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 TInv (d::ds) out /\
 (exists z t', out=z::t' /\ match rsOf z with []=>True | x::_=>x=r end) /\
 forall X, AscV (dP d) (Z.of_N X) r (zoneT (d::ds) (s::t) []) X (zoneT (d::ds) out z').
Lemma untracked_place d r rs G g gf :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 let u:=forecast d r v in let P:=Pnx (dP d) in
 RegA P -> 8*p4 (S P)<u<200*p4 (P+P) -> payable d r v ->
 leaves d [] r s [] [retained d r rs v] [loose P u].
Proof.
 intros s v u P R Band B [D _] [H _] F.
 destruct (paid_row d r rs G g gf [] [loose P u] D H F B
   (proj1 (proj2 (untracked _ _ R Band)) (payment d r v))) as (I0 & Hd & Act).
 split;[exact (conj I0 (conj I I))|]. split;[do 2 eexists;exact (conj eq_refl Hd)|exact Act].
Qed.
Local Opaque lin3e257_gate.outR lin3e9_unit.KR lin3e257_div.token forecast betweenD.
Theorem lift_suffix suf d e ds r rs G g gf z t out :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 payable d r v -> leaves e ds (forecast d r v) z t out suf ->
 leaves d (e::ds) r s (z::t) (retained d r rs v::out) suf.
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
 assert (Z0:above d r v (zoneT (e::ds) (z::t) []) (zoneT (e::ds) (a::b) suf)).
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
