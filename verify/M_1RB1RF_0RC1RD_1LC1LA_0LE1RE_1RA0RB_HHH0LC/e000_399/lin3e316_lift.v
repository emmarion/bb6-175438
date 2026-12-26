From L3 Require lin3e257_budget lin3e257_counts lin3e257_free lin3e257_link lin3e258_forecast lin3e261_pay lin3e273_lift lin3e273_local lin3e273_row lin3e299_pay lin3e30_carry lin3e34_tr lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e30_carry.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e299_pay lin3e273_local lin3e273_row lin3e273_lift lin3e261_pay lin3e257_counts lin3e257_free lin3e257_link lin3e258_forecast.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition replies pre d ds r s t out z' :=
 TowD (d::ds) -> TInv (d::ds) (s::t) -> Firstd d r (rsOf s) ->
 TInv (d::ds) out /\
 (exists z t', out=z::t' /\ match rsOf z with []=>True | x::_=>x=r end) /\
 forall X, AscV (dP d) (Z.of_N X) r (zoneT (d::ds) (s::t) pre) X (zoneT (d::ds) out z').
Local Opaque lin3e257_gate.outR lin3e9_unit.KR lin3e257_div.token forecast betweenD.
Theorem lift_reply pre suf d e ds r rs G g gf z t out :
 let s:lst:=(rs,G,Some g,Some gf) in let v:=brief s in
 payable d r v -> replies pre e ds (forecast d r v) z t out suf ->
 replies pre d (e::ds) r s (z::t) (retained d r rs v::out) suf.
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
 assert (Z0:above d r v (zoneT (e::ds) (z::t) pre) (zoneT (e::ds) (a::b) suf)).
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
Theorem round_trip d ds s t r P u pre post :
 let out:=reset_rows (d::ds) (s::t) r in
 full_payment (d::ds) (s::t) r P u ->
 (forall X, AscV P X u pre (Z.to_N X) post) ->
 P=ptop (dP d) (d::ds) /\ length out=length (d::ds) /\
 replies pre d ds r s t out post.
Proof.
 revert d s t r. induction ds as [|e ds IH];intros d [[[rs G] [g|]] [gf|]] t r out H U;
    try solve [contradiction].
 - destruct t;[|exact (False_rect _ (proj2 H))].
   destruct H as [Y [J K]]. subst P u. split;[reflexivity|]. split;[reflexivity|].
   intros [L _] [A _] F.
   destruct (paid_row d r rs G g gf pre post L A F Y (U _)) as (V & M & Act).
   split;[exact (conj V (conj I I))|]. split;[do 2 eexists;exact (conj eq_refl M)|exact Act].
 - destruct t as [|a b];[exact (False_rect _ (proj2 H))|].
   destruct H as [Y H].
   destruct (IH e a b _ H U) as (A & L & V).
   split;[exact A|]. split;[exact (f_equal S L)|].
   exact (lift_reply pre post d e ds r rs G g gf a b _ Y V).
Qed.
