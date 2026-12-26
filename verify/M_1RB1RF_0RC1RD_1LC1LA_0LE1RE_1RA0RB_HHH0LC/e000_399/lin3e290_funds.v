From L3 Require lin3e20_zone lin3e213_train lin3e229_hit lin3e230_cost lin3e257_budget lin3e257_div lin3e257_exit lin3e257_gate lin3e257_link lin3e257_peak lin3e271_full lin3e273_local lin3e274_fee lin3e274_return lin3e288_class lin3e288_lifts lin3e290_route lin3e290_train lin3e34_tr lin3e38_up lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_exit lin3e257_budget lin3e257_link.
Import ListNotations.
From L3 Require Import lin3e257_div lin3e229_hit lin3e230_cost lin3e273_local lin3e257_peak lin3e257_gate lin3e34_tr lin3e274_return lin3e271_full lin3e20_zone lin3e213_train lin3e288_lifts lin3e288_class lin3e274_fee lin3e290_route lin3e290_train.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque hitValue train_cost hitCost lin3e273_merge.gate thirdGap bill token outR.
Lemma train_lands d b c x :
 LvD d -> regular d -> gates d ->
 valid_exit d b -> valid_exit d c -> valid_exit d x -> b<=x ->
 lin3e273_local.landing d x (train_cost (dP d) b c).
Proof.
 intros D (R & W & J) F [B B0] [C C0] [_ X] H.
 pose proof (max_width d D) as U.
 pose proof (train_price d b c D (proj1 B0) (proj1 C0)) as L.
 destruct (hit_band (dP d) b c x (proj1 R) (conj (proj1 B0) H) (proj1 C0)
    ltac:(lia) ltac:(lia)) as [P Y].
 pose proof (apply_gates d _ J P F (residueY d b c x W B C)) as K.
 rewrite <- (hit_closed _ _ _ _ (proj1 R)),<-L in P,Y,K.
 exact (conj P (conj Y K)).
Qed.
Theorem linked_funds d e rs G g gf u r :
 let s:lst:=(rs,G,Some g,Some gf) in let P:=dP d in
 let x:=last (newL P r rs) 0 in
 LvD d -> LvD e -> ChD d e -> regular d -> gates d ->
 InvLd d s -> Firstd d r rs -> betweenD d e s u -> roomR d r (length rs) ->
 funds d x g gf /\ thirdGap P gf=u+bill P x g/15.
Proof.
 intros s P x D E J W F H R B C.
 destruct (linked_train d e rs G g gf u r D B R C) as (b & c & V & T & L & M).
 pose proof (last_valid d rs r D (proj1 H) R C) as A.
 assert (K:lin3e273_local.landing d x g) by (rewrite M;exact (train_lands _ _ _ _ D W F V T A L)).
 pose proof (proj1 (proj2 K)) as U.
 pose proof (return_reserve _ _ _ _ (proj1 W) (max_width d D) (proj1 (proj2 A)) U) as Y.
 assert (I0:initialD d e s ([],0%N,None,None) u) by exact (conj B I).
 pose proof (proj1 (routed d e rs G g gf _ r u D J I0 R C (proj1 Y))) as Eq.
 change (thirdGap P gf-bill P x g/15=u) in Eq.
 assert (Z0:0<=thirdGap P gf).
 { pose proof (bill_lower P x g (proj1 W) U).
   pose proof (incoming_nonnegative d e s u E B). pose proof (four_pos (Pnx P)). lia. }
 split;[exact (conj K (conj Z0 Y))|clear - Eq;lia].
Qed.
Theorem linked_payable d e s r u :
 LvD d -> LvD e -> ChD d e -> regular d -> gates d ->
 InvLd d s -> Firstd d r (rsOf s) -> betweenD d e s u ->
 (payable d r (brief s) <-> sizeTest d (r,brief s)<=dM d).
Proof.
 intros D E J W F H R B.
 destruct s as [[[rs G] [g|]] [gf|]];split;try exact (@proj1 _ _);intro M;split;try exact M;try exact I.
 set (s:=(rs,G,Some g,Some gf):lst) in *.
 pose proof (proj2 (scalar_room d s r D H R) M) as C.
 pose proof (proj1 (linked_funds d e rs G g gf u r D E J W F H R B C)) as P.
 change (funds d (outR d r (length rs)) g gf).
 assert (X:last (newL (dP d) r rs) 0=outR d r (length rs)) by exact (scalar_exit d s r D H R).
 rewrite <-X. exact P.
Qed.
