From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e30_carry.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh.
Import ListNotations.
From L3 Require Import lin3e243_affine lin3e243_range lin3e244_cap lin3e251_loaded lin3e251_deposit lin3e251_action lin3e251_resume lin3e251_loop lin3e253_space lin3e253_transfer.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tail4 ka st Rt := runsZ (front4 ka) (zone4 ka st) Rt.
Definition acts4 ka v st st' :=
 forall X, AscV (front4 ka) (Z.of_N X) v (zone4 ka st) X (zone4 ka st').
Lemma offer_advance ka r h u rs y v st st' Rt :
 let z:=fill3 ka r u rs y in let d:=shift3 ka (3+u) r in
 let xs:=rebuilt3 ka d z in
 3<=ka -> rs<>[] -> series3 ka r h -> 5+length rs+u<=h ->
 aligned3 ka (shift3 ka u r) (freshL rs y) ->
 syncedAt ka rs y v -> acts4 ka v st st' ->
 offers4 ka d z y (tail4 ka st Rt)
   (fun a R => R=tail4 ka st' Rt /\ syncedAt ka xs (N.to_nat a) (update4 ka v)).
Proof.
 intros z d xs K R F Len Al (H & <-) A g gf rho m s inc St M Y.
 destruct (transfer4 ka r h u rs y g gf rho m s inc K R F Len Al St M Y)
    as (E & _ & Next).
 exists (tail4 ka st' Rt). split;[exact (conj eq_refl (Next H))|].
 exact (upper_action _ _ _ _ _ _ _ _ (proj1 (proj1 M)) E (A _) ).
Qed.
