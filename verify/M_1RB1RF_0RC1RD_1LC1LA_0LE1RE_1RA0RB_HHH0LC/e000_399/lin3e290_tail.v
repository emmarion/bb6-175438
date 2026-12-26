From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e283_age lin3e287_test lin3e290_peak lin3e290_sizes.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition remaining m (D:nat->ldat) z Q r q :=
 let u:=first_input (D 0) z Q r in
 match m with
 | 0=>True
 | S k=>sized k (fun i=>D (S (S i))) (over (over z)) (age (over z) (age z Q))
    (first_input (D 1) (over z) (age z Q) u) (q/4/4)
 end.
Local Opaque first_input.
Lemma drop_two m D z Q r q :
 fits_at (D 0) (source z) Q r q ->
 fits_at (D 1) (source (over z)) (age z Q) (first_input (D 0) z Q r) (q/4) ->
 (sized (S m) D z Q r q <-> remaining m D z Q r q).
Proof.
 intros F G. destruct m;cbn [sized remaining];tauto.
Qed.
