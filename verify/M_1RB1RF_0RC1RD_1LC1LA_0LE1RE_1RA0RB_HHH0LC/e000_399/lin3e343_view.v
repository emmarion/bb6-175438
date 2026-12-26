From L3 Require lin3e257_budget lin3e259_trail lin3e283_age lin3e283_scheme lin3e313_peel lin3e343_read.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e259_trail lin3e257_budget lin3e283_scheme lin3e283_age lin3e313_peel.
From Coq Require Import String.
From L3 Require Import lin3e343_read.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma field_back d r v : stored (brief (rebuildOne d r v))=stored v.
Proof. destruct v as [[[n G] a] b]. reflexivity. Qed.
Local Opaque stored brief lin3e259_origin.recover lin3e259_origin.incoming.
Lemma second_payment d f h ds z Q r top low st ts :
 List.length low=1 ->
 rows_at (d::f::h::ds) z Q r top=List.app low (st::ts) ->
 stored (brief st)=stored (report f (over z) (age z Q) (next_cash d z Q r)).
Proof.
 intros L E. destruct low as [|s [|s' t]];try discriminate L.
 cbn [rows_at List.app] in E.
 injection E as _ <- _. rewrite field_back. reflexivity.
Qed.
