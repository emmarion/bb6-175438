From L3 Require lin3e257_jump lin3e257_measured lin3e374_dates lin3e390_span lin3e440_price.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e374_dates lin3e257_measured.
Import ListNotations.
From L3 Require Import lin3e257_jump lin3e390_span lin3e440_price.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque remB lin3e283_scheme.rows_at lin3e390_depth.outputB.
Lemma feed796 :
 remB 6 false 24 799=affineAt (lowD 6 3) (remB 6 false 24 796) 3.
Proof.
 exact (origin_feed 6 false 24 796 4 3 23 ltac:(lia) ltac:(lia) space796 3 ltac:(lia)).
Qed.
