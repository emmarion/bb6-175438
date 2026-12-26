From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_counts lin3e228_free lin3e258_scale.
From Coq Require Import String.
From L3 Require Import lin3e288_class lin3e289_part lin3e257_peak lin3e257_forget lin3e345_slot.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma earlier_slot s : (phaseR (brief s)<3)%nat -> hasSpace s.
Proof. destruct s as [[[xs G] [g|]] [h|]];[exact (fun H=>Nat.lt_irrefl 3 H)|exact (fun _=>I)..]. Qed.
Local Opaque sizeTest scaleR valid_exit InvLd Firstd.
Lemma exits_three d r s :
 LvD d -> fixedClass d -> InvLd d s -> Firstd d r (rsOf s) ->
 phaseR (brief s)=0%nat -> maximum d 3 r (brief s) ->
 valid_exit d (sizeTest d (atR d 1 (r,brief s))) /\
 valid_exit d (sizeTest d (atR d 2 (r,brief s))).
Proof.
 intros L K H R A M.
 pose proof (earlier _ _ _ _ L (input_nonneg _ _ _ L H R) M) as Y.
 destruct (open_slot _ _ _ L K H R (earlier_slot s ltac:(rewrite A;lia)) (Y O ltac:(lia)))
    as (s1 & H1 & R1 & E1).
 assert (J:atR d 1 (r,brief s)=(scaleR d r,brief s1)) by (rewrite E1;reflexivity).
 assert (P:hasSpace s1).
 { apply earlier_slot. rewrite E1. destruct (brief s) as [[[n G] [g|]] [h|]];try discriminate.
   change (1<3)%nat;lia. }
 pose proof (Y 1%nat ltac:(lia)) as W. rewrite J in W.
 split;[rewrite J;exact (valid_size _ _ _ L H1 R1 W)|].
 destruct (open_slot _ _ _ L K H1 R1 P W) as (s2 & H2 & R2 & E2).
 assert (U:atR d 2 (r,brief s)=(scaleR d (scaleR d r),brief s2)) by (rewrite E2,E1;reflexivity).
 pose proof (Y 2%nat ltac:(lia)) as Z0. rewrite U in Z0 |- *.
 exact (valid_size _ _ _ L H2 R2 Z0).
Qed.
