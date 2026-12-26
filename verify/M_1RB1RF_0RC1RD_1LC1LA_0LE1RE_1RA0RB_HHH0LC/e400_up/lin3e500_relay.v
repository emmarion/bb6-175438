From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e213_pair lin3e220_merge lin3e494_front lin3e486_front lin3e222_guard lin3e222_child lin3e222_pair lin3e38_cyc lin3e223_cycle lin3e223_place lin3e223_token lin3e494_cycle lin3e496_relay lin3e500_place lin3e227_above lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem through_saved ka i t X y l r :
 6<=ka -> 2*(2+t)+5<=i -> i+14<=12*ka -> 2+t+4<=9 ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 3<=y ->
 let j:=i+8 in let d:=S (S t) in let w:=produced ka j d in
 let R:=savedRear y r in let f:=cycleRear ka j d (lowerGap ka j d X) in
 (4100<=w /\ Z.of_nat w=cycleGap ka j (2+d)) /\
 (ccUK ka<=Z.of_nat f /\ p4 (upperP ka)<=2*Z.of_nat (afterChild ka f))%Z /\
 exists rho b, paidM ka (j+6) (S (S (2+d))) rho b /\
 underToken (four_pairs ka i l) (stripe ka (i+6) d) X y r -[tm]->+
 mergedM ka l (stripe ka (j+6) (S (S d))) w (olderGap ka f R) rho b.
Proof.
 intros H I J B T Hy j d w R f.
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (place_saved ka (i+6) d X y L r H
    ltac:(unfold d;lia) ltac:(unfold d;lia) T Hy) as (G & _ & Place).
 replace (i+6+2) with j in G,Place by (unfold j;lia).
 assert (F:S (S (sizeM ka))<=upperP ka).
 { rewrite (proj1 (sizes_upper ka)). unfold sizeM,PEof. lia. }
 destruct (early_cycle ka j d (lowerGap ka j d X) l R (upperP ka)
   H ltac:(unfold j,d;lia) ltac:(unfold j;lia) ltac:(unfold d;lia) F G)
    as (Charge & Y & rho & b & Cost & Go).
 split;[exact Charge|]. split;[exact Y|].
 exists rho,b. split;[exact Cost|].
 eapply progress_trans;[exact Place|exact Go].
Qed.
