From L3 Require lin3e20_zone lin3e213_train lin3e216_room lin3e251_deposit lin3e253_space lin3e297_threshold lin3e38_lvk lin3e38_lvl lin3e40_w4 lin3e42_fast lin3e93_sweep.
From L3 Require Import lin3e253_space lin3e40_w4.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e20_zone lin3e216_room lin3e213_train lin3e42_fast lin3e297_threshold lin3e38_lvk lin3e251_deposit lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma placement_floor ka e h :
 3<=ka -> e<=front4 ka+front4 ka ->
 (Z.of_nat h<=120*p4 e)%Z ->
 ~pre4 ka (waiting4 ka h).
Proof.
 intros K Scale L (_ & _ & _ & Room).
 assert (B:(0<=M4K ka)%Z).
 { unfold M4K. apply Z.div_pos;[|lia].
   change (PL ka 3) with (front4 ka).
   assert (A:5<=front4 ka) by (unfold front4,Pnx;lia).
   pose proof (lin3e38_lvk.p4_lin (front4 ka) A). lia. }
 pose proof (lin3e297_threshold.merge_floor (front4 ka) (M4K ka) (regA_PL ka 3 K) B).
 pose proof (compare_p4 _ _ Scale). pose proof (four_pos e). lia.
Qed.
Local Opaque lin3e245_fire.fourthSize lin3e93_sweep.p4 pre4.
