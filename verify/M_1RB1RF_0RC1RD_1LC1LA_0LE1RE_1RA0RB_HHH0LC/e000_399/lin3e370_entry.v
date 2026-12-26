From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e35_kap lin3e20_zone lin3e216_room lin3e223_place lin3e366_join lin3e370_initial lin3e297_threshold lin3e38_fin lin3e34_tr lin3e227_upper lin3e224_cross lin3e42_fast lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition trainRow ka y := ([],bigSix ka,Some (N.of_nat y),@None N)
 : lin3e34_tr.lst.
Lemma early_guard ka y : 3<=ka -> (Z.of_nat y<=120*p4 (depthD ka))%Z ->
 (Z.of_nat y<MRof (upperP ka) (M2K ka))%Z /\ ~UpInv ka (trainRow ka y).
Proof.
 intros K U.
 assert (H:(0<=M2K ka)%Z).
 { unfold M2K. apply Z.div_pos;[|lia].
   pose proof (lin3e38_lvk.p4_lin (Pnx (PK ka)) ltac:(unfold Pnx;lia)). unfold Pnx in *;lia. }
 pose proof (lin3e297_threshold.merge_floor (upperP ka) (M2K ka) (regA_PL ka 1 K) H).
 pose proof (compare_p4 _ _ (proj2 (wideD ka))).
 pose proof (four_pos (depthD ka)).
 split;[lia|]. intros (_ & _ & _ & B). lia.
Qed.
