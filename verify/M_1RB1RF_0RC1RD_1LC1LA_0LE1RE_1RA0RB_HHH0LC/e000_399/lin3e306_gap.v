From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e213_train lin3e216_room lin3e212_merge lin3e212_cost lin3e214_ceiling lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e306_cross lin3e227_upper lin3e306_descend lin3e214_end lin3e42_fast lin3e27_geo lin3e288_class lin3e292_room lin3e297_threshold lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma input_range d r : LvD d -> admissible_input d r ->
 0<=r /\ 4*r<=4^Z.of_nat (dP d).
Proof.
 intros D [[_ [B _]] C]. unfold capS in C.
 cbn [length] in C. change (Z.of_nat 0) with 0 in C. rewrite !Z.pow_0_r,!Z.mul_1_l in C.
 pose proof (vL_mono _ (proj1 (proj2 D)) _ _ _ C) as H.
 pose proof (max_width d D). pose proof (proj1 (proj2 (proj2 (proj2 D)))). lia.
Qed.
Definition short_gap P u :=
 4100<=u-tollL P /\ 2*(u-tollL P)<=p4 (PEof P).
Lemma exact_gap P u : short_gap P u ->
 (4100<=left_gap P u)%nat /\ 2*Z.of_nat (left_gap P u)<=p4 (PEof P).
Proof. unfold short_gap,left_gap;lia. Qed.
Local Opaque tollL.
Theorem saved_gap P span u :
 RegA P -> separation (S P) span ->
 4100<=u-tollL P -> 2*u<=16386*p4 (span+S P) ->
 short_gap P u.
Proof.
 intros R [_ [B _]] L T.
 pose proof (compare_p4 (8+(span+S P)) (PEof P) ltac:(unfold PEof;lia)) as W.
 rewrite p4plus in W. change (p4 8) with 65536 in W.
 pose proof (four_pos (span+S P)).
 pose proof (proj2 (costs_positive _ (proj1 R))). split;lia.
Qed.
Definition deficit P r h := lin3e212_merge.debit P r-Z.of_nat (h-4).
Lemma deficit_band d r h : RegA (dP d) -> LvD d -> admissible_input d r ->
 2*Z.of_nat h<=p4 (PEof (dP d)) ->
 let P:=dP d in let q:=PEof P in
 p4 q<=2*deficit P r h /\ 2*deficit P r h<3*p4 q.
Proof.
 intros S0 H R W P q. destruct (input_range _ _ H R) as [A B].
 pose proof (lin3e212_cost.merge_floor P S0 r A).
 pose proof (lin3e214_ceiling.ceiling P S0 r ltac:(pose proof (proj1 (proj1 S0));unfold P;lia) B).
 unfold deficit,lin3e212_merge.debit,q,P in *. rewrite p4_eq in W |- *. lia.
Qed.
