From L3 Require lin3e111_item lin3e221_start lin3e223_place lin3e257_measured lin3e259_block lin3e323_stride lin3e324_cost lin3e324_schedule lin3e336_object lin3e336_piece lin3e336_rows lin3e337_partial lin3e337_turn lin3e338_segment lin3e41_tow.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e259_block lin3e257_measured lin3e324_cost.
From Coq Require Import List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e111_item lin3e336_object lin3e336_rows.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e336_piece lin3e221_start lin3e338_segment lin3e337_partial lin3e337_turn lin3e324_schedule lin3e323_stride.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition tail5 base q R :=
 SectionR (repeat (row_class (upperP 5) 18) (q-196)) R base.
Definition six_classes := row_class (upperP 5) 11 :: repeat (row_class (upperP 5) 18) 5.
Definition all6 base R := SectionR six_classes R base.
Lemma empty_stack R : tail5 R 196 R.
Proof. exists (@nil lin3e111_item.item). split; [reflexivity|constructor]. Qed.
Lemma window5 q : 196<=q<201 ->
 prefix5 (q+1)=lineR (q-196) /\ prefix5 (q+1)-prefix5 (q+1+1)=18.
Proof. unfold prefix5,lineR. lia. Qed.
Local Opaque lineR prefix5 currentR lin3e316_cross.valid_writes Firstd upperP marks_ok end_ok row_gaps row_pay.
Lemma add_row base q : 196<=q<201 -> Propagate 5 3 8 q prefix5 (tail5 base).
Proof.
 intro H. unfold Propagate. cbv zeta. intros ys tail L V F T.
 destruct (window5 q H) as [A B].
 pose proof (six_rows (q-196) ys ltac:(clear -H;lia) (eq_trans L A)) as S1.
 cbv zeta in S1. replace (196+(q-196)) with q in S1 by (clear -H;lia).
 destruct (S1 V F) as (Len & M & E).
 pose proof (keep_piece (lowD 5 3) (currentR 5 8 q) ys tail (prefix5 (q+1+1)) row_positive Len M E) as W.
 rewrite L,B in W. unfold tail5. replace (q+1-196) with (S (q-196)) by (clear -H;lia).
 exact (prepend _ _ _ _ _ _ W T).
Qed.
Lemma rows_ready base q : 196<=q<196+5 ->
 ready_at 1 count5 3 8 prefix5 q /\ Propagate 5 3 8 q prefix5 (tail5 base).
Proof. intro H. exact (conj (range5 q H) (add_row base q H)). Qed.
Lemma final_row base : CloseAt 5 3 8 201 prefix5 (tail5 base) (all6 base).
Proof.
 unfold CloseAt. cbv zeta. intros ys tail L V F T.
 destruct (six_rows 5 ys ltac:(clear;lia) L V F) as (Len & M & E).
 pose proof (piece _ _ _ tail row_positive M E) as W.
 rewrite Len,L in W.
 change (upperP 5) with (dP (lowD 5 3)) in W.
 rewrite <-detach in W.
 exact (prepend _ _ _ _ _ _ W T).
Qed.
