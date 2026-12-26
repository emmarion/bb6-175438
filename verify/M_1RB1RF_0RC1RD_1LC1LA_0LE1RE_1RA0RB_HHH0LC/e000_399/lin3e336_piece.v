From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e0_fastphi lin3e111_item lin3e123_chk lin3e123_tg lin3e20_zone lin3e223_place lin3e323_base lin3e323_place lin3e331_unit lin3e336_object lin3e336_rows lin3e41_tow.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e323_place.
From Coq Require Import List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e111_item lin3e331_unit lin3e0_fastphi lin3e336_object lin3e336_rows.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e323_base lin3e123_chk lin3e123_tg.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition placed_run P g R := trailRuns [(6*LpF P)%N] (runsA P (Some g) R).
Definition StepRow P k R T :=
 exists it, den R 0inf=itemsV [it] (den T 0inf) /\ inItB it (toIt (row_class P k)).
Lemma piece P gs g R : 1<=P -> marks_ok P gs -> end_ok P g ->
 StepRow P (length gs) (trailRuns gs (placed_run P g R)) R.
Proof.
 intros B M E. exists (pack_row P gs g). split.
 - unfold placed_run. rewrite <-split_trail,trailRuns_den. exact (packed_unit _ _ _ _ B).
 - exact (match_row P gs g B M E).
Qed.
Lemma detach d r xs R :
 runsZ (dP d) (paid_zone d r xs) R=
 trailRuns (row_gaps d r xs) (placed_run (dP d) (row_pay d r xs) R).
Proof. unfold paid_zone. cbn [runsZ]. rewrite split_trail. reflexivity. Qed.
Lemma row_positive : 1<=upperP 5.
Proof. unfold upperP,Pnx. lia. Qed.
Local Opaque upperP lin3e259_block.currentR lin3e316_cross.valid_writes Firstd.
