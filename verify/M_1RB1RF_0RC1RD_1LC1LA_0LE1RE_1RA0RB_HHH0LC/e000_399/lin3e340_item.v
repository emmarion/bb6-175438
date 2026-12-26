From L3 Require lin3e11_inv lin3e20_zone lin3e257_measured lin3e259_block lin3e283_scheme lin3e316_blocks lin3e316_place lin3e316_turn lin3e317_one lin3e319_cut lin3e323_base lin3e336_front lin3e336_piece lin3e337_keep lin3e338_six lin3e339_entry lin3e339_middle lin3e340_dated lin3e34_tr lin3e38_up lin3e41_tow.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e259_block lin3e257_measured.
From Coq Require Import List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e323_base lin3e336_piece lin3e319_cut lin3e339_entry lin3e339_middle lin3e336_front lin3e340_dated lin3e337_keep lin3e338_six lin3e316_turn lin3e316_place lin3e316_blocks lin3e34_tr lin3e38_up.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition old7 := skipn 1 old6.
From L3 Require Import lin3e283_scheme lin3e259_block lin3e317_one.
Local Open Scope nat_scope.
Lemma clear_row d z Q r r' Rt :
 let st:=hd ([],0%N,None,None)
    (rows_at [d] z (S Q) r' (carry_top d z Q r)) in
 rest_row (dP d) st Rt=trailRuns [carry_gap d z Q r] Rt.
Proof. reflexivity. Qed.
Lemma cleared_split d z Q r r' Rt i :
 let st:=hd ([],0%N,None,None)
    (rows_at [d] z (S Q) r' (carry_top d z Q r)) in
 leftover d i (rsOf st) (rest_row (dP d) st Rt) =
 trailRuns (gapsOf (dP d) (skipn i (rsOf st))) (trailRuns [carry_gap d z Q r] Rt).
Proof. intro st. exact (f_equal (trailRuns (gapsOf (dP d) (skipn i (rsOf st)))) (clear_row d z Q r r' Rt)). Qed.
Lemma top_split Rt : below_six Rt=trailRuns first_three (trailRuns [paid195] Rt).
Proof.
 exact (cleared_split (lowD 5 3) stamp5 195 (currentR 5 8 195) (currentR 5 8 196) Rt 101).
Qed.
Lemma mid_split d r st es ts j Rt :
 changed d r st j es ts Rt=trailRuns (next_marks d r j)
   (placed_run (dP d) (next_pay d r j) (behind d es st ts j Rt)).
Proof.
 unfold changed. cbn [front_row lvOf runsZ runsB]. rewrite split_trail. reflexivity.
Qed.
Lemma mid_len d r j : length (next_marks d r j)=j.
Proof. unfold next_marks,gapsOf. rewrite !length_map,length_seq. reflexivity. Qed.
Lemma one_mark g gs R : trailRuns (g::gs) R=trailRuns [g] (trailRuns gs R).
Proof. reflexivity. Qed.
Local Opaque next_marks next_pay first_three paid195 lin3e340_class.mark lin3e336_rows.marks_ok lin3e336_rows.end_ok behind.
