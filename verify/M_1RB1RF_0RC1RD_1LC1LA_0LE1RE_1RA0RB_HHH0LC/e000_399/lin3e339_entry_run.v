From L3 Require lin3e11_inv lin3e223_place lin3e319_cut lin3e322_return lin3e322_return_run lin3e336_rows lin3e338_six lin3e339_entry lin3e339_small lin3e38_up.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e11_inv.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e338_six lin3e322_return lin3e319_cut lin3e339_small lin3e336_rows.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e259_block.currentR lin3e316_cross.valid_writes lin3e41_tow.Firstd entry_row.
From L3 Require Import lin3e339_entry.
Theorem three_left : length first_three=3 /\ marks_ok (upperP 5) first_three.
Proof.
 destruct lin3e322_return_run.blank_1696 as (l & Rt & st & es & ts & dst & _ & _ & D).
 destruct (older_row 1 _ l _ 3 8 stamp5 196 post196 dst D) as (M & V & F).
 change (length (rsOf entry_row)=104) in M.
 pose proof (before196 (rsOf entry_row) V F ltac:(rewrite M;lia)) as H.
 unfold first_three,gapsOf. split;[rewrite length_map,skipn_length,M;reflexivity|].
 unfold marks_ok,gapsOf in *. rewrite <-skipn_map.
 change (marks_ok (upperP 5) (gapsOf (upperP 5) (rsOf entry_row))) in H.
 unfold marks_ok,gapsOf in H.
 match type of H with Forall _ ?xs => rewrite <- (firstn_skipn 101 xs) in H end.
 rewrite Forall_app in H. exact (proj2 H).
Qed.
