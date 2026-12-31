(* 1 former file, as a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e136_to_e608_balance e126_to_e402_gate e17_to_e54_endl e98_frz0_to_wake v07_to_xw2_touch c3_to_d16_seeds.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xw2_room.
(* On K1 the register enters the ladder one level lower. *)
Import lin3e51_wakef lin3k_phi lin3b1_jump.
Definition needB (b : bool) p : N := if b then lin3e126_foldz.bneedG p else lin3v07_zero.bnE p.
Definition topB (b : bool) p : nat := if b then p-1 else p.
Definition holdsB b p w g := lin3xs8_ladfold.onRung (topB b p) w g (needB b p).

(* The ladder already counts the cells of the next register.
   Each of its p+1 digits contributes at most three extra cells. *)
Lemma frozen_width p : 1<=p -> 6*p+10 <= fzcl p <= 9*p+13.
Proof.
  intro H. rewrite fzcl_eq.
  pose proof (lin3xs8_ladfold.cwx_fzcl p H).
  pose proof (lin3e136_frz.cwx_ub (S p)). lia.
Qed.

(* The stored word has the same length on both sides. Adding its
   required gap makes this a linear expression in Lp of the top. *)
Lemma need_cells b p : 2<=p ->
  N.to_nat (needB b p) + fzcl p = 8*Lp (topB b p) + 4*p + 12.
Proof.
  intro H. unfold needB,topB. destruct b.
  - pose proof (frozen_width p ltac:(lia)).
    pose proof (lin3d18_late.Lp_ge (p-1)).
    unfold lin3e126_foldz.bneedG. rewrite LpN_eq. lia.
  - unfold lin3v07_zero.bnE. rewrite Nat2N.id,fzcl_eq. apply lin3e98_frz0.frz_room0.
Qed.

Lemma short_charge p g : 3<=p -> (lin3e126_foldz.bneedG p<=g)%N -> charge p (p-1) (lin3e126_foldz.bneedG p) g.
Proof. intros H G. pose proof (need_cells true p ltac:(lia)) as C. cbn [topB needB] in C. unfold charge. lia. Qed.

(* The stored part cancels when passing from KE to K1. The gap
   grows by a multiple of eight, so the outgoing digit is unchanged. *)
Lemma need_shift p : 2<=p ->
  (lin3v07_zero.bnE p + 8*LpN (p-1) = lin3e126_foldz.bneedG p + 8*LpN p)%N.
Proof.
  intro H. pose proof (need_cells false p H) as F. pose proof (need_cells true p H) as G.
  cbn [needB topB] in F,G. rewrite !LpN_eq. lia.
Qed.
End lin3xw2_room.
