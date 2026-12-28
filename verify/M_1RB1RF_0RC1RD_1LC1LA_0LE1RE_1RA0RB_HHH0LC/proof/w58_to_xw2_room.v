(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e0_to_e0_fastphi e126_to_e402_gate e17_to_e54_endl e98_frz0_to_wake v07_to_xw2_touch.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3w58_band.
Import lin3e51_wakef lin3e82_word lin3e126_foldz lin3k_phi lin3c1_entry lin3w58_life lin3w58_desc.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma Ew_m4 w : (lin3e17_any.Ew w mod 4 = 0)%Z.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [lin3e17_any.Ew].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  set (a := (4 ^ Z.of_nat (length w))%Z). set (b := lin3e17_any.edg x). set (c := lin3e17_any.Ew w) in *. clearbody a b c.
  replace (b * (4 * a) + c)%Z with (c + b * a * 4)%Z by ring. rewrite Z.mod_add by lia. exact IH.
Qed.
Lemma fzcl_form p : 1 <= p -> exists w, (Z.of_nat (fzcl p) = 4 * Z.of_nat p + 3 * Z.of_nat (Lp p) + 5 - lin3e17_any.Ew w)%Z /\
  6 * p + 11 <= fzcl p <= 9 * p + 11.
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as H5. exists (blk p (Lp p - 2)). rewrite lin3e51_wakef.fzcl_eq, fzr_eq.
  assert (E0 : enc (phiO p (2 * Lp p - 1)) = regP [0] (blk p (Lp p - 2))).
  { unfold phiO. replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) by lia. reflexivity. }
  rewrite E0. pose proof (rl_regP [0] (blk p (Lp p - 2)) eq_refl) as C0. rewrite blk_len in C0. cbn [hc] in C0. rewrite C0.
  pose proof (ew_blk p (Lp p - 2) ltac:(lia)) as W0.
  pose proof (cellsW_ub (blk p (Lp p - 2))) as U. rewrite blk_len in U. lia.
Qed.
Theorem fzcl_m4 p : 1 <= p -> exists k, fzcl p = 4 * k /\ 6 * p + 11 <= 4 * k <= 9 * p + 11.
Proof.
  intro Hp. destruct (fzcl_form p Hp) as (w & E & B). pose proof (Ew_m4 w) as M. destruct (Lp_mod4 p Hp) as (a & Ea).
  pose proof (Z.div_mod (lin3e17_any.Ew w) 4 ltac:(lia)) as D. rewrite M in D. exists (Z.to_nat (Z.of_nat p + 3 * Z.of_nat a + 2 - lin3e17_any.Ew w / 4)). lia.
Qed.
End lin3w58_band.

Module lin3xw2_room.
(* On K1 the register enters the ladder one level lower. *)
Import lin3e35_kap lin3e51_wakef lin3k_phi lin3b1_jump.
Definition needB (b : bool) p : N := if b then lin3e126_foldz.bneedG p else lin3v07_zero.bnE p.
Definition topB (b : bool) p : nat := if b then p-1 else p.
Definition holdsB b p w g := lin3xs8_ladfold.onRung (topB b p) w g (needB b p).
Definition short_d ka b (rest : nat) : Z := (Z.of_N (needB b (2*PK ka+2))-Z.of_nat rest)%Z.
Definition unitB (b:bool) : Z := if b then 1 else 4.

(* The stored word has the same length on both sides. Adding its
   required gap makes this a linear expression in Lp of the top. *)
Lemma need_cells b p : 2<=p ->
  N.to_nat (needB b p) + fzcl p = 8*Lp (topB b p) + 4*p + 12.
Proof.
  intro H. unfold needB,topB. destruct b.
  - destruct (lin3w58_band.fzcl_m4 p ltac:(lia)) as (k & E & B).
    pose proof (lin3e51_blife.Lp_ge (p-1)).
    unfold lin3e126_foldz.bneedG. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia.
  - unfold lin3v07_zero.bnE. rewrite Nat2N.id,fzcl_eq. apply lin3e98_frz0.frz_room0.
Qed.

(* The stored part cancels when passing from KE to K1. The gap
   grows by a multiple of eight, so the outgoing digit is unchanged. *)
Lemma need_shift p : 2<=p ->
  (lin3v07_zero.bnE p + 8*LpN (p-1) = lin3e126_foldz.bneedG p + 8*LpN p)%N.
Proof.
  intro H. pose proof (need_cells false p H) as F. pose proof (need_cells true p H) as G.
  cbn [needB topB] in F,G. rewrite !LpN_eq. lia.
Qed.
End lin3xw2_room.
