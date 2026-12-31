(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e29_to_e55_aoff d0_to_e18_cycle d25_to_s5_absorb e17_to_e54_endl e21_to_e196_balance e25_to_e67_next e50_to_e54_e3end
 e63_to_e72_lev e83_to_e105_model e9_to_e16_pi r_to_t_count e74_to_e76_ev e70_to_e84_gen d27_to_d36_late.
From L3 Require lin3e76_res lin3e95_wake lin3c1_entry lin3e82_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e77_real.
Import lin3r_rules lin3e35_kap lin3e36_res lin3e51_wakef lin3e58_eb.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma WOv_fzB P X : 1 <= P -> lin3m2_ahalf.WOv (S P) *> X = fzB P X.
Proof. intro HP. unfold lin3m2_ahalf.WOv. rewrite Str_app_assoc, <- lin3b1_jump.rs_flat. exact (wov_fzB P X HP). Qed.
(* The cells that the last block leaves in front of the frozen word. *)
Definition lastRow (ka : nat) : nat := N.to_nat (3 * GK ka (listEnd ka) + 9 * N.of_nat (P0K ka) + 29).
(* The last block of the list ends in front of the frozen word, and the cells return to the stack l that the pass has left. *)
Theorem last_return ka l g Z : 3 <= ka -> let P0 := P0K ka in
  lin3e13_turn.ready (lin3e451_pairs.leftFrom ka (listEnd ka) l) ([S0]^^(2 * N.to_nat (GK ka (listEnd ka)) + 9 * P0 + 25 + g) *> Z) -[tm]->+
  lin3e13_turn.ready l ([S0]^^(lastRow ka) *> fzB P0 ([S0]^^g *> Z)).
Proof.
  intros Hk P0. rewrite (lin3e451_pairs.left_end ka _ 1) by lia.
  replace (lastRow ka) with (3 * N.to_nat (GK ka (listEnd ka)) + 9 * P0 + 29) by (unfold lastRow, P0; lia).
  rewrite <- (WOv_fzB P0 _ ltac:(unfold P0, P0K; lia)). exact (lin3e451_pairs.list_ends ka _ g Hk (lin3e78_old.last_fits ka Hk) l Z).
Qed.
End lin3e77_real.

(* The stack that the register of the stop has left becomes a register again, at both parities. Only the head digit differs. *)
Module lin3e95_even.
Import lin3r_rules lin3t_round lin3k_phi lin3s7_blk lin3e15_psi lin3e65_const lin3e55_off List lin3e56_memo lin3e67_step lin3e9_unit ListNotations
 lin3e69_seq lin3e70_step lin3e74_cyc lin3e76_res lin3e55_aoff lin3e17_any lin3e82_word lin3c1_entry.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Stop.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Theorem stop_back : let hb := hdd (Nat.even m0) in exists w c n,
  okG w /\ length w = 2 * p + 5 /\ (c <= 48 * p + 152) /\ (exists d, c = 4 * d) /\
  (Ew w = (1 + Z.of_nat hb) * 4 ^ Z.of_nat (2 * p + 6) - 4 - 2 * stopY m0 l - Z.of_nat c)%Z /\
  (Z.of_nat n + Z.of_N (cellsW w) + Z.of_nat hb = lastA m0 l - 264 * aL m0 - 86 + Z.of_nat c)%Z /\
  forall Z, lin3e13_turn.ready (stopStack m0 l) ([S0]^^c *> Z) -[tm]->* cfgR (stopBase m0 l) n (regP [hb] w) Z.
Proof using Hm HL.
  assert (S6 : S (2 * p + 5) = 2 * p + 6) by lia. destruct (stop_pass m0 l Hm HL) as (L & E & C0 & _). pose proof (stop_range m0 l Hm HL) as Y. pose proof (stop_mod m0 l Hm HL) as Ym.
  pose proof (P4_big m0 l Hm HL) as PL. pose proof (lev_pa m0 l Hm HL) as Pa. pose proof (lev_am m0 l Hm HL) as Am.
  assert (XP : (Z.of_nat p < 4 ^ Z.of_nat p)%Z) by (apply Z.pow_gt_lin_r; lia).
  assert (PP : (1000000 * 4 ^ Z.of_nat p <= 4 ^ Z.of_nat p * 4 ^ Z.of_nat p)%Z) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Q : (4 ^ Z.of_nat (2 * p + 6) = 4096 * (4 ^ Z.of_nat p * 4 ^ Z.of_nat p))%Z) by apply (double_power p 6).
  pose proof (row_of [] (stopW m0 l) (2 * p + 5) 1 (stopY m0 l) eq_refl ltac:(lia) ltac:(cbn [length]; lia) (le_n 1) ltac:(cbn [length]; destruct (Nat.even m0); lia)
    ltac:(unfold Eh; cbn [hv]; lia)) as Row. cbn [app length] in Row. rewrite L, Q in Row.
  destruct (wake (2 * p + 5) 1 _ (dg (stopW m0 l)) (Z.to_nat (stopC m0 l)) ltac:(lia) (le_n 1) Row ltac:(destruct (Nat.even m0); lia)) as (Hd & w & c & n & O & LH & K & Lw & V & Cc & Cn & Go).
  destruct Hd as [|h [|]]; try discriminate. pose proof (kc_left [] (stopW m0 l) (Z.to_nat (stopC m0 l)) eq_refl) as KL. cbn [app length hv] in KL. rewrite L in KL. rewrite (rl_regP [h] w O) in Cn.
  apply Nat.leb_le in O. unfold Eh in V. cbn [hv] in V. rewrite Lw, S6, Q in V. pose proof (p4S (2 * p + 5)) as Q5. rewrite S6, Q in Q5. rewrite Q.
  pose proof (Ew_ub w) as U. pose proof (Ew_lb w) as B. rewrite Lw, S6, Q in U, B.
  assert (h = hdd (Nat.even m0)) by (clear - O V Q5 U B Y PP PL XP Cc; destruct h as [|[|h]]; [| |lia]; destruct (Nat.even m0); cbn [hdd]; [reflexivity|exfalso; lia|exfalso; lia|reflexivity]). subst h.
  exists w, c, n. split; [exact K|]. split; [exact Lw|]. split; [lia|]. split.
  { destruct (Ew_mod4 w) as [z Z4]. exists (Z.to_nat (Z.of_nat c / 4)). rewrite Z4 in V. clear - V Ym. destruct (Nat.even m0); cbn [hdd] in V; lia. }
  split; [clear - V Q5; destruct (Nat.even m0); cbn [hdd] in *; lia|]. split.
  - destruct (last_turn m0 l Hm HL) as [_ T]. destruct (stop_gap m0 l Hm HL) as [EF _]. pose proof (stop_width (Nat.even m0) l) as Wd.
    unfold stopC, stopA, aF, landY in *. clear - Cn KL Lw C0 T EF Wd Pa. destruct (Nat.even m0); cbn [hdd hc] in *; lia.
  - exact (Go _).
Qed.
End Stop.
End lin3e95_even.

Module lin3e109_cst.
Import lin3e35_kap lin3e36_res lin3e83_law.
Local Open Scope Z_scope.
Definition gOf (ka : nat) : Z := tok1 ka (listEnd ka - 2) - 2 * Z.of_N (GK ka (listEnd ka)) - 9 * Z.of_nat (P0K ka) - 27.
Definition hOf (ka : nat) : Z := tokJ ka (listEnd ka - 2) 2 - 2.
End lin3e109_cst.

Module lin3e98_inst.
Import lin3e35_kap lin3e56_memo lin3e36_res lin3e95_wake lin3e51_vseg.
Local Open Scope Z_scope.
Definition stopV (m0 : nat) (l : Lv) : Z :=
  16 * absIseg 0 (2 * lp l + 3) (Iw (lp l) (lin3e76_res.stopY m0 l) (GK (m0 + 2) (listEnd (m0 + 2)))) + 16.
End lin3e98_inst.
