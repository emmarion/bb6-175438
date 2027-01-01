(* A register runs down to its first contact, turns there and climbs, with the number of cells at the start of each phase. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List ZArith Lia.
From L3 Require digit_pass.
From L3 Require register_jump register_round sweep_round sweep_tape tape_walk word_cell_count word_value.
Import register_jump sweep_round sweep_tape register_round digit_pass tape_walk word_value.
Local Open Scope nat_scope.
Export word_cell_count(k1, Tthr).
Local Open Scope Z_scope.

Local Open Scope nat_scope.
Lemma enc_pair_app H w x : enc (2 :: H ++ dg (w ++ [x]) ++ [0]) = enc (2 :: H ++ dg w) ++ enc (pdig x ++ [0]).
Proof.
  rewrite dg_app. cbn [dg]. rewrite app_nil_r, <- enc_app. f_equal. cbn [app]. f_equal. rewrite <- !app_assoc. reflexivity.
Qed.
Lemma enc_pair_base H w : enc (2 :: H ++ dg w ++ [0]) = enc (2 :: H ++ dg w) ++ [T0].
Proof.
  change [T0] with (enc [0]). rewrite <- enc_app. f_equal. cbn [app]. f_equal. rewrite <- !app_assoc. reflexivity.
Qed.
Theorem t1_g0_pair H w l0 n r :
  cfgR l0 n (enc (2 :: H ++ dg w ++ [0])) (tc t1 *> [S0]^^0 *> mk6 *> r) =
  cfgR l0 n (enc (2 :: H ++ dg (w ++ [pC]) ++ [0])) (tc t1 *> r).
Proof.
  rewrite (mark_ident _ t1 0 [T0; T0] t1 l0 n r eq_refl). f_equal.
  rewrite enc_pair_app, enc_pair_base, <- app_assoc. reflexivity.
Qed.
Lemma Lp_ge p : 4 * p + 1 <= Lp p.
Proof. induction p as [|p IH]; cbn [Lp]; lia. Qed.
Theorem blk_late : forall rho P, rho < P ->
  blk P rho = repeat pD rho ++ pDp :: blk (P - rho - 1) (Lp (P - rho - 1) - 1).
Proof.
  induction rho as [|rho IH]; intros P HP; destruct P as [|p]; try lia.
  - cbn [repeat app]. replace (S p - 0 - 1) with p by lia. rewrite <- (top_blk 1). reflexivity.
  - pose proof (Lp_ge p). rewrite (blk_front p pD rho) by (unfold restOK; cbn [letterAt]; lia).
    rewrite (IH p ltac:(lia)). cbn [repeat app]. replace (S p - S rho - 1) with (p - rho - 1) by lia. reflexivity.
Qed.
Lemma climb1 j z :
  rw (repeat pD (S j) ++ pDp :: z) = repeat pD j ++ pDp :: rw (pDp :: z) /\
  cyo (repeat pD (S j) ++ pDp :: z) = false.
Proof.
  induction j as [|j [E Hc]].
  - cbn [repeat app]. rewrite rw_cons, !cyo_cons by discriminate. split; reflexivity.
  - change (repeat pD (S (S j)) ++ pDp :: z) with (pD :: (repeat pD (S j) ++ pDp :: z)).
    rewrite rw_cons, cyo_cons by discriminate. rewrite Hc, E. split; reflexivity.
Qed.
Theorem climb j : forall z, cc j (repeat pD j ++ pDp :: z) = 0 /\
  exists z', itw j (repeat pD j ++ pDp :: z) = pDp :: z' /\ cyo (pDp :: z') = true.
Proof.
  induction j as [|j IH]; intro z.
  - split; [reflexivity|]. exists z. split; [reflexivity|]. rewrite cyo_cons by discriminate. reflexivity.
  - destruct (climb1 j z) as [E C]. cbn [cc itw]. rewrite C, E. exact (IH (rw (pDp :: z))).
Qed.
Lemma round_22 D T : roundT (2 :: 2 :: D) T = Some (1 :: 0 :: D, T, 0).
Proof. reflexivity. Qed.
Definition pk (n : nat) : nat := match n with O => 13 | S n' => 46 * Lp n' + 13 end.
