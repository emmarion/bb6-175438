From L3 Require lin3e51_blife lin3r20_jumpc.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3d14_kappa lin3d18_frame lin3d18_late.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3r20_round lin3e101_hand lin3e15_psi lin3b1_jump lin3s7_blk.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma sD_dsum w : NF w -> Z.of_N (sD w) = Z.of_nat (dsum (dg w)) + 2 * Z.of_nat (length w).
Proof.
  induction w as [|x w IH]; intro H; [reflexivity|]. inversion H as [|? ? Hx Hw]; subst. specialize (IH Hw).
  cbn [sD dg length]. rewrite lin3d14_kappa.dsum_app.
  destruct x; cbn [nfz] in Hx; try discriminate; cbn [dlt pdig dsum]; lia.
Qed.
Section Par.
Variables (P s' sp : nat).
Hypothesis HP : (1 <= P)%nat.
Hypothesis Hs : (1 <= s' <= 2 * Lp P)%nat.
Hypothesis HN : NF (blkS P s').
Hypothesis Esp : N.of_nat sp = stOf (S P) (hbS P s') (idx (blkS P s' ++ [pD])).
Hypothesis Ephi : phiO (S P) sp = (2 :: (hdd (hbS P s') :: dg (blkS P s') ++ [0; 1]) ++ [0])%nat.
Lemma par_states :
  Z.of_nat sp = 4 * Z.of_nat s' - Z.of_N (sD (blkS P s')) - (if hbS P s' then 1 else 2) /\
  UO P t1 s' = 3 * Z.of_nat s' + 2 + Z.of_nat (SW P) - Z.of_nat (hdd (hbS P s')) - Z.of_nat (dsum (dg (blkS P s'))).
Proof using HP Hs HN Esp.
  clear Ephi. destruct (rho_pos P s' HP ltac:(lia) HN) as [H1 Hr].
  destruct (parent_law P s' HP ltac:(lia) HN) as (_ & _ & _ & _ & _ & EI & _).
  pose proof (idx_blkN P (rhoS P s') Hr) as EX. fold (blkS P s') in EX. rewrite EX in EI.
  pose proof (LpN_eq P) as EL.
  split.
  - unfold stOf, lin3r20_jumpc.offR in Esp. cbn [isOdd levF] in Esp. rewrite LpN_S in Esp.
    unfold rhoS in H1, Hr, EI. unfold hbS in *.
    destruct (N.ltb_spec (LpN P) (N.of_nat s')); cbn [regN N.eqb Pos.eqb] in Esp; lia.
  - rewrite (lin3d18_late.UO_formula P s' ltac:(lia)), lin3d14_kappa.dsum_phiO0, (phiO_blkS P s' HP ltac:(lia) HN).
    cbn [dsum]. rewrite lin3d14_kappa.dsum_app. cbn [dsum]. lia.
Qed.
Theorem par_gap : Z.of_nat (7 + 3 * sp) - 3 * Z.of_nat s' = 3 * UO P t1 s' - 3 * Z.of_nat (SW P) - 6 * Z.of_nat P - 2.
Proof using HP Hs HN Esp.
  clear Ephi. destruct par_states as [E1 E2]. pose proof (sD_dsum _ HN) as ES. unfold blkS in ES at 3. rewrite blkN_length in ES.
  destruct (hbS P s'); cbn [hdd] in *; lia.
Qed.
Theorem par_cells : Z.of_nat (lin3e51_blife.clO (S P) sp) - 3 * Z.of_nat sp = - 4 * UO P t1 s' + 4 * Z.of_nat (SW P) + 12 * Z.of_nat P + 29.
Proof using HP Hs HN Esp Ephi.
  destruct par_states as [E1 E2]. pose proof (sD_dsum _ HN) as ES. unfold blkS in ES at 3. rewrite blkN_length in ES.
  unfold lin3e51_blife.clO. rewrite rl_enc, lin3d14_kappa.len_phiO, Ephi.
  cbn [dsum app]. rewrite !lin3d14_kappa.dsum_app. cbn [dsum].
  destruct (hbS P s'); cbn [hdd] in *; lia.
Qed.
End Par.
