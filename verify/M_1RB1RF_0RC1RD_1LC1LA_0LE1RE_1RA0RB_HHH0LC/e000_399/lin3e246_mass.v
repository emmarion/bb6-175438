From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e236_deposit lin3e238_guard lin3e238_cross lin3e239_band lin3e239_edge lin3e213_train lin3e136_gap lin3e216_room lin3e38_sz lin3e39_sz lin3e42_fast lin3e98_frz0 lin3e107_cfold lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma frozen_cells p : (10<=p)%nat -> Z.of_nat (length (fzBL p (Nfz p)))<=16*p4 p.
Proof.
 intro P. pose proof (frz_room0 p) as H.
 unfold fzBL. rewrite !length_app,flat_len,!lpow_length.
 cbn [rl rtl length] in H |- *.
 pose proof (p4_Lp p) as L. rewrite fourS in L.
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as R. rewrite <-p4_eq in R. lia.
Qed.
Lemma small_mass ka r h :
 (3<=ka)%nat -> allows3 ka r -> 2*Z.of_nat h<=p4 (even4 ka) ->
 Z.of_nat (mass4 ka r h)<=p4 (even4 ka).
Proof.
 intros K C B. destruct (allows_range _ _ C) as (R & A).
 set (P:=front3 ka) in *.
 assert (H:RegSz P) by exact (proj1 (regA_PL ka 2 K)).
 pose proof (L_A P H). pose proof (n_A P H). pose proof (A_big P H).
 pose proof (OGPE_R P H).
 assert (G:4^Z.of_nat P*64<=p4 (even4 ka)).
 { rewrite <-p4_eq. pose proof (compare_p4 (S (S (S P))) (even4 ka)
     ltac:(unfold even4,P;lia)) as U. rewrite !fourS in U. lia. }
 unfold mass4. fold P. rewrite Z2Nat.id by lia. lia.
Qed.
