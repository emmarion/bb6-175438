From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit lin3e238_cross lin3e239_band lin3e42_fast lin3e98_frz0 lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e242_fall lin3e136_gap lin3e239_edge lin3e38_lvl lin3e351_fee lin3e238_guard lin3e39_inst lin3e39_sz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma joined_price q p D B g :
 (Nfz p<=g)%nat ->
 (credit4 q p D B+rest4 q p D g) mod 4 =
 (Z.of_nat B+Z.of_nat g-Z.of_nat (Nfz p)+2) mod 4.
Proof.
 intro G. pose proof (frz_room0 p) as H.
 unfold credit4,rest4,gdead,fzBL. rewrite !length_app,flat_len,!lpow_length.
 cbn [rl rtl length] in H |- *. lia.
Qed.
Lemma incoming_price ka r h :
 (3<=ka)%nat -> row_res ka -> allows3 ka r ->
 Z.of_nat (mass4 ka r h) mod 4=(Z.of_nat h+2) mod 4.
Proof.
 intros K Res R.
 pose proof (Res _ (proj1 (proj1 R))) as M.
 pose proof (proj1 (allows_range _ _ R)) as U.
 set (P:=front3 ka).
 assert (A:RegA P) by exact (regA_PL ka 2 K).
 assert (Z0:Z.of_nat P mod 4=0) by
    (change (Z.of_nat (PL ka 2) mod 4=0);destruct (PL_mod4 ka 1);lia).
 pose proof (OGPE_R P (proj1 A)).
 unfold mass4. fold P. rewrite Z2Nat.id by lia. lia.
Qed.
Theorem sum_price ka p r h g D :
 (3<=ka)%nat -> row_res ka -> allows3 ka r -> (Nfz p<=g)%nat ->
 (credit4 (even4 ka) p D (mass4 ka r h)+rest4 (even4 ka) p D g) mod 4=
 (Z.of_nat h+Z.of_nat g-Z.of_nat (Nfz p)) mod 4.
Proof.
 intros K M R G. rewrite joined_price by exact G.
 pose proof (incoming_price _ _ h K M R). lia.
Qed.
