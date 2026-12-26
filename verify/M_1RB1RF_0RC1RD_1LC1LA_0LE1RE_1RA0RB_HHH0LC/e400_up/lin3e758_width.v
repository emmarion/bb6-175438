From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e107_sweep lin3e107_cfold lin3e126_foldz lin3e131_foldw.
Import ListNotations.
From L3 Require Import lin3e111_conv lin3e213_train lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3e51_wakef lin3e51_vbf lin3e106_cons lin3e136_gap lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma linear_power p : (Z.of_nat p<=p4 p)%Z.
Proof.
 induction p;[pose proof (p4_pos 0);lia|].
 rewrite fourS. pose proof (p4_pos p). lia.
Qed.
Lemma cell_rate p : (8*Z.of_nat (Lp p)+4*Z.of_nat p+18<=34*p4 p)%Z.
Proof.
 pose proof (linear_power p). pose proof (p4_Lp p) as E. rewrite fourS in E.
 pose proof (p4_pos p). lia.
Qed.
Lemma skipped_price s p : (Z.of_N (bnW s p)<=34*p4 p)%Z.
Proof.
 pose proof (cell_rate p). pose proof (cell_rate (p-1)).
 pose proof (compare_p4 (p-1) p ltac:(lia)).
 unfold bnW,bnZ,bnX,bneed,bneedG,bneedV.
 rewrite !LpF_eq,!LpN_eq. destruct (isW s),(isZ s),(isV (kOf s));lia.
Qed.
Lemma word_price s p g :
 (Z.of_nat (length (fzBL p (N.to_nat g)))<=68*p4 p + Z.of_N (g-bnW s p))%Z.
Proof.
 pose proof (skipped_price s p). pose proof (cell_rate p). pose proof (rl_fz p).
 unfold fzBL. rewrite !length_app,flat_len,!lpow_length. cbn [length]. lia.
Qed.
Lemma visible_price p g :
 (Z.of_nat (8*Lp p+4*p+14+N.to_nat g)<=68*p4 p + Z.of_N g)%Z.
Proof. pose proof (cell_rate p). pose proof (p4_pos p). lia. Qed.
