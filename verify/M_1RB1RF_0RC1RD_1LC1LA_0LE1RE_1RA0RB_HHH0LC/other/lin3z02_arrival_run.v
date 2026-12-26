From BusyCoq Require TM.
From L3 Require lin3e53_q3d lin3z09_blank.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e96_ind lin3b1_jump.
Import ListNotations.
From L3 Require lin3e51_wakef lin3e52_even lin3e53_e3 lin3e60_k5.
From L3 Require Import lin3e17_val lin3e72_ind lin3e91_irr lin3e112_cls lin3e112_join lin3e112_i4 lin3e96_inst lin3z02_inst5 .
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation rear := lin3e60_k5.g1r.
Local Notation far5 := (lin3e51_wakef.fzB 11773
 ([S1] *> [S0]^^(N.to_nat rear) *> lin3e52_even.fzV lin3e53_e3.e3_P 0inf)).
Lemma arrival :
 exists gd, Z.of_nat gd=gDeath 3 (seqL 2) (Fb0of 1 (aEBN 1 0%N)) (dtsN (S (qE 1))) /\
 c0 -[tm]->+ DthAt 2 (Z.to_N (Fb1I 3 (seqL 2) lin3e53_q3d.q3_Fb (dtsN 3924))) true gd far5.
Proof.
 destruct inst5 as (s & c & U & gd & E & I & R).
 exists gd. split.
 - rewrite l4_Fb0. replace (S (qE 1)) with 3924 by (rewrite lin3e112_i4.q1;reflexivity). exact I.
 - pose proof lin3z09_blank.blank_E3 as B. rewrite <- Lpin1,E in B.
   rewrite <- phiFN_eq, N2Nat.id in R. exact (evstep_progress_trans _ _ _ _ B R).
Qed.
