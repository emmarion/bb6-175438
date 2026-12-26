From BusyCoq Require TM.
From L3 Require lin3e25_sg2a lin3e25_sg2b lin3e25_sg2c lin3e25_sg2d lin3e25_sg2e lin3e25_sg2f lin3e25_sg2g.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e25_sim lin3e25_ck2.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma init_run19 : denote rc0 -[tm]->* denote ck19.
Proof.
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2a.seg1)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2a.seg2)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2a.seg3)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2b.seg4)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2b.seg5)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2b.seg6)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2c.seg7)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2c.seg8)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2c.seg9)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2d.seg10)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2d.seg11)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2d.seg12)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2e.seg13)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2e.seg14)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2e.seg15)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2f.seg16)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2f.seg17)|].
  eapply evstep_trans; [exact (sim_run _ _ _ _ lin3e25_sg2f.seg18)|].
  exact (sim_run _ _ _ _ lin3e25_sg2g.seg19).
Qed.
Theorem blank_ck19 : c0 -[tm]->* denote ck19.
Proof. rewrite <- denote_rc0. exact init_run19. Qed.
