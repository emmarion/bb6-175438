From L3 Require lin3e124_cnt lin3e56_k5 lin3e63_step lin3e72_ind lin3e74_rec lin3e81_inst.
From Coq Require Import Lia ZArith.
Lemma c5 : lin3e63_step.kOf (lin3e72_ind.seqL 2) = 1958%nat.
Proof. pose proof lin3e124_cnt.kOf_l2 as H. lia. Qed.
Lemma k5v : lin3e63_step.kOf lin3e56_k5.lv5 = 1958%nat.
Proof. rewrite <-(lin3e81_inst.setM_kOf lin3e56_k5.lv5 0 0),<-lin3e74_rec.seq2_eq. exact c5. Qed.
