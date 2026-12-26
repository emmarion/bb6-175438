From BusyCoq Require Helper.
From L3 Require lin3e52_odd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b1_jump lin3c3_marker lin3d25_train lin3s11_tape lin3e51_wake lin3e126_dv lin3e81_i4 lin3e91_sweep lin3e96_ind.
From Coq Require Import Lia Arith List NArith.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma finish_train k :
 mk6 *> lin3s11_tape.trainS (1+k) k (rs (tl0 lin3e52_odd.WdV) 0inf) =
 trainR (dts (2+k)) (Dv *> 0inf).
Proof.
 induction k as [|k IH].
 - vm_compute. reflexivity.
 - rewrite !Nat.add_succ_r.
   cbn [lin3s11_tape.trainS Nat.pred dts trainR].
   rewrite LpN_eq,N2Nat.inj_mul,Nat2N.id.
   change (N.to_nat 6) with 6. rewrite <-IH. reflexivity.
Qed.
Theorem far_odd_train P : 2<=P ->
 farS (FarO P)=trainR (dts P) (Dv *> 0inf).
Proof.
 intros H. cbn [farS]. unfold lin3e91_sweep.XO.
 rewrite lin3e81_i4.retS_vKN.
 pose proof (finish_train (P-2)) as E.
 replace (2+(P-2)) with P in E by lia. exact E.
Qed.
