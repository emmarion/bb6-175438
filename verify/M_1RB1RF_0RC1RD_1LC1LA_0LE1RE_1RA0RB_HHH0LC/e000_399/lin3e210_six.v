From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3k_phi lin3w_wipe lin3e16_res lin3e35_kap lin3e36_res lin3e78_old lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e205_turn lin3e205_pair lin3e36_resK.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma count m : Nat.even m=true -> cntA m true=cntF m.
Proof. intro E. unfold cntA,cntF. rewrite E. reflexivity. Qed.
Lemma small n : Z.of_nat n=1957%Z -> 6<=n.
Proof. lia. Qed.
Lemma sub6 n : 6<=n -> n-4=S (S (n-6)).
Proof. lia. Qed.
Definition left6 L := resN L (List.map (lin3e78_old.chk 5) (seq 7 (cntA 2 true-6))).
Local Opaque cntA lin3e78_old.chk P0K.
Lemma take2 L (f:nat->nat*list ps) n v r :
 lin3w_wipe.CHr (resN L (List.map f (seq 5 (S (S n))))) [2;v] [Tp] r =
 lin3w_wipe.CHr (resN (resN L (List.map f (seq 7 n))) [f 5;f 6]) [2;v] [Tp] r.
Proof. cbn [seq List.map]. destruct (f 5),(f 6). reflexivity. Qed.
Lemma six_input L v r :
 lin3w_wipe.CHr (residual 2 true L) [2;v] [Tp] r =
 input 5 (i0K 5+1) v (left6 L) r.
Proof.
 unfold residual,left6,input. cbv zeta.
 assert (T: 6<=cntA 2 true).
 { destruct cntF_vals as (_ & F & _). rewrite (count 2 eq_refl). exact (small _ F). }
 rewrite (sub6 _ T). change (S 2+2) with 5. change (i0K 5+1) with 5. change (1+4) with 5. exact (take2 L (lin3e78_old.chk 5) (cntA 2 true-6) v r).
Qed.
Lemma enough5 : fitsK 5 3.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
