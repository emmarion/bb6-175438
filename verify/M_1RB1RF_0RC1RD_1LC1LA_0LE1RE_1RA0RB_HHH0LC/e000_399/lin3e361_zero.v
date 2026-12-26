From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3b1_jump lin3m2_ahalf.
Import ListNotations.
From L3 Require Import lin3e190_merge lin3e38_lvk lin3e361_train lin3e361_end lin3e213_contact lin3e191_boundary lin3e361_merge lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition zerosE q g b :=
 Z.to_nat (Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g).
Definition countE q g b :=
 trainBill q g+b-(cellsFN (evenF (sizeE q)) 0 + zerosE q g b).
Definition remainE q g b := zerosE q g b-cOv (sizeE q).
Definition stackE q g b l K r :=
 lin3w_wipe.CHr l K (repeat Tp (S (3+countE q g b)))
  (WOv (sizeE q) *> [S0]^^(remainE q g b) *> r).
Theorem short_zero q g b : short_space q g -> long_space q b ->
 (Z.of_nat (zerosE q g b)=Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g /\
  12*p4 (sizeE q)<=Z.of_nat (remainE q g b))%Z /\
 forall l K r, near q g (ls l K) b r -[tm]->+ stackE q g b l K r.
Proof.
 intros F D. pose proof (exit_scale _ _ F) as ((_ & U) & _).
 pose proof (base_range (sizeE q)) as A.
 pose proof (lin3e38_lvk.p4_lin (sizeE q) ltac:(unfold sizeE,tailSize;destruct F;lia)) as L.
 rewrite <-p4_eq in L. pose proof (proj1 (cOv_spec (sizeE q))) as C.
 assert (S1:10<=sizeE q) by (unfold sizeE,tailSize;destruct F;lia).
 assert (Z:(Z.of_nat (zerosE q g b)=Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g)%Z)
   by (unfold zerosE;unfold long_space in D;lia).
 assert (M:cOv (sizeE q)<=zerosE q g b) by (unfold long_space in D;lia).
 split;[split;[exact Z|unfold remainE;unfold long_space in D;lia]|].
 intros l K r. destruct (merge_paid q g b (ls l K) r F D) as (X & n & h & W & Run).
 assert (Cut:cutoff (evenF (sizeE q)) 0 (zerosE q g b)
   (valueE q g-Z.of_nat b+bias [] (sizeE q) tE)%Z).
 { split;[apply N.le_0_l|]. split;[unfold offset;unfold lin3e213_contact.base in Z;lia|left;reflexivity]. }
 pose proof (converge KE _ _ _ _ _ _ _ (ls l K) r 0 (zerosE q g b) ltac:(discriminate) W Cut) as T.
 eapply evstep_progress_trans;[exact Run|]. eapply evstep_progress_trans;[exact T|].
 pose proof (bc_ovf_x (sizeE q) 0 l K (countE q g b) (remainE q g b) r (Lp_pos _)) as B.
 replace (usedF (FE (sizeE q) tE) 0 0+cOv (sizeE q)+remainE q g b)
  with (zerosE q g b) in B by (unfold usedF,remainE;rewrite Nat.sub_diag;cbn [Nat.add Nat.mul];lia).
 unfold scene. change 0%N with (N.of_nat 0). rewrite phiFN_eq. exact B.
Qed.
