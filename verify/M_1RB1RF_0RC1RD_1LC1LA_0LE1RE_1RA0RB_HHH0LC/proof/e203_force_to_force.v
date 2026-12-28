(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e112_to_e216_room e121_to_e202_path e136_to_e608_balance e15_to_e17_bval e17_to_e54_endl e201_to_e203_parent e53_to_e231_rear
 e56_to_e84_odd e74_to_e91_irr e74_to_e96_ind.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e203_window.
Import lin3k_phi lin3e35_kap lin3e200_size lin3e201_law lin3e201_apply.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma train_size n :
 let x:=base n in let d:=(front (t0 n)-1)%nat in
 4^Z.of_nat d=4096*(x*x)*x /\
 6*Z.of_nat (Lp d)=32768*(x*x)*x-2 /\
 3*Z.of_nat (t0 n)+1<=x /\ 1000000<=x.
Proof.
 intros x d. destruct (facts n) as (A & L & _).
 assert (M:4^Z.of_nat d=4096*(x*x)*x).
 { replace d with (6+(t0 n+t0 n+t0 n))%nat by (unfold d,front;lia).
   rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
   change (4^Z.of_nat 6) with 4096. unfold x,base,t0. ring. }
 pose proof (lin3k_phi.Lp_Z d) as P. rewrite Nat2Z.inj_succ,Z.pow_succ_r in P by lia.
 split; [exact M|]. split; [lia|exact (conj L A)].
Qed.
End lin3e203_window.

Module lin3e203_force.
Import lin3k_phi lin3e35_kap lin3e96_ind lin3e17_any lin3e82_word lin3e17_val lin3e93_sweep lin3e197_turn lin3e72_ind lin3e91_irr lin3e112_cls
 lin3e200_touch lin3e200_size lin3e112_join lin3e201_law lin3e201_apply lin3e203_window lin3e203_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition climb t h := 6*Lp (front t-1)-3-h.
Lemma forced_train n u gd G X m Z h :
 Nat.even n=false ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n u)) (dtsN (S (qE n))) ->
 permit (P0K (S (S n)+2)) G ->
 at_irr n G gd X m 2 -> received (t0 n) X 0 Z h ->
 ok_train Z (climb (t0 n) h) (front (t0 n)-1).
Proof.
 intros E D P (_ & _ & _ & V & _) (_ & _ & _ & L & C & H).
 destruct (train_size n) as (A & B & T & K).
 destruct (train_margin n u G gd E P D) as (_ & _ & I).
 destruct (layout _ (proj1 (sizes n))) as (R & _).
 destruct (Ew4 Z) as (b & J).
 unfold Eh in C. cbn [hv] in C.
 split;[intro W;rewrite W in L;discriminate|].
 split;[unfold front;lia|]. unfold climb.
 set (d:=front (t0 n)-1) in *.
 split.
 - clear - B C H J R. replace (32768*(base n*base n)*base n)%Z with (32768*(base n*base n*base n))%Z in B by ring.
   assert (M:Z.of_nat (6*Lp d-3-h)= (4*(8192*(base n*base n*base n)-Ew X+b)+1)%Z) by lia.
   apply Nat2Z.inj_le. rewrite Nat2Z.inj_mod,M. change (Z.of_nat 4) with 4%Z.
   rewrite Z.add_comm, Z.mul_comm, Z.mod_add by lia. easy.
 - set (x:=base n) in *.
   assert (M:(1000000*x<=x*x)%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (N:(1000000*(x*x)<=x*x*x)%Z) by (rewrite (Z.mul_assoc 1000000);apply Z.mul_le_mono_nonneg_r;lia).
   assert (Y:d=3*t0 n+6) by (unfold d,front;lia).
   clear - M N K T C I L Y V A B H R.
   lia.
Qed.
End lin3e203_force.
