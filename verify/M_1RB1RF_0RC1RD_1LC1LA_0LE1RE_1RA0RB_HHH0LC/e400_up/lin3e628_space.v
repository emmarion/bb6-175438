From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e136_gap lin3e213_train lin3e214_end lin3e216_room lin3e240_wake lin3e126_frz2 lin3e201_budget lin3e233_middle lin3e292_space.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wide_scales4 q p := (10<=p /\ p+3<=q<=3*p)%nat.
Definition wide_separation q p := (20<=p /\ p+6<=q /\ q+4<=3*p)%nat.
Lemma wide_wake_space q p : wide_scales4 q p ->
 Z.of_nat (wakeCost q)+100<=p4 p /\ 64*p4 p<=p4 q /\
 Z.of_nat (6*Lp p)=8*p4 p-2.
Proof.
 intros (H & D). pose proof (scale_square p H).
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as A. rewrite !fourS in A.
 pose proof (p4_Lp p) as B. rewrite fourS in B.
 split;[|lia].
 unfold wakeCost. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_add,<-mf_Z. unfold mfZ.
 assert (Z.of_nat q<=3*Z.of_nat p) by lia. nia.
Qed.
Lemma wide_both_scales q p : wide_separation q p ->
 wide_scales4 q (S p) /\ wide_scales4 (S q) p /\ wide_scales4 (S q) (S p).
Proof. unfold wide_separation,wide_scales4;lia. Qed.
Lemma wide_debit_bound q p : wide_separation q p ->
 Z.of_nat (debit q)<=p4 p.
Proof.
 intros (P & Q). pose proof (cost_upper p P) as B. rewrite <-p4_eq in B.
 eapply Z.le_trans;[|exact B]. apply Nat2Z.inj_le. unfold debit.
 assert (H:(q<=4*p+7)%nat) by lia.
 assert (M:forall x y, (x<=y -> mk2 (2*x+1) x<=mk2 (2*y+1) y)%nat).
 { intros x y U. unfold mk2. repeat first [apply Nat.mul_le_mono |apply Nat.add_le_mono |lia]. }
 specialize (M _ _ H). lia.
Qed.
Lemma wide_ranges q p I : wide_separation q p -> lin3e233_middle.middle q I ->
 Z.of_nat (debit q)<=p4 p /\
 4096*p4 p<=p4 q /\ 100<=p4 p /\
 Z.of_nat (6*Lp p)=8*p4 p-2 /\ Z.of_nat (6*Lp (S p))=32*p4 p-2 /\
 Z.of_nat (wakeCost q)+100<=4*p4 p /\ p4 q<=2*I /\ I<=2*p4 q.
Proof.
 intros A H. destruct (wide_wake_space _ _ (proj1 (wide_both_scales q p A))) as (B & _ & D).
 rewrite fourS in B,D. pose proof (p4_Lp p) as E. rewrite fourS in E.
 pose proof (compare_p4 (S (S (S (S (S (S p)))))) q ltac:(destruct A;lia)) as G.
 rewrite !fourS in G.
 split;[exact (wide_debit_bound _ _ A)|]. unfold lin3e233_middle.middle in H.
 pose proof (scale_square p ltac:(destruct A;lia)). repeat split;try lia;nia.
Qed.
Local Open Scope nat_scope.
Lemma wide_fuel_bounds q p I : wide_separation q p -> lin3e233_middle.middle q I ->
 fuel q+3<=6*Lp p /\ light q+6<=6*Lp (S p) /\
 (Z.of_nat (fuel q)+6<=4*I+2 /\
 2*I+Z.of_nat (light q)+50<=8*p4 q /\ 8<=I)%Z.
Proof.
 intros S0 M. destruct (wide_ranges _ _ _ S0 M) as (A & B & C & D & E & F & H).
 unfold debit in A. unfold wakeCost in F. unfold fuel,light. lia.
Qed.
