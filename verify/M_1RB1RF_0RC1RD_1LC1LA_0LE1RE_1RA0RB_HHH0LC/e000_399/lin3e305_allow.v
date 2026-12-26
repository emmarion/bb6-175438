From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e303_number lin3e305_rate.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition expense A b i :=
 match i with
 | O=>3*Z.of_nat A+20*Z.of_nat b
 | S O=>Z.of_nat A+4*Z.of_nat b
 | _=>0 end.
Definition allowance A b J i n :=
 152*depth_unit i*Z.of_nat J*depth_unit n+
 43*depth_unit i*(depth_unit n-1)+6*depth_unit n+expense A b i+4.
Lemma markers_nonzero A b i n : (0<marks A b i n)%nat.
Proof.
 pose proof (Nat.pow_nonzero 4 n ltac:(lia)).
 destruct i as [|[|i]];unfold marks;lia.
Qed.
Lemma expense_step A b i n :
 expense A b (S i)+2*Z.of_nat (marks A b i n)<=expense A b i+4*depth_unit n.
Proof.
 unfold depth_unit. pose proof (Nat.div_mod A 4 ltac:(lia)). destruct i as [|[|i]];unfold marks,expense;lia.
Qed.
Lemma expense_pos A b i : 0<=expense A b i.
Proof. destruct i as [|[|i]];unfold expense;lia. Qed.
Local Opaque expense marks.
Lemma allowance_local A b J i n :
 4+2*Z.of_nat (marks A b i n)+152*depth_unit i*Z.of_nat (J*4^n)<=
 allowance A b J i n.
Proof.
 unfold allowance. rewrite Nat2Z.inj_mul. fold (depth_unit n).
 pose proof (depth_pos n). pose proof (depth_pos i).
 pose proof (expense_step A b i n). pose proof (expense_pos A b (S i)).
 assert (0<=43*depth_unit i*(depth_unit n-1)) by nia.
 rewrite !Z.mul_assoc. lia.
Qed.
Lemma allowance_pos A b J i n : 0<=allowance A b J i n.
Proof.
 eapply Z.le_trans;[|exact (allowance_local A b J i n)].
 pose proof (depth_pos i). nia.
Qed.
Lemma allowance_step A b J i n :
 allowance A b J (S i) n+129*depth_unit i+2*Z.of_nat (marks A b i (S n))<=
 allowance A b J i (S n).
Proof.
 unfold allowance. pose proof (expense_step A b i (S n)) as H.
 rewrite depth_step in H. rewrite !depth_step.
 pose proof (depth_pos n). nia.
Qed.
