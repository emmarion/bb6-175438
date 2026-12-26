From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e251_deposit lin3e368_opening lin3e386_fund.
Import ListNotations.
From L3 Require Import lin3e388_link lin3e391_margin lin3e20_zone lin3e279_rows lin3e233_mark lin3e233_train lin3e366_train lin3e379_both.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition outgoing n := child_size (threeD (level n) 3).
Definition acrossSize n := sizeD (outgoing n) (returnSize n-2).
Lemma scales_out n : branch n=false -> scales3 (outgoing n) (returnSize n-2).
Proof.
 intros H. destruct (return_spacing n H) as (B & U & _).
 change (outgoing n) with (S (Pnx (front4 (level n)))).
 assert (A:8<=front4 (level n)) by (unfold front4,Pnx;lia).
 unfold scales3,Pnx in *. lia.
Qed.
Lemma across_size n : branch n=false ->
 acrossSize n=outgoing n+returnSize n+3.
Proof.
 intro H. pose proof (scales_out _ H) as [A B].
 unfold acrossSize,sizeD,z3. lia.
Qed.
Lemma six_sizes :
 Z.of_nat (outgoing 2)=16077481%Z /\ Z.of_nat (acrossSize 2)=32060764%Z.
Proof.
 assert (Q:Z.of_nat (outgoing 2)=16077481%Z).
 { change (outgoing 2) with (S (Pnx (front4 6))).
   pose proof (proj2 contact_sizes) as P.
   change (Z.of_nat (S (front4 6))=4019369%Z) in P.
   unfold Pnx. rewrite Nat2Z.inj_succ,Nat2Z.inj_add,Nat2Z.inj_mul.
   rewrite Nat2Z.inj_succ in P. lia. }
 split;[exact Q|]. rewrite across_size by reflexivity.
 rewrite !Nat2Z.inj_add,Q,six_height. reflexivity.
Qed.
