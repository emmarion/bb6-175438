From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3b1_jump lin3r20_round.
Import ListNotations.
From L3 Require Import lin3e17_law lin3e190_merge lin3e38_lvk lin3e213_train lin3e92_crossz lin3e115_entry lin3e219_cost lin3e362_gate lin3e92_inv lin3e362_place lin3e361_train lin3e361_end lin3e361_merge lin3e361_zero lin3e213_contact lin3r13_psi lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition independent q g :=
 Z.of_nat (trainBill q g)+valueE q g+bias [] (sizeE q) tE.
Lemma counter_exact q g b : short_space q g ->
 Z.of_nat (zerosE q g b)=Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g ->
 Z.of_nat (countE q g b)=independent q g /\
 29*p4 (tailSize q)<=independent q g.
Proof.
 intros F B. pose proof (four_pos (S q)). set (z:=p4 (S q)).
 pose proof (proj2 (train_end q g (Z.to_N z) F ltac:(unfold z;lia))) as U.
 pose proof (lin3e38_lvk.p4_lin (tailSize q) ltac:(destruct F;unfold tailSize;lia)) as T.
 rewrite <-p4_eq in T.
 assert (K:29*p4 (tailSize q)<=independent q g).
 { unfold independent,lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. unfold sizeE,tailSize in *. lia. }
 split;[|exact K]. pose proof (four_pos (tailSize q)).
 unfold countE,independent in *. unfold lin3e213_contact.base,psi in B. lia.
Qed.
Lemma price_bound ka a : (3<=ka)%nat -> can_enter ka a ->
 price10 ka a<=44*p4 (PK ka).
Proof.
 intros H (_ & V & D).
 destruct (remT_range ka H (i6K ka a) 2 (le_n 2) ltac:(unfold expOK,valOK in *;lia) D) as [M _].
 pose proof (kr_max ka H). pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 rewrite <-p4_eq,fourS in U. unfold price10. lia.
Qed.
