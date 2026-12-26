From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e529_send lin3e529_rows lin3e529_join lin3e407_ledger lin3e359_return lin3e371_end lin3e214_end lin3e213_train lin3e203_ret lin3e366_train lin3e279_rows.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma price_mod ds ss r e :
 (snd (quote ds ss r e) mod 4=0)%Z.
Proof.
 revert ss r. induction ds as [|d t IH];intros ss r;[reflexivity|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] u];try reflexivity.
 destruct t as [|d1 t].
 - cbn [quote pricePair snd]. apply bill_mod.
 - apply IH.
Qed.
Lemma fresh_mod q p d :
 (debtR (endHeight q p) (endValue q p d) mod 4=0)%Z.
Proof. unfold debtR,endValue,dvValue. rewrite fourS. lia. Qed.
Lemma gap_mod g f cost :
 (Z.of_nat g=Z.of_nat f-cost)%Z -> (cost mod 4=0)%Z -> g mod 4=f mod 4.
Proof. intros H C. apply Nat2Z.inj. rewrite !Nat2Z.inj_mod. lia. Qed.
Lemma back_mod ds ss r e f :
 (2*power (sizeD (child_size ds) (e-2))<=Z.of_nat f)%Z ->
 fundedResult ds ss r e ->
 Z.to_nat (Z.of_nat f-snd (quote ds ss r e)) mod 4=f mod 4.
Proof.
 intros F (_ & C). eapply gap_mod;[|exact (price_mod ds ss r e)].
 rewrite Z2Nat.id by lia. reflexivity.
Qed.
