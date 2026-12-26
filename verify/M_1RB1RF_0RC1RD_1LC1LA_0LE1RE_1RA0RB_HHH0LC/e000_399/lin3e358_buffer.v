From L3 Require lin3e91_inst.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e197_dash lin3e206_toll lin3e358_cover lin3e332_fold lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma protected (P:N) : (62818<=P)%N ->
 4^62802<=p4 (N.to_nat P-16).
Proof. intro H. rewrite p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma discount P : (16<=P)%N ->
 p4 (N.to_nat P-15)=4*p4 (N.to_nat P-16).
Proof.
 intro H. replace (N.to_nat P-15)%nat with (S (N.to_nat P-16)) by lia. apply fourS.
Qed.
Definition reserve6 := p4 (N.to_nat 16411559-16).
Lemma extra_room : credit 2+9*Z.of_N 16411559+5<=reserve6.
Proof.
 unfold credit. rewrite !p4_eq.
 assert (E:Z.of_nat (S (wide (P0K (S (S 2)+2))))=62800) by (vm_compute; reflexivity).
 rewrite E. change (Z.of_N 16411559) with 16411559.
 assert (B:2^62810+3*4^62800+9*16411559+5<=4^62802)
    by (apply Z.leb_le; vm_compute; reflexivity).
 pose proof lin3e91_inst.e4_thrD as T.
 exact (Z.le_trans _ _ _ (compare_new _ _ _ _ T B) (protected 16411559 ltac:(discriminate))).
Qed.
Lemma budget_algebra a b c d :
 d=4*b -> a+9*c+5<=b -> a+3*b<=d-9*c-5.
Proof. intros. lia. Qed.
Lemma price_credit : credit 2+3*reserve6<=level_price-9*Z.of_N 16411559-5.
Proof.
 exact (budget_algebra (credit 2) reserve6 (Z.of_N 16411559) level_price
  (discount 16411559 ltac:(discriminate)) extra_room).
Qed.
