From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e123_tg lin3e472_room lin3e213_train lin3e604_bills lin3e604_table lin3e604_parts lin3e471_path lin3e470_length lin3e246_mass lin3e216_room lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma factor12 : p4 12=16777216.
Proof. vm_compute. reflexivity. Qed.
Local Opaque p4.
Lemma add_wake p q z t : (10<=p<=q)%nat ->
 z<=12*(1048576*p4 q) -> t<=1048576*p4 q ->
 wake_total p z+t<=p4 (q+12).
Proof.
 intros P B C. unfold wake_total.
 pose proof (frozen_cells p (proj1 P)).
 pose proof (compare_p4 p q (proj2 P)).
 pose proof (four_pos q). rewrite p4_addZ,factor12. lia.
Qed.
Theorem sweep_price total : sweep_credit total -> total<=p4 (finalQ+12).
Proof.
 intros (b & z & _ & F & ->).
 exact (add_wake terminal6 finalQ z _ ltac:(unfold terminal6,finalQ;lia)
   (terminal_price _ _ F)
   (under_charge _ _ train_price (train_class terminal6 ltac:(unfold terminal6;lia)))).
Qed.
