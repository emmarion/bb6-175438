From L3 Require perf04_lp.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e84_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e206_toll lin3e472_cost lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition finalQ := N.to_nat 262914490.
Lemma seven_level : Z.of_nat (P0K 7)=125607.
Proof. unfold P0K. rewrite N_nat_Z. vm_compute. reflexivity. Qed.
Lemma seven_cost : credit 3+12*Z.of_nat finalQ+12<=4^251220.
Proof.
 apply (Z.le_trans _ (ceiling 3+12*Z.of_nat finalQ+12)).
 - pose proof (upper_credit 3 eq_refl). lia.
 - unfold ceiling,finalQ. rewrite (lp_S 3),perf04_lp.lp4_eq,N_nat_Z.
   change (S (S 3)+2)%nat with 7%nat. rewrite seven_level.
   change (Z.of_nat 15698) with 15698.
   replace (Z.of_nat (4*15698+10)) with 62802 by
     (rewrite Nat2Z.inj_add,Nat2Z.inj_mul;reflexivity).
   apply Z.leb_le. vm_cast_no_check (eq_refl true).
Qed.
Lemma seven_room : credit 3+12*Z.of_nat finalQ+12<=p4 (finalQ-17).
Proof.
 eapply Z.le_trans;[exact seven_cost|]. rewrite p4_eq. apply Z.pow_le_mono_r;[lia|].
 unfold finalQ. lia.
Qed.
