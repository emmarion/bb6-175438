From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e123_chk lin3e123_data lin3e38_lvl lin3e344_word lin3e131_fz lin3e344_train lin3e340_pack lin3e468_piece lin3e467_plan lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition last6 := last_classes (PL 6 3) (PL 6 4).
Definition after_last : cst := (K1,0,3,85822302%N,999992316%Z).
Definition compact_last :=
 [A (repeat (GBm 3 8038740 8038741) 24 ++ repeat (GBm 3 32154964 32154965) 6 ++
   [DBt 16077480 1;DBt 1 16077479;DBt 0 1]) 1 64309928 64309929;
  JOc (OBb 32154963 3 128619860 128619861)].
Lemma last_numbers : last6=compact_last.
Proof.
 assert (E:Z.of_nat (PL 6 2)=1004840%Z) by (vm_compute;reflexivity).
 assert (F:Z.of_nat (PL 6 3)=4019368%Z) by (change (Z.of_nat (Pnx (PL 6 2))=4019368%Z);unfold Pnx;lia).
 assert (G:Z.of_nat (PL 6 4)=16077480%Z) by (change (Z.of_nat (Pnx (PL 6 3))=16077480%Z);unfold Pnx;lia).
 assert (X:N.of_nat (PL 6 4)=16077480%N) by lia.
 assert (Y:N.of_nat (PL 6 4-1)=16077479%N) by lia.
 assert (Z0:N.of_nat (2*PL 6 4+3)=32154963%N) by lia.
 unfold last6,last_classes,high_word,high_item,labels,long_train.
 rewrite F,G,X,Y,Z0. reflexivity.
Qed.
Lemma last_test6 : cchk after_frozen last6=Some after_last.
Proof. rewrite last_numbers. vm_compute. reflexivity. Qed.
Lemma last_free6 : Forall fzI last6.
Proof.
 rewrite last_numbers. constructor;[exact I|]. constructor;[|constructor].
 apply (fzbN_ok 32154963%N 13). vm_compute. reflexivity.
Qed.
