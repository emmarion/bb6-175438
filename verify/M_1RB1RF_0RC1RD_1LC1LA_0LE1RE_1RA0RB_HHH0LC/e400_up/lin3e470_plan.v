From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e123_chk lin3e123_data lin3e38_lvl lin3e344_train lin3e469_plan lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition loose6 r := A (long_train (Pnx (PL 6 4))) r 128619856 257239720.
Definition small6 r := A [DBt 64309928 1;DBt 1 64309927;DBt 0 1] r 128619856 257239720.
Definition after_loose r : cst := (KE,1,r,150132233%N,999992308%Z).
Lemma label6 : Z.of_nat (Pnx (PL 6 4))=64309928%Z.
Proof.
 assert (E:Z.of_nat (PL 6 2)=1004840%Z) by (vm_compute;reflexivity).
 change (Z.of_nat (Pnx (Pnx (Pnx (PL 6 2))))=64309928%Z).
 unfold Pnx. lia.
Qed.
Lemma loose_compact r : loose6 r=small6 r.
Proof.
 pose proof label6.
 assert (X:N.of_nat (Pnx (PL 6 4))=64309928%N) by lia.
 assert (Y:N.of_nat (Pnx (PL 6 4)-1)=64309927%N) by lia.
 unfold loose6,long_train. rewrite X,Y. reflexivity.
Qed.
Lemma loose_test r : r<4 ->
 cchk after_last [loose6 (Z.of_nat r)]=Some (after_loose r).
Proof.
 intro H. rewrite loose_compact.
 destruct r as [|[|[|[|r]]]];try lia;vm_compute;reflexivity.
Qed.
