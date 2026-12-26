From Coq Require Import List Arith Lia NArith ZArith.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e230_fire lin3e213_train lin3e216_room lin3e221_loop lin3e233_pass lin3e233_train lin3e234_scale lin3e234_down lin3e233_middle lin3e213_contact lin3m2_ahalf lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma carry_reserve n z I b : (even3 n<=z)%nat ->
 middle (third (level n)) I -> 16*p4 z<=Z.of_nat b ->
 8*p4 z<=Z.of_nat (evenRemain n I b).
Proof.
 intros H M B.
 pose proof (proj2 (train_scale n)) as F.
 pose proof (proj1 (proj2 (train3_range _ _ _ F M))) as A.
 pose proof (compare_p4 _ _ H) as T.
 pose proof (base_range (even3 n)) as C.
 pose proof (proj1 (cOv_spec (even3 n))) as O.
 set (q:=z3 (third (level n)) (span3 n)) in *.
 assert (Y:p4 (even3 n)=64*p4 q).
 { change (p4 (S (S (S q)))=64*p4 q). rewrite !fourS. lia. }
 pose proof (p4_lin (even3 n) ltac:(unfold even3,z3;lia)) as J. rewrite <-p4_eq in J.
 unfold evenRemain,evenValue. fold q. lia.
Qed.
