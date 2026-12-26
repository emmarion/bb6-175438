From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e224_class.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e216_room lin3e243_place lin3e228_loop lin3e243_affine lin3e221_start lin3e137_cnt lin3e210_six lin3e243_range lin3e244_loop lin3e244_five lin3e245_fire lin3e38_up lin3e251_deposit lin3e249_room lin3e249_size lin3e246_five lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition scale256 := lastV+level5child.
Lemma size256 : N.of_nat scale256=2988587%N.
Proof. pose proof final_size5 as F. unfold final5 in F. unfold scale256. lia. Qed.
Lemma gap256 : front4 5+5<=scale256 /\ odd4 1<=scale256.
Proof.
 pose proof size256. pose proof child_size5. pose proof (proj2 (proj2 size961)).
 change (S (front4 5)) with (fourthSize 5) in *.
 unfold fourthSize in H0. unfold front4. lia.
Qed.
Lemma start256 a : (p4 scale256<=Z.of_N (a-2))%Z ->
 (p4 scale256<=Z.of_nat (N.to_nat a) /\ p4 (odd4 1)<=Z.of_nat (N.to_nat a))%Z.
Proof. intro H. pose proof (compare_p4 _ _ (proj2 gap256)). lia. Qed.
Lemma both_length ka r y : List.length (rsOf (both3 ka r y))=2.
Proof.
 destruct (two_shapes ka r 2 (post3 ka (shift3 ka 1 r) y) I) as (_ & _ & _ & _ & Len).
 exact Len.
Qed.
Lemma room1024 : 1024<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Lemma window256 : window 5 241 58 17.
Proof. apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. Qed.
