From L3 Require lin3e17_law lin3e203_parent lin3e213_pair lin3e213_train lin3e216_five lin3e216_room lin3e218_pair lin3e218_return lin3e220_choice lin3e221_full lin3e221_loop lin3e221_moves lin3e221_next lin3e222_child lin3e222_guard lin3e222_pair lin3e35_kap lin3e35_wok lin3e36_res lin3e36_resK lin3e38_cyc lin3e38_l1c lin3e92_inv lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e35_kap lin3e36_res lin3e36_resK lin3e213_pair lin3e203_parent lin3e216_five lin3e216_room lin3e218_pair lin3e218_return lin3e92_inv lin3e35_wok lin3e220_choice lin3e38_l1c lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_full lin3e221_loop lin3e221_moves lin3e221_next lin3e222_pair lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma small_four i t : 9<=i<=15 -> t<=2 -> 8*t+26<=4*i -> mergeOK 5 i t.
Proof.
 intros I T D. apply regular_index;[lia| |apply range_five;lia].
 unfold valOKh. change (2*Z.of_nat (hK 5)+2)%Z with 20%Z. lia.
Qed.
Local Opaque lin3e221_place.gapAfter countM residueM realGap signedM afterChild.
Lemma test15 : childOK 5 15 4 w14.
Proof.
 exact (next_test 5 9 0 ltac:(lia)
   (small_four 9 0 ltac:(lia) ltac:(lia) ltac:(lia))
   (small_four 11 1 ltac:(lia) ltac:(lia) ltac:(lia))
   (proj1 (small_four 13 1 ltac:(lia) ltac:(lia) ltac:(lia))) merge15).
Qed.
Lemma fit16 : fitsK 5 13.
Proof.
 unfold fitsK. change (i0K 5) with 4. unfold PbK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Definition behind v g := residueM 5 11 3 (realGap 1 1 v g).
Lemma pay_bound ka z g : 3<=ka -> S (S (sizeM ka))<=z ->
 (p4 z<=Z.of_nat g)%Z ->
 (ccUK ka<=Z.of_nat g)%Z /\ (p4 z<=2*Z.of_nat (afterChild ka g))%Z.
Proof.
 intros K T Z0.
 destruct (gap_child ka z g K ltac:(lia) Z0) as (C & E & R).
 split;[exact C|].
 pose proof (ccU_K ka K) as X.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as L.
 rewrite <-p4_eq,<- (proj1 (width_eq ka)) in L.
 pose proof (compare_p4 _ _ T) as Y. rewrite !fourS in Y.
 fold (childWidth ka) in X,E. clear - E X Y L Z0. lia.
Qed.
Lemma deep_enough n : S (S (sizeM (level n)))<=depth n.
Proof. unfold level,depth,height,sizeV. lia. Qed.
Lemma pay16 v g h : ready_pair 1 5 1 v g h ->
 (ccUK 5<=Z.of_nat (behind v g))%Z /\
 (p4 (depth 1)<=2*Z.of_nat (afterChild 5 (behind v g)))%Z.
Proof.
 intro H. destruct (actual_carry _ _ _ _ _ _ H) as (_ & _ & _ & Z0).
 exact (pay_bound (level 1) _ _ ltac:(unfold level;lia) (deep_enough 1) Z0).
Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque P0K sizeM PK depth above childWidth lin3e137_cnt.cntA lin3e78_old.chk.
