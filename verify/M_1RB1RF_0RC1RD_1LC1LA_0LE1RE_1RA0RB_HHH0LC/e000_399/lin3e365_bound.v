From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e17_law lin3e38_lvk lin3e208_value lin3e209_supply lin3e216_room lin3e213_train lin3e226_descent lin3e214_end lin3e20_zone lin3e361_end lin3e361_merge lin3e361_zero lin3e213_contact lin3e359_end lin3e360_pair lin3e360_head lin3e360_gap lin3e365_anchor lin3e222_guard lin3e222_child lin3e213_pair lin3e38_l1c lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma left_ceiling ka i c v :
 (3<=ka)%nat -> (S i<=i0K ka)%nat -> (c<=4)%nat ->
 leftE ka i c v<=Z.of_nat v.
Proof.
 intros H J C. pose proof (offset_upper ka i c H J C).
 pose proof (high_value ka i H J) as A. rewrite fourS in A.
 pose proof (four_pos (P0K ka)). pose proof (four_pos (S (baseE ka))).
 unfold leftE,exitCost. lia.
Qed.
Lemma gap_ceiling ka a v c b g : (3<=ka)%nat -> (5<=i0K ka)%nat ->
 anchored ka a v c b g ->
 Z.of_nat (afterChild ka (remainE (PK ka) g b))<=Z.of_nat v.
Proof.
 intros H J (_ & C & E & _ & P & Q & Z & L).
 pose proof (left_ceiling ka 4 c v H J C).
 pose proof (exit_scale _ _ P) as ((M & U) & _).
 pose proof (base_range (sizeE (PK ka))).
 pose proof (four_pos (S (PK ka))).
 pose proof (ccU_K ka H) as D.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as A. rewrite <-p4_eq in A.
 pose proof (lin3e38_lvk.p4_lin (S (childWidth ka)) ltac:(unfold childWidth,PK;lia)) as F.
 rewrite <-p4_eq in F. unfold childWidth in A,F. unfold afterChild,remainE. lia.
Qed.
Lemma available ka v : (3<=ka)%nat ->
 let q:=next_size (P0K ka) in let z:=sizeM ka in
 Z.of_nat v<=3*p4 (S q) -> Z.of_nat v<=p4 z*p4 z.
Proof.
 intros H q z V. rewrite <-p4plus.
 pose proof (compare_p4 (S (S q)) (z+z)
  ltac:(unfold q,z,sizeM,PEof,PK,next_size,end_size,tsize;lia)) as T.
 rewrite fourS in T. pose proof (four_pos (S q)). lia.
Qed.
