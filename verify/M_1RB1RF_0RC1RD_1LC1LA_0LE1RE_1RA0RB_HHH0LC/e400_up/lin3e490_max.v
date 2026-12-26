From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e17_law lin3e38_lvk lin3e213_train lin3e361_merge lin3e361_zero lin3e361_end lin3e485_same lin3e222_guard lin3e213_contact lin3e222_child lin3e365_bound lin3e38_l1c lin3e490_anchor lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma saved_ceiling ka v c b : (3<=ka)%nat -> (5<=i0K ka)%nat ->
 saved ka v c b -> let g:=gap_at_six ka in
 Z.of_nat (afterChild ka (remainE (PK ka) g b))<=Z.of_nat v.
Proof.
 intros H J (_ & C & E & P & Q & Z & L) g. fold g in P,Z,L.
 pose proof (left_ceiling ka 4 c v H J C).
 pose proof (exit_scale _ _ P) as ((M & U) & _).
 pose proof (base_range (sizeE (PK ka))).
 pose proof (four_pos (S (PK ka))).
 pose proof (ccU_K ka H) as D.
 pose proof (lin3e17_law.LpN_Z (childWidth ka)) as A. rewrite <-p4_eq in A.
 pose proof (lin3e38_lvk.p4_lin (S (childWidth ka)) ltac:(unfold childWidth,PK;lia)) as F.
 rewrite <-p4_eq in F. unfold childWidth in A,F. unfold afterChild,remainE. lia.
Qed.
