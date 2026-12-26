From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e105_skel.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e83_law lin3e92_crossz lin3e92_inv lin3e134_tok lin3e134_inst lin3e707_token lin3e708_poly lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma power_units k :
 let A:=2^pK k in
 p4 (P0K k)=A*A /\ p4 (PK k)=16*(A*A*A*A).
Proof.
 intro A. unfold A. rewrite !p4_eq,!pow4_2 by lia.
 replace 16 with (2^4) by reflexivity. unfold PK,pK.
 split;rewrite <- !Z.pow_add_r by lia;f_equal;lia.
Qed.
Lemma over_price k i j :
 (3<=k)%nat -> (2<=j)%nat -> expOK i (S j) ->
 capK k<=tokJ k i j -> Yq k i (S j)<=2^pK k.
Proof.
 intros K J X T.
 pose proof (proj1 (cross_Y k K i j J ltac:(unfold expZ,expOK in *;lia)) T).
 pose proof (Yq_j1 k K i j J X). pose proof (A_big k K). lia.
Qed.
Theorem full_price k i j :
 (3<=k)%nat -> (2<=j)%nat -> expOK i (S j) ->
 capK k<=tokJ k i j -> tokJ k i (S j)<=14 ->
 let g:=Z.to_N ((14-tokJ k i (S j))/3) in
 broad k g /\ rN g=1%nat.
Proof.
 intros K J E C T g.
 pose proof (over_price k i j K J E C) as L.
 pose proof (proj1 (full_Y k K i (S j) ltac:(lia) E) T) as U.
 destruct (Yq_form k i (S j) ltac:(lia) E) as (z & D & Z).
 rewrite D in L,U.
 pose proof (full_room _ _ _ (proj1 (A_big k K)) (u_le k K) Z L U) as R. cbv zeta in R.
 rewrite <- (tokJ_TA k i (S j) z ltac:(lia) D) in R.
 unfold g,broad,rN. split.
 - rewrite Z2N.id by (apply Z.div_pos;lia).
   destruct (power_units k) as (A & B). rewrite A,B. lia.
 - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by (apply Z.div_pos;lia).
   exact (gap_m4b k i (S j) ltac:(lia) E).
Qed.
