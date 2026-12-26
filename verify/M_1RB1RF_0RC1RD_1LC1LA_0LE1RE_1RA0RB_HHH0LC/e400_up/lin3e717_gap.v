From L3 Require lin3b1_jump lin3e111_marg lin3e123_tg lin3e223_place lin3e227_upper lin3e257_measured lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e39_inst lin3e504_hist lin3e573_order lin3e671_law lin3e714_train lin3e717_digits lin3e717_space.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e39_inst lin3e111_marg lin3e123_tg lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e671_law lin3e714_train.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt lin3e93_sweep.p4 kap2K.
From L3 Require Import lin3e717_digits lin3b1_jump lin3e717_space.
Local Open Scope Z_scope.
Lemma gap_multiple k x :
 (7<=k)%nat -> (clearanceExp k<=upperP k)%nat ->
 (exists w,x-c2z k=w*4^Z.of_nat (clearanceExp k)) ->
 exists z,z<>0 /\ 3*(tollL (upperP k)-x)=z*4^Z.of_nat (clearanceExp k)+correction k.
Proof.
 intros K L [w W]. set (P:=upperP k) in *.
 destruct (pow4_div (clearanceExp k) P L) as [b B].
 pose proof (L_A P (regPL k 1 ltac:(lia))) as G.
 unfold tollL. rewrite (UK_R P (regPL k 1 ltac:(lia))).
 exists (32*b-3*w).
 assert (E:3*(8*Z.of_N (LpN P)-3*Z.of_nat P-4-x)=
   (32*b-3*w)*4^Z.of_nat (clearanceExp k)+correction k).
 { unfold correction. fold P. rewrite Z.mul_sub_distr_r,<-!Z.mul_assoc. lia. }
 split;[|exact E]. intro N. rewrite N,Z.mul_0_l in E. unfold correction in E. lia.
Qed.
Theorem root_clearance k u j y :
 let P:=upperP k in let x:=valueAt (lowD k 3) (due k 0%nat) u j in
 (7<=k)%nat -> (rootDate k<=u)%nat -> (j<=(u+1)/2)%nat -> (y<=limit P)%nat ->
 64*BQ y<=x-tollL P \/ 64*BQ y<=tollL P-x.
Proof.
 intros P x K U J Y.
 destruct (gap_multiple k x K (proj2 (proj2 (room_digits k u j K U J)))
    (root_digits k u j K U J)) as (z & N & E).
 destruct (gap_scale k y K Y) as [A B]. fold P in E. pose proof (BQ_ge y).
 set (M:=4^Z.of_nat (clearanceExp k)) in *.
 destruct (Z_lt_ge_dec z 0);[left|right].
 - pose proof (Z.mul_le_mono_nonneg_r z (-1) M ltac:(lia) ltac:(lia)). lia.
 - pose proof (Z.mul_le_mono_nonneg_r 1 z M ltac:(lia) ltac:(lia)). lia.
Qed.
