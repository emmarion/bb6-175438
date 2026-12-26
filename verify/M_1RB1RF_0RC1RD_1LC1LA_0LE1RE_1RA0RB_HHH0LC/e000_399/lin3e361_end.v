From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e38_lvk lin3e51_sweepv lin3e208_marker lin3e116_abs lin3e216_room lin3e213_train lin3e214_end lin3e361_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma short_arith I T z :
 1000<=z -> 7*z<=10*I -> I<=z ->
 15*T=15*z*(I+2)-8*z*z-22 ->
 100*z<=T /\ 4*T<=3*(z*z).
Proof.
 intros A L U E.
 pose proof (Z.mul_le_mono_nonneg_l _ _ z ltac:(lia) L) as L1.
 pose proof (Z.mul_le_mono_nonneg_l _ _ z ltac:(lia) U) as U1.
 pose proof (Z.mul_le_mono_nonneg_l _ _ z ltac:(lia) A) as A1.
 ring_simplify in A1. ring_simplify in L1. ring_simplify in U1.
 ring_simplify in E. split;ring_simplify;lia.
Qed.
Lemma exit_room q : (10<=q)%nat ->
 let k:=Z.of_nat (tailSize q) in
 4*(mdZ k+1)+12*k+100<=p4 (S q).
Proof.
 intros H k. pose proof (lin3e214_end.scale_square (S q) ltac:(lia)).
 unfold k,tailSize,mdZ. rewrite Nat2Z.inj_add. rewrite !Nat2Z.inj_succ in *. nia.
Qed.
Definition sizeE q := (3+tailSize q)%nat.
Definition valueE q g := -32*tailI q g-48+128*p4 (tailSize q).
Theorem train_end q g b : short_space q g -> p4 (S q)<=Z.of_N b ->
 vobj (K1,[0%nat],q,headI q g) (OA (dtsN (S q)) b) =
 Some (KE,[],sizeE q,valueE q g-Z.of_N b) /\
 30*p4 (tailSize q)<=valueE q g<=2*p4 (sizeE q).
Proof.
 intros A D. cbn [vobj]. rewrite (short_train _ _ A).
 destruct (short_value _ _ A) as (_ & _ & L & U).
 pose proof (exit_room _ (proj1 A)) as R. cbv zeta in R.
 assert (Q:4*p4 (tailSize q)=p4 (S q)*p4 (S q)).
 { rewrite <-fourS,<-p4plus. f_equal. unfold tailSize. lia. }
 pose proof (lin3e38_lvk.p4_lin (S q) ltac:(destruct A;lia)) as H. rewrite <-p4_eq in H.
 pose proof (compare_p4 (S q) (tailSize q) ltac:(unfold tailSize;lia)).
 assert (P:1000<=p4 (S q)) by (destruct A;lia).
 pose proof (short_arith _ _ _ P L U (trv_formula (S q) (shift0 (headI q g)))) as M.
 fold (tailI q g) in M.
 assert (B:bres (tailI q g)=2%nat) by apply bres_trv.
 unfold valueE,sizeE. split.
 - unfold vend,lval. rewrite B. cbn [hv Nat.even]. change (Z.of_nat 2) with 2. change (Z.of_nat 0) with 0.
   repeat match goal with |- context[(?x <=? ?y)%Z] => rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end.
   reflexivity.
 - rewrite p4plus. change (p4 3) with 64. lia.
Qed.
