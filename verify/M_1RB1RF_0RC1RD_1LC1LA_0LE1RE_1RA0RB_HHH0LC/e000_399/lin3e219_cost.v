From L3 Require lin3e17_law.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r20_round lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e35_kap lin3e20_zone lin3e212_short lin3e213_pair lin3e115_entry lin3e203_parent lin3e201_apply lin3e216_five lin3e9_unit lin3e218_limit lin3e216_room lin3e219_value lin3e218_zero lin3e218_return lin3e89_climb lin3e89_tokj lin3e92_inv lin3e83_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition freeRun n a v rho k g :=
 count0 (depth n) (outputV n a v g) (outputB n a v rho k g).
Lemma return_lower n a v rho k g :
 shortfall (S (S n)+2) a v rho k ->
 3*p4 (depth n)<=Z.of_nat (freeRun n a v rho k g).
Proof.
 intro S0.
 pose proof (strong_credit (S (S n)+2) a v rho k (sizeV (t0 n)) g ltac:(lia) S0) as T.
 change (4*p4 (depth n)<=credit (depth n) (outputV n a v g)) in T.
 assert (K:(5<=depth n)%nat) by (unfold depth,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin _ K) as U. rewrite <-p4_eq in U.
 unfold freeRun,count0,bias,normal,width0. cbn [baseF tlen tc length]. lia.
Qed.
Definition cost8 ka a :=
 let P:=PK ka in
 KR P-4*remT ka (i8K ka a) 2+(8*Z.of_N (LpN P)-3*Z.of_nat P-4).
Lemma kr_max ka : (3<=ka)%nat -> KR (PK ka)<=32*p4 (PK ka).
Proof.
 intro H. rewrite (KR_val _ H). unfold KRv. rewrite p2_pow,p4_eq.
 replace (4*pK ka+9) with (2*Z.of_nat (PK ka)+5) by (unfold PK,pK;lia).
 rewrite Z.pow_add_r, Z.pow_mul_r by lia.
 change (2^2) with 4. change (2^5) with 32. unfold pK. lia.
Qed.
Lemma cost_bound ka a : (3<=ka)%nat -> 0<=remT ka (i8K ka a) 2 ->
 cost8 ka a<=44*p4 (PK ka).
Proof.
 intros K R. pose proof (kr_max ka K).
 pose proof (lin3e17_law.LpN_Z (PK ka)) as U.
 rewrite <-p4_eq,fourS in U. unfold cost8. lia.
Qed.
Definition after8 n a v rho k g :=
 Z.to_nat (Z.of_nat (freeRun n a v rho k g)-1-cost8 (S (S n)+2) a).
Lemma room8 n a v rho k g :
 let ka:=(S (S n)+2)%nat in shortfall ka a v rho k ->
 0<=remT ka (i8K ka a) 2 ->
 let m:=freeRun n a v rho k g in let w:=after8 n a v rho k g in
 4096<=Z.of_nat m /\ Z.of_nat m-1=cost8 ka a+Z.of_nat w /\
 2*p4 (depth n)<=Z.of_nat w.
Proof.
 intros ka H R m w. pose proof (return_lower _ _ _ _ _ g H) as U. fold m in U.
 pose proof (cost_bound ka a ltac:(unfold ka;lia) R) as V.
 assert (D:(PK ka+3<=depth n)%nat).
 { unfold depth,height,sizeM,PEof,ka. lia. }
 pose proof (compare_p4 (S (S (S (PK ka)))) (depth n) ltac:(lia)) as C.
 rewrite !fourS in C.
 pose proof (compare_p4 6 (depth n) ltac:(unfold depth,sizeV;lia)) as T.
 change (p4 6) with 4096 in T.
 unfold w,after8. fold ka m. lia.
Qed.
