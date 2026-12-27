From L3 Require Import e115_to_e362_gate e126_to_e402_gate e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e213_to_e221_partial
 e222_to_e364_carry e225_return_to_start e26_to_e485_digits e30_to_e40_chk e39_to_e365_tight e84_to_zq_form e89_to_e701_range e92_to_e509_factor.
Import lin3e35_cst.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e213_train lin3e35_kap lin3e221_loop lin3e93_sweep.
Import lin3e213_train lin3e35_kap lin3e20_zone lin3e213_pair lin3e115_entry lin3e203_parent lin3e201_apply lin3e216_room lin3e218_pair lin3e218_return
 lin3e92_crossz lin3e219_place lin3e104_cst lin3e92_inv lin3e212_cost lin3e220_merge lin3e220_branches lin3e220_choice lin3e38_l1c lin3e222_child
 lin3e221_place lin3e221_partial lin3e221_loop lin3e221_moves lin3e38_sz lin3e223_place lin3e223_return lin3e225_start lin3e225_return lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem early_limit n nn a v g h :
 ready_pair n nn a v g h ->
 Z.of_nat (returnCount n a v g)<=110*p4 (depth n) /\
 Z.of_nat (realGap n a v g)<=120*p4 (depth n).
Proof.
 intro H. pose proof (output_pos _ _ _ _ _ _ H) as O.
 destruct H as (F & J & G & B & (_ & Y) & _).
 set (ka:=level n).
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (short_start ka nn a v 0inf 0inf K F J G B) as (rho & k & A & _).
 pose proof (small_start n a v rho k G A) as R.
 destruct (upper_scales n) as (D & T & L & W).
 assert (Z0:(5<=depth n)%nat) by (unfold depth,sizeV;lia).
 pose proof (compare_p4 _ _ L) as U.
 pose proof (return_limit (depth n) (massStart ka a v) (countT ka) (sizeV (t0 n)) g
    (outputV n a v g) Z0 (Nat.le_trans _ _ _ (Nat.le_succ_diag_r _) T) W R (Z.le_trans _ _ _ Y U) O) as M.
 change (Z.of_nat (returnCount n a v g)<=110*p4 (depth n)) in M.
 split;[exact M|].
 destruct (entry8 ka a K G) as (_ & V & C & _).
 pose proof (small_rem _ _ K V C) as Q.
 pose proof (regP ka K) as P. pose proof (L_A _ P) as E. pose proof (n_A _ P) as X.
 rewrite <-p4_eq in E,X.
 replace (PK (level n)+3)%nat with (S (S (S (PK ka)))) in D by (unfold ka;lia).
 pose proof (compare_p4 _ _ D) as I. rewrite !fourS in I.
 unfold realGap,gapAfter,expense,fixedCost. fold ka. rewrite (KR_K ka K).
 clear - M Q E X I. change (2+0)%nat with 2%nat. lia.
Qed.
Lemma shrink_merge ka i j w :
 (3<=ka)%nat -> 0<=remT ka i j ->
 (residueM ka i j w<=w)%nat.
Proof.
 intros K V. pose proof (merge_floor _ (szPL ka 0 K) _ V) as B.
 change (4^Z.of_nat (PEof (PK ka))<billM ka i j) in B.
 pose proof (Z.pow_nonneg 4 (Z.of_nat (PEof (PK ka))) ltac:(lia)).
 unfold residueM,remain,signedM. lia.
Qed.
Lemma shrink_upper ka s g :
 (3<=ka)%nat -> (s<=2*LpN (above ka))%N ->
 (upperRemainder ka s g<=g)%nat.
Proof.
 intros K V. rewrite upperSize in V.
 destruct (expense_limit _ _ (regP2 ka K) V) as (U & _).
 pose proof (L1C_K ka K) as (C & _).
 unfold upperRemainder,gapUpper,upperCost,afterChild,upperP in *. lia.
Qed.
Theorem far_limit n nn a v g h s :
 let ka:=level n in let G:=residueM ka (i10K ka a) 3 (realGap n a v g) in
 ready_pair n nn a v g h -> (s<=2*LpN (above ka))%N ->
 Z.of_nat (upperRemainder ka s G)<=120*p4 (depth n).
Proof.
 intros ka G H V. assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 destruct (early_limit _ _ _ _ _ _ H) as (_ & B).
 destruct (actual_carry _ _ _ _ _ _ H) as (_ & ((A & C) & _) & _).
 change (valOK ka (i10K ka a) 3) in A.
 destruct (remT_range ka K (i10K ka a) 3 ltac:(lia)
    ltac:(unfold valOK,expOK in *;lia) C) as (R & _).
 pose proof (shrink_merge ka (i10K ka a) 3 (realGap n a v g) K ltac:(lia)) as U.
 fold G in U. pose proof (shrink_upper ka s G K V) as L. clear - L U B. lia.
Qed.
