From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e273_merge lin3e229_window lin3e9_inv.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition baseY d := (-15*Z.of_nat (dP d)-26-5*dc d) mod mZ (dh d).
Definition gates d :=
 forall a,(a<4)%N ->
 gate (2*S (dP d)+2) (dkc d) (djc d) (dkk d)
   (Z.to_N (baseY d)+a*4^N.of_nat (S (dh d)))=true.
Lemma residueY d b c x :
 (S (dh d)<=dP d)%nat ->
 b mod mZ (dh d)=dc d -> c mod mZ (dh d)=dc d ->
 hitY (dP d) b c x mod mZ (dh d)=baseY d.
Proof.
 intros W B C. set (m:=mZ (dh d)) in *.
 assert (H:0<m) by apply mZ_pos.
 assert (E:4^Z.of_nat (dP d)=m*4^(Z.of_nat (dP d)-Z.of_nat (S (dh d)))).
 { unfold m,mZ. rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 pose proof (Z.div_mod b m ltac:(lia)) as J.
 pose proof (Z.div_mod c m ltac:(lia)) as L. rewrite B in J. rewrite C in L.
 unfold hitY. rewrite E.
 set (u:=4^(Z.of_nat (dP d)-Z.of_nat (S (dh d)))) in *.
 replace (m*u*(32+128*(x-b))-15*Z.of_nat (dP d)-26-b-4*c) with
  (-15*Z.of_nat (dP d)-26-5*dc d+
    (u*(32+128*(x-b))-b/m-4*(c/m))*m) by nia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma apply_gates d Y :
 djc d=S (dh d) -> 0<=Y -> gates d -> Y mod mZ (dh d)=baseY d ->
 gate (2*S (dP d)+2) (dkc d) (djc d) (dkk d)
   (Z.to_N Y mod 4^N.of_nat (S (djc d)))=true.
Proof.
 intros J P L E.
 assert (A:(Z.to_N Y mod 4^N.of_nat (S (dh d))=Z.to_N (baseY d))%N).
 { rewrite <-E. unfold mZ. rewrite Z2N.inj_mod by lia.
   rewrite Z2N.inj_pow by lia. replace (Z.to_N (Z.of_nat (S (dh d)))) with (N.of_nat (S (dh d))) by lia. reflexivity. }
 destruct (lift_digit (4^N.of_nat (S (dh d)))%N (Z.to_N Y) _ ltac:(apply N.neq_0_lt_0;apply N.pow_nonzero;lia) A)
   as (a & H & B).
 replace (S (djc d)) with (S (S (dh d))) by congruence.
 rewrite Nat2N.inj_succ,N.pow_succ_r,B by lia. exact (L a H).
Qed.
