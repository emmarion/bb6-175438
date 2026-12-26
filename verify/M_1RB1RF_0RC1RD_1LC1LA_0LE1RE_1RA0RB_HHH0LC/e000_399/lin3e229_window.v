From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e9_inv lin3e223_place lin3e224_cross lin3e28_cert lin3e38_k2.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition residueU ka :=
 Z.to_N ((-15*Z.of_nat (upperP ka)-26-5*c2K ka) mod mZ (ka+5)).
Definition lifts ka k :=
 forall a, (a<4)%N ->
 winC (qHigh ka) (ka+5) (ka+6) k (residueU ka+a*4^N.of_nat (S (ka+5)))=true.
Lemma four_lifts : lifts 5 3.
Proof.
 intros a H. assert (A:(a=0 \/ a=1 \/ a=2 \/ a=3)%N) by lia.
 destruct A as [E | [E | [E | E]]];subst a;vm_compute;reflexivity.
Qed.
Lemma lift_digit m x y : (0<m)%N -> (x mod m=y)%N ->
 exists a, (a<4)%N /\ (x mod (4*m)=y+a*m)%N.
Proof.
 intros H E. subst y. exists ((x/m) mod 4)%N.
 split;[apply N.mod_lt;lia|].
 pose proof (N.div_mod x m ltac:(lia)) as A.
 pose proof (N.div_mod (x/m) 4 ltac:(lia)) as B.
 pose proof (N.mod_lt x m ltac:(lia)) as C.
 pose proof (N.mod_lt (x/m) 4 ltac:(lia)) as D.
 symmetry. apply N.mod_unique with (q:=(x/m/4)%N);nia.
Qed.
Theorem lifted_window ka k Y : 0<=Y -> lifts ka k ->
 Y mod mZ (ka+5)=(-15*Z.of_nat (upperP ka)-26-5*c2K ka) mod mZ (ka+5) ->
 winC (qHigh ka) (ka+5) (ka+6) k (Z.to_N Y mod 4^N.of_nat (S (ka+6)))=true.
Proof.
 intros P L E.
 assert (A:(Z.to_N Y mod 4^N.of_nat (S (ka+5))=residueU ka)%N).
 { unfold residueU. rewrite <-E. unfold mZ. rewrite Z2N.inj_mod by lia.
   rewrite Z2N.inj_pow by lia. replace (Z.to_N (Z.of_nat (S (ka+5)))) with (N.of_nat (S (ka+5))) by lia. reflexivity. }
 destruct (lift_digit (4^N.of_nat (S (ka+5))) (Z.to_N Y) (residueU ka) ltac:(apply N.neq_0_lt_0;apply N.pow_nonzero;lia) A)
   as (a & H & B).
 replace (ka+6)%nat with (S (ka+5)) at 2 by lia.
 rewrite Nat2N.inj_succ,N.pow_succ_r,B by lia. exact (L a H).
Qed.
