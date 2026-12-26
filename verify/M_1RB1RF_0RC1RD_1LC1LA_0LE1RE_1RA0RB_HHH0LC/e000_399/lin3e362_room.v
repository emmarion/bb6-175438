From BusyCoq Require BB62 Helper.
From L3 Require lin3e212_short.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res lin3e137_cnt lin3m2_ahalf.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e38_lvk lin3e216_room lin3e213_train lin3e212_merge lin3e83_law lin3e9_inv lin3e115_entry lin3e362_gate lin3e362_place lin3e361_train lin3e361_end lin3e361_zero lin3e213_contact lin3e362_count lin3e361_join lin3e360_open lin3e359_return lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rear10 ka a g := Z.to_nat (independent (PK ka) g-1-price10 ka a).
Theorem room10 ka a g b : 3<=ka -> can_enter ka a ->
 let q:=PK ka in short_space q g ->
 Z.of_nat (zerosE q g b)=(Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g)%Z ->
 let m:=countE q g b in let w:=rear10 ka a g in
 4096<=m /\ (Z.of_nat m-1=price10 ka a+Z.of_nat w /\
  28*p4 (tailSize q)<=Z.of_nat w)%Z.
Proof.
 intros H A q F E m w. destruct (counter_exact _ _ _ F E) as (M & U).
 pose proof (price_bound _ _ H A) as P. fold q in P.
 assert (J:10<=q) by (destruct F;lia).
 pose proof (compare_p4 (S (S (S q))) (tailSize q) ltac:(unfold tailSize;lia)) as K.
 rewrite !fourS in K. pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as T. rewrite <-p4_eq in T.
 unfold w,rear10,m. fold q. lia.
Qed.
Definition frozen10 m R g b h :=
 let ka:=S m+2 in let q:=PK ka in
 WOv (sizeE q) *> [S0]^^(remainE q g b) *> mk6 *> trainE (next_size (P0K ka)) h R.
Theorem ready10 m Fb R a g b h :
 let ka:=S m+2 in let q:=PK ka in
 i6K ka a=8 ->
 stack8 m Fb R a g b h =
 walkS (lin3e212_short.two_more ka a (from_index m Fb 10))
 [Z.to_N (tok1 ka (i4K ka a))] (N.of_nat (5+countE q g b)) (frozen10 m R g b h).
Proof.
 intros ka q I. rewrite (walkS_chr _ _ (N.of_nat (5+countE q g b)) _ (3+countE q g b) ltac:(rewrite Nat2N.id;lia)).
 unfold stack8,stackE,frozen10,lin3e212_short.two_more,i4K. fold ka q. rewrite I.
 change (btoks [Z.to_N (tok1 ka (i0K ka+a))]) with [2;N.to_nat (Z.to_N (tok1 ka (i0K ka+a)))].
 replace (N.to_nat (Z.to_N (tok1 ka (i0K ka+a)))) with (Z.to_nat (tok1 ka (i0K ka+a))) by lia.
 unfold from_index. replace (cntA m false-8) with (S (S (cntA m false-10)))
  by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia). reflexivity.
Qed.
