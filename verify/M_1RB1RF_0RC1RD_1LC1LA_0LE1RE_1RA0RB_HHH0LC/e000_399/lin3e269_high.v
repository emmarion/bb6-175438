From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_law lin3e269_low lin3e269_middle.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma powZ_pos b i : 0<b -> 0<powZ b i.
Proof. intro H. apply Z.pow_pos_nonneg;lia. Qed.
Lemma powZ_div b j k : (k<=j)%nat ->
 exists r, powZ b j=r*powZ b k.
Proof.
 intro H. exists (powZ b (j-k)). rewrite <-powZ_plus.
 replace (j-k+k)%nat with j by lia. reflexivity.
Qed.
Lemma wide_base i :
 62080*powZ 10 i+88+36*(4*Z.of_nat i+22)<=powZ 4 (2*i+13).
Proof.
 induction i as [|i E].
 - change (62960<=67108864). lia.
 - replace (2*S i+13)%nat with (S (S (2*i+13))) by lia.
   rewrite !powZ_S. pose proof (powZ_pos 10 i ltac:(lia)). lia.
Qed.
Lemma wide_bound i j : (4*i+20<j)%nat ->
 62080*powZ 10 i+88+36*(Z.of_nat j+1)<=powZ 4 (j-(2*i+8)).
Proof.
 intro H. induction H as [|j H E].
 - replace (S (4*i+20)-(2*i+8))%nat with (2*i+13)%nat by lia.
   pose proof (wide_base i). lia.
 - replace (S j-(2*i+8))%nat with (S (j-(2*i+8))) by lia.
   rewrite powZ_S. pose proof (powZ_pos 10 i ltac:(lia)). lia.
Qed.
Lemma scale_positive u v : 0<v -> 0<u*v -> v<=u*v.
Proof. intros. destruct (Z_lt_ge_dec u 1);nia. Qed.
Local Opaque target powZ.
Lemma wide_clear ka i a d j :
 (3<=ka)%nat -> shape a d -> (4*i+20<j<=ka+2*i+8)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K W [L U] n H.
 set (e:=(j-(2*i+8))%nat).
 destruct (powZ_div 4 ka e ltac:(unfold e;lia)) as [r R].
 destruct (powZ_div 4 (S j) e ltac:(unfold e;lia)) as [q B].
 change (mZ j=q*powZ 4 e) in B.
 pose proof (target_value ka i K) as D.
 set (x:=n*mZ j-(a*target ka i+d)).
 set (t:=9*n*q-19200*a*powZ 10 i*r).
 assert (E:9*x + 3880*a*powZ 10 i-40*a+9*d=t*powZ 4 e).
 { unfold x,t. rewrite B.
   replace ((9*n*q-19200*a*powZ 10 i*r)*powZ 4 e)
    with (9*n*(q*powZ 4 e)-a*(powZ 10 i*(19200*(r*powZ 4 e)+3880))+3880*a*powZ 10 i)
     by ring. rewrite <-R,<-D. ring. }
 pose proof (powZ_pos 10 i ltac:(lia)) as P.
 pose proof (wide_bound i j L) as Y. fold e in Y.
 assert (A:0<t*powZ 4 e /\ t*powZ 4 e<=9*x+62080*powZ 10 i+88).
 { destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];unfold x in *;lia. }
 pose proof (scale_positive t _ (powZ_pos 4 e ltac:(lia)) (proj1 A)) as Z0.
 unfold x in *. lia.
Qed.
Theorem all_clear ka i a d j :
 (3<=ka)%nat -> (3<=i)%nat -> shape a d -> (1<=j<=ka+2*i+8)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K I0 W H.
 destruct (le_dec j 56) as [J|J];[exact (low_clear ka i a d j I0 W ltac:(lia))|].
 destruct (le_dec j (4*i+20)) as [B|B].
 - exact (middle_clear ka i a d j K W ltac:(lia)).
 - exact (wide_clear ka i a d j K W ltac:(lia)).
Qed.
