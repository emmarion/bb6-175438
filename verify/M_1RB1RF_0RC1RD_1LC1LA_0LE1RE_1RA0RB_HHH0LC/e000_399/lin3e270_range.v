From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_hcr lin3e38_lvl lin3e40_w3 lin3e41_fin.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_law lin3e269_low lin3e269_middle.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition span ka i := (ka+2*i+7)%nat.
Definition sizeAt ka i := PL ka (S (S i)).
Definition room P h T :=
 (2*h+h+2<=P)%nat /\ 8*Z.of_nat P+11<=powZ 4 h /\
 24<=T /\ 4*T+20<powZ 4 h.
Local Opaque PL.
Theorem in_range ka i : (3<=ka)%nat ->
 room (sizeAt ka i) (span ka i) (target ka i).
Proof.
 intro K. unfold room. induction i as [|i IH].
 - pose proof (P3_ka ka K) as U. pose proof (P3_u ka K) as V.
   pose proof (lK_Z ka ltac:(lia)) as E.
   change (sizeAt ka 0) with (PL ka 2).
   unfold span. replace (ka+2*0+7)%nat with (ka+7)%nat by lia.
   rewrite powZ_plus. change (powZ 4 7) with 16384. unfold powZ. cbn [target]. lia.
 - change (sizeAt ka (S i)) with (PL ka (S (S (S i)))).
   rewrite (PL_S ka (S (S i))). fold (sizeAt ka i). unfold Pnx.
   replace (span ka (S i)) with (S (S (span ka i))) by (unfold span;lia).
   rewrite !powZ_S. cbn [target]. lia.
Qed.
Lemma powN h : Z.of_N (4^N.of_nat h)=powZ 4 h.
Proof. rewrite N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
Lemma room_nat P h T X :
 room P h T -> Z.of_N X=T ->
 (2*h+h+2<=P)%nat /\ (8*N.of_nat P+11<=4^N.of_nat h)%N /\
 (24<=X)%N /\ (4*X+20<4^N.of_nat h)%N.
Proof. intros (D & E & F & G) X0. pose proof (powN h). lia. Qed.
Lemma suffix_nat ka i X :
 (3<=i)%nat -> Z.of_N X=target ka i ->
 (X mod 4=0 /\ (X/4) mod 4=2)%N.
Proof.
 intros L E. destruct (target_suffix ka i L) as (q & R).
 assert (X=(8+(1+4*Z.to_N q)*16)%N) by lia.
 split.
 - replace X with ((2+(1+4*Z.to_N q)*4)*4)%N by lia.
   apply N.Div0.mod_mul.
 - replace X with ((2+(1+4*Z.to_N q)*4)*4)%N by lia.
   rewrite N.div_mul by lia. rewrite N.Div0.mod_add. reflexivity.
Qed.
