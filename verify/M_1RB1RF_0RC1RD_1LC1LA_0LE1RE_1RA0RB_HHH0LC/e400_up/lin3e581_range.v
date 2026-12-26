From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e267_law lin3e269_middle lin3e270_range lin3e38_lvl lin3e20_zone lin3e40_w3 lin3e35_hcr.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition childN k i := (2*S (sizeAt k i)+2)%nat.
Definition childH k i := S (span k i).
Definition bill k i := 5*target k i+19.
Local Opaque PL.
Lemma bill_lower k i : (3<=k)%nat ->
 4*Z.of_nat (childN k i)+7<=bill k i.
Proof.
 intro K. unfold bill,childN. induction i as [|i IH].
 - pose proof (P3_u k K). pose proof (lK_Z k ltac:(lia)).
   change (sizeAt k 0) with (PL k 2). cbn [target]. lia.
 - change (sizeAt k (S i)) with (Pnx (sizeAt k i)).
   unfold Pnx. cbn [target]. lia.
Qed.
Local Opaque target sizeAt.
Theorem bill_size k i y :
 (3<=k)%nat -> Z.of_N y=bill k i ->
 let h:=childH k i in let n:=childN k i in
 (4<=h /\ 2*h+h+2<=n)%nat /\
 (1<=N.of_nat n /\ 8*N.of_nat n+7<=4^N.of_nat h /\
  4*N.of_nat n+7<=y /\ 8*y<4^N.of_nat (S h))%N.
Proof.
 intros K E h n. destruct (in_range k i K) as (A & B & C & D).
 pose proof (bill_lower k i K) as L. pose proof (powN h) as H.
 pose proof (powN (S h)) as J. unfold h,childH in H,J. rewrite !powZ_S in H,J. rewrite powZ_S in J.
 unfold bill in E,L. unfold h,n,childH,childN in *.
 assert (4<=S (span k i))%nat by (unfold span;lia).
 repeat split;lia.
Qed.
