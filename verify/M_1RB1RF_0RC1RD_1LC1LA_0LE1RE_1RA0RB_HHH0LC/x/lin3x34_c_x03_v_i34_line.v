From L3 Require lin3e137_cnt lin3e221_loop lin3e83_law lin3h05_origin lin3h17_e546_gate lin3h18_room lin3i31_line.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h05_origin lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i31_line.
Local Open Scope Z_scope.
Lemma root_wide ka Q : (9<=ka<=166)%nat -> (Q<=848*4^(ka-6))%nat -> RL ka Q.
Proof.
 intros K H. apply root_safe;[lia|].
 pose proof (pk_closed ka ltac:(lia)) as P. rewrite (pow_split ka ltac:(lia)) in P.
 assert (T:64<=Z.of_nat (4^(ka-6))).
 { replace (ka-6)%nat with (3+(ka-9))%nat by lia. rewrite Nat.pow_add_r.
   pose proof (Nat.pow_nonzero 4 (ka-9) ltac:(lia)). change (4^3)%nat with 64%nat. lia. }
 apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_mul in H.
 revert P T H. generalize (Z.of_nat (4^(ka-6))),(lin3e83_law.pK ka). intros t p P T H. lia.
Qed.
Lemma room_wide n Q : (5<=n<=162)%nat -> (Q<=848*4^(n-2)+16)%nat -> lin3h05_origin.roomAtO true n Q.
Proof.
 intros K H.
 assert (EL:level n=(n+4)%nat) by (unfold level;lia).
 pose proof (pk_closed (level n) ltac:(lia)) as P. rewrite (pow_split (level n) ltac:(lia)) in P.
 replace (level n-6)%nat with (n-2)%nat in P by lia.
 assert (T:64<=Z.of_nat (4^(n-2))).
 { replace (n-2)%nat with (3+(n-5))%nat by lia. rewrite Nat.pow_add_r.
   pose proof (Nat.pow_nonzero 4 (n-5) ltac:(lia)). change (4^3)%nat with 64%nat. lia. }
 apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_add,Nat2Z.inj_mul in H.
 pose proof (lin3e137_cnt.kL_closed (S n)) as KL.
 replace (4^Z.of_nat (S n+2)) with (1024*Z.of_nat (4^(n-2))) in KL.
 2:{ rewrite Nat2Z.inj_pow. change (Z.of_nat 4) with 4.
     replace (Z.of_nat (S n+2)) with (5+Z.of_nat (n-2)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
 apply lin3h18_room.exact_roomO.
 - lia.
 - revert P T H. generalize (Z.of_nat (4^(n-2))),(lin3e83_law.pK (level n)). intros t p P T H. lia.
 - apply Nat2Z.inj_le. rewrite Nat2Z.inj_add,Nat2Z.inj_mul.
   assert (C:4<=(if Nat.even (S n) then 4 else 5)<=5) by (destruct (Nat.even (S n));lia).
   revert KL C T H. generalize (if Nat.even (S n) then 4 else 5),(Z.of_nat (4^(n-2))),(Z.of_nat (lin3e137_cnt.kL (S n))).
   intros c t k KL C T H. lia.
Qed.
