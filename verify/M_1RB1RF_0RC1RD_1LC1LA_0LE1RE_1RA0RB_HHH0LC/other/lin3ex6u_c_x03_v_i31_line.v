From L3 Require lin3e137_cnt lin3e221_loop lin3e41_fin lin3e83_law lin3ex6_far lin3ex6u_c_x03_v_i31_cert lin3h05_origin lin3h17_e546_gate lin3h18_room lin3h22_values lin3h30_ladder lin3h32_rows lin3i31_line lin3x17_row lin3x21_open.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h05_origin lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h32_rows.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
From L3 Require Import lin3i31_line.
Lemma root_window ka Q : (9<=ka<=ka)%nat -> (Q<=432*4^(ka-6)+60)%nat -> RL ka Q.
Proof.
 intros K H. apply root_safe;[lia|].
 pose proof (pk_closed ka ltac:(lia)) as P. rewrite (pow_split ka ltac:(lia)) in P.
 pose proof (lin3ex6_far.far_six ka ltac:(lia)) as T. apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_add,Nat2Z.inj_mul in H.
 revert P T H. generalize (Z.of_nat (4^(ka-6))),(lin3e83_law.pK ka). intros t p P T H. lia.
Qed.
Lemma room_line n Q : (5<=n<=n)%nat -> (Q<=64*4^(n-2)+16)%nat -> lin3h05_origin.roomAtO true n Q.
Proof.
 intros K H.
 assert (EL:level n=(n+4)%nat) by (unfold level;lia).
 pose proof (pk_closed (level n) ltac:(lia)) as P. rewrite (pow_split (level n) ltac:(lia)) in P.
 replace (level n-6)%nat with (n-2)%nat in P by lia.
 pose proof (lin3ex6_far.far_two n ltac:(lia)) as T. apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_add,Nat2Z.inj_mul in H.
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
Theorem two_window ka j kc jc kk : (9<=ka<=ka)%nat -> lin3x21_open.anyWidth j -> lin3x21_open.anyCert ka j ->
 rowRect (d3K ka kc jc kk) (W2 ka) (fun u=>am ka u) (72*4^(ka-6)-6) (36*4^(ka-6)).
Proof.
 intros K J Cert. pose proof (Nat.pow_nonzero 4 (ka-6) ltac:(lia)) as T.
 assert (R:rowRect (d3K ka 17 17 0) (W2 ka) (fun u=>am ka u) (72*4^(ka-6)-6) (36*4^(ka-6))).
 { apply (lin3ex6u_c_x03_v_i31_cert.two_rectJ ka j (432*4^(ka-6)+60) _ _ (72*4^(ka-6)-6+36*4^(ka-6)) K J Cert).
   - intros Q HQ. exact (root_window ka Q K HQ).
   - lia.
   - lia.
   - lia.
   - apply coef_high. lia. }
 exact R.
Qed.
