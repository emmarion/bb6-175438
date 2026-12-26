From L3 Require lin3e137_cnt lin3e221_loop lin3e368_origin lin3e41_fin lin3e547_bounds lin3e565_seed lin3e83_law lin3e92_crossz lin3h05_origin lin3h17_e546_gate lin3h18_room lin3h22_values lin3h30_ladder lin3h32_rows lin3h42_rect lin3h68_root lin3i27_life lin3i31_cert.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h05_origin lin3e137_cnt lin3e92_crossz.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3h32_rows lin3h42_rect.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_life lin3i31_cert.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Lemma pk_closed ka : (1<=ka)%nat -> 3*lin3e83_law.pK ka=23*4^Z.of_nat ka-11.
Proof.
 intro K. pose proof (lin3e92_crossz.pK_l ka) as A. pose proof (lin3e92_crossz.uK_l ka K) as B.
 unfold lin3e83_law.uK in B. lia.
Qed.
Lemma root_safe ka Q : (6<=ka)%nat -> 37*Z.of_nat Q+2*Z.of_nat ka+177<=lin3e83_law.pK ka -> RL ka Q.
Proof. intros K H. exact (lin3h68_root.line_limit true ka Q K (lin3e547_bounds.safe_date ka Q K H)). Qed.
Lemma pow_split ka : (6<=ka)%nat -> 4^Z.of_nat ka=4096*Z.of_nat (4^(ka-6)).
Proof.
 intro K. rewrite Nat2Z.inj_pow. change (Z.of_nat 4) with 4.
 replace (Z.of_nat ka) with (6+Z.of_nat (ka-6)) at 1 by lia. rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Lemma pow4_posZ c : 1<=Z.of_nat (4^c).
Proof. pose proof (Nat.pow_nonzero 4 c ltac:(lia)). lia. Qed.
Lemma root_window ka Q : (9<=ka<=17)%nat -> (Q<=432*4^(ka-6)+60)%nat -> RL ka Q.
Proof.
 intros K H. apply root_safe;[lia|].
 pose proof (pk_closed ka ltac:(lia)) as P. rewrite (pow_split ka ltac:(lia)) in P.
 pose proof (pow4_posZ (ka-6)) as T. apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_add,Nat2Z.inj_mul in H.
 revert P T H. generalize (Z.of_nat (4^(ka-6))),(lin3e83_law.pK ka). intros t p P T H. lia.
Qed.
Lemma room_line n Q : (5<=n<=13)%nat -> (Q<=64*4^(n-2)+16)%nat -> lin3h05_origin.roomAtO true n Q.
Proof.
 intros K H.
 assert (EL:level n=(n+4)%nat) by (unfold level;lia).
 pose proof (pk_closed (level n) ltac:(lia)) as P. rewrite (pow_split (level n) ltac:(lia)) in P.
 replace (level n-6)%nat with (n-2)%nat in P by lia.
 pose proof (pow4_posZ (n-2)) as T. apply Nat2Z.inj_le in H. rewrite Nat2Z.inj_add,Nat2Z.inj_mul in H.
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
Lemma young ka : (ka<=17)%nat -> lin3h05_origin.first_dateO true ka=0%nat.
Proof. intro H. unfold lin3h05_origin.first_dateO. apply Nat.div_small. change (lin3e368_origin.origin true) with 1%nat. lia. Qed.
Theorem two_window ka j kc jc kk : (9<=ka<=17)%nat -> (j<=38)%nat -> certW ka j ->
 rowRect (d3K ka kc jc kk) (W2 ka) (fun u=>am ka u) (72*4^(ka-6)-6) (36*4^(ka-6)).
Proof.
 intros K J Cert. pose proof (Nat.pow_nonzero 4 (ka-6) ltac:(lia)) as T.
 assert (R:rowRect (d3K ka 17 17 0) (W2 ka) (fun u=>am ka u) (72*4^(ka-6)-6) (36*4^(ka-6))).
 { apply (two_rectJ ka j (432*4^(ka-6)+60) _ _ (72*4^(ka-6)-6+36*4^(ka-6)) K J Cert).
   - intros Q HQ. exact (root_window ka Q K HQ).
   - lia.
   - lia.
   - lia.
   - apply coef_high. lia. }
 exact R.
Qed.
Local Opaque lin3h22_values.amountAt.
Theorem line_ok n j kc jc kk h N :
 let ka:=level n in
 (9<=ka<=17)%nat -> (j<=38)%nat -> certW ka j -> (h+N+3<=4*4^(ka-6))%nat ->
 lineOK n (d3K ka kc jc kk) (W2 ka) (72*4^(ka-6)-6) (36*4^(ka-6)) h N.
Proof.
 intros ka K J Cert H. pose proof (Nat.pow_nonzero 4 (ka-6) ltac:(lia)) as T.
 assert (EL:ka=(n+4)%nat) by (unfold ka,level;lia).
 unfold lineOK. fold ka. cbv zeta.
 split;[lia|]. split;[exact (young ka ltac:(lia))|]. split.
 { intros Q HQ. apply room_line;[lia|]. replace (n-2)%nat with (ka-6)%nat by lia.
   unfold lin3e565_seed.thirdDate in HQ. lia. }
 split.
 { apply root_window;[exact K|]. unfold lin3e565_seed.thirdDate. lia. }
 split;[reflexivity|]. split;[exact (two_window ka j kc jc kk K J Cert)|]. lia.
Qed.
