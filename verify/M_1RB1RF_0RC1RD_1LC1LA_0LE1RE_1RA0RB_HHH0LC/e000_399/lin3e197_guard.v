From L3 Require lin3d25_comp lin3d25_window lin3e56_memo lin3e72_join.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3d27_death lin3e35_kap lin3e84_seq lin3e96_ind lin3e137_cnt lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e93_sweep lin3e197_turn lin3e197_dash lin3e197_span lin3e72_ind lin3e69_lci lin3e65_const lin3e91_chain lin3e121_lev lin3e79_room lin3e22_chk lin3e69_step.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma threshold_positive n : 0 <= thrD n.
Proof.
 pose proof (thr_ge n). pose proof (thrD_ge n).
 assert (J : 0 <= tAS n).
 { unfold tAS. destruct (Nat.even n) eqn:E.
   - destruct (lin3e72_join.memo_seq_closed n) as (_ & V & K & _).
     pose proof (tA_lb (S n) _ ltac:(lia) V K). nia.
   - exact (tA_pos _ 0%N E). }
 unfold cFS,LN_,aL in *. rewrite LpN_eq in *.
 pose proof (lin3e137_cnt.pow4_lin (S (lin3e56_memo.lp (seqL (S n))))).
 pose proof (Lp_Z (lin3e56_memo.lp (seqL (S n)))). lia.
Qed.
Definition minGap n :=
 let p := P0K (S (S n)+2) in
 10 * Z.of_nat (Lp p) - 4 - lin3d25_comp.Uout p - Kd p.
Lemma regular_gap n a : thrD n <= Z.of_N a ->
 let p := P0K (S (S n)+2) in
 gfar (S n) (Fb0of n a) - 4 - lin3d25_comp.Uout p - Kd p =
 minGap n + (Z.of_N a - thrD n).
Proof.
 intro H. pose proof (proj1 (reg_prem n a H)) as D.
 unfold gfar,Fb0of, gK,thrD,roomNeed,minGap. cbv zeta.
 rewrite Z2N.id by lia. rewrite LpN_eq. lia.
Qed.
Lemma range0 n : let p := P0K (S (S n)+2) in 0 <= minGap n <= 10*Z.of_nat (Lp p).
Proof.
 intros p. pose proof (Kd_nonneg p) as K.
 pose proof (KdU_bnd p ltac:(unfold p,P0K;lia)) as B.
 rewrite LpN_eq in B. unfold minGap. fold p.
 rewrite <- lin3d25_window.UoN_eq. unfold lin3d25_window.UoN.
 rewrite <- lin3d25_window.UoN_eq in B. unfold lin3d25_window.UoN in B. lia.
Qed.
Lemma toll_floor p G : permit p G -> 10*Z.of_nat (Lp p) < toll p G.
Proof.
 intro H. pose proof (wide_floor p G H) as D.
 unfold toll. rewrite p4_eq. unfold wide.
 replace (S (2*p+1)) with (S p + S p)%nat by lia.
 rewrite Nat2Z.inj_add, Z.pow_add_r by lia.
 pose proof (Lp_Z p). pose proof (Lp_pos p). nia.
Qed.
