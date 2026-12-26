From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3s7_blk lin3r20_round lin3d14_kappa lin3d16_comp lin3d16_bc lin3e58_eb lin3e35_kap lin3e35_cst lin3e17_val lin3e48_abse lin3e56_memo lin3e56_k5 lin3e121_c0 lin3e22_fam lin3e53_e3 lin3e60_k5 lin3z02_cost.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma SW_kapG n : (1<=n)%nat -> N.of_nat (SW n)=kapG 1 n.
Proof.
 intro H. pose proof (cells0_gen n H) as A. pose proof (cellsFN_eq (FO n t1) 0) as B. change (N.of_nat 0) with 0 in B.
 rewrite B,cells_FO0,tlen_t1 in A. lia.
Qed.
Lemma cells_FE0t1 p : (cellsF (FE (S p) t1) 0 + tlen tE = cellsF (FE (S p) tE) 0 + 1)%nat.
Proof. unfold cellsF,encF. cbn [phiF fst snd]. rewrite tlen_t1. lia. Qed.
Lemma cells_low t m : 1+N.of_nat m<=LpN t -> (1<=m+t)%nat ->
 N.of_nat (cellsFN (FE (S (m+t)) t1) 0) + N.of_nat (tlen tE) =
 6*(N.of_nat m+N.of_nat t)+17+(N.of_nat m+cellsW (blkN t (LpN t-(1+N.of_nat m)))).
Proof.
 intros H H1. pose proof (cellsFN_eq (FE (S (m+t)) t1) 0) as B. change (N.of_nat 0) with 0 in B. rewrite B.
 pose proof (cells_FE0t1 (m+t)) as A. rewrite cells_FE0 in A.
 rewrite <-(kapG_split t m 1 ltac:(lia) H),<-(SW_kapG _ H1). lia.
Qed.
Lemma cOv_shape P : cOvN P=0 \/ cOvN P=4.
Proof. unfold cOvN. destruct (snd _);[right|left];reflexivity. Qed.
Definition lowB (g PF:N) (b:N) (c:N) (e:nat) : bool :=
 ((Z.of_N g-16+Z.of_N b-2*Z.of_N PF-Z.of_N c+Z.of_nat e) mod 4=?0)%Z.
Lemma rear_gen g r p q t m x Fb :
 r=Z.to_N (Z.of_N g-c0cost p q x Fb) -> (c0cost p q x Fb<=Z.of_N g)%Z ->
 (2*p+4+q+2=S (m+t))%nat -> 1+N.of_nat m<=LpN t -> (1<=m+t)%nat ->
 lowB g (N.of_nat (S (m+t))) (baseF (FE (S (m+t)) t1)) (6*(N.of_nat m+N.of_nat t)+17+(N.of_nat m+cellsW (blkN t (LpN t-(1+N.of_nat m))))) (tlen tE)=true ->
 (Z.of_N r mod 4=0)%Z.
Proof.
 intros Er Hc EP Ht H1 HB. pose proof (cells_low t m Ht H1) as Ce. apply Z.eqb_eq in HB.
 rewrite Er,Z2N.id by lia. clear Er Hc. unfold c0cost. cbv zeta. rewrite EP.
 revert HB Ce. generalize (absI (EvEOf p x-Z.of_N (Fb-4)) (dtsN q)),(baseF (FE (S (m+t)) t1)),(cellsFN (FE (S (m+t)) t1) 0),
  (6*(N.of_nat m+N.of_nat t)+17+(N.of_nat m+cellsW (blkN t (LpN t-(1+N.of_nat m))))),(tlen tE).
 rewrite <-nat_N_Z. generalize (N.of_nat (S (m+t))) at 1 2. intros PF A b c d e HB Ce.
 destruct (cOv_shape (S (m+t))) as [-> | ->];
  lia.
Qed.
Lemma size5 : (2*lp lv5+4+3924+2=S (11765+8))%nat.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.
Lemma low5 : lowB e3_g (N.of_nat (S (11765+8))) (baseF (FE (S (11765+8)) t1))
 (6*(N.of_nat 11765+N.of_nat 8)+17+(N.of_nat 11765+cellsW (blkN 8 (LpN 8-(1+N.of_nat 11765))))) (tlen tE)=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma fit5 : 1+N.of_nat 11765<=LpN 8.
Proof. apply N.leb_le. vm_compute. reflexivity. Qed.
Lemma pos5 : (1<=11765+8)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
Theorem rear_low : (Z.of_N g1r mod 4=0)%Z.
Proof. exact (rear_gen _ _ _ _ 8 11765 _ _ g1r_law (proj1 cost5) size5 fit5 pos5 low5). Qed.
