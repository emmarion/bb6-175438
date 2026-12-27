(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c0_to_c0_closure c3_to_d28_climb d40_to_r20_jumpc e12_to_e17_bval e22_to_e55_even e26_to_e485_digits e48_to_e88_norm
 e54_to_e121_law e56_to_e57_ev e76_to_e121_irr.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3d16_bc.
Import lin3t_round lin3b1_jump lin3d14_kappa.
Lemma cells_FE0 p : cellsF (FE (S p) tE) 0 = (6 * p + 16 + SW p)%nat.
Proof. rewrite cellsF_dsum. cbn [phiF fst snd]. rewrite len_phiE, dsum_phiE0. cbn [tlen tc length]. lia. Qed.
End lin3d16_bc.

Module lin3z07_low.
Import lin3t_round lin3b1_jump lin3s7_blk lin3r20_round lin3d14_kappa lin3d16_comp lin3d16_bc lin3e58_eb lin3e35_kap lin3e35_cst lin3e17_val
 lin3e48_abse lin3e56_memo lin3e121_c0 lin3e22_fam.
Local Open Scope N_scope.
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
Lemma fit5 : 1+N.of_nat 11765<=LpN 8.
Proof. apply N.leb_le. vm_compute. reflexivity. Qed.
Lemma pos5 : (1<=11765+8)%nat.
Proof. apply Nat.leb_le. vm_compute. reflexivity. Qed.
End lin3z07_low.
