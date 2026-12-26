From L3 Require lin3e111_marg lin3e123_tg lin3e20_zone lin3e27_geo lin3e35_hcr lin3e35_kap lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e41_tow lin3e42_fast lin3e714_train lin3e725_tag lin3e9_inv lin3f56_lean lin3f57_clear lin3f62_scale lin3i12_scale lin3i29_scale.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e27_geo lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e41_tow lin3e111_marg lin3e123_tg lin3e714_train.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e93_sweep.p4 kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker.
From L3 Require Import lin3e725_tag.
Local Open Scope Z_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope Z_scope.
Local Opaque lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e93_sweep.p4.
From L3 Require Import lin3f56_lean lin3f57_clear lin3e39_inst lin3e42_fast lin3f62_scale lin3i12_scale lin3i29_scale.
Local Open Scope Z_scope.
Fixpoint czG k j : Z := match j with O=>c6z k | S j'=>17+18*Z.of_nat (PL k (5+j'))+10*czG k j' end.
Lemma PL_mono k i : (PL k 1<=PL k (S i))%nat.
Proof. induction i as [|i IH];[apply le_n|]. change (PL k (S (S i))) with (Pnx (PL k (S i))). unfold Pnx. lia. Qed.
Lemma pow_div t n : (S t<=n)%nat -> (mZ t|4^Z.of_nat n).
Proof. intro L. exists (4^Z.of_nat (n-S t)). unfold mZ. rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma cz_const k j : (3<=k)%nat ->
 exists e,czG k j=cT k (4+j)+e /\ forall t,(S t<=PL k 1)%nat -> (mZ t|e).
Proof.
 intro K. induction j as [|j (e & E & Dv)].
 - eexists. split;[exact (fifth_const k K)|]. intros t T.
   pose proof (PL_mono k 3). pose proof (PL_mono k 2). pose proof (PL_mono k 1).
   apply Z.divide_add_r;[apply Z.divide_add_r;[apply Z.divide_add_r|]|];apply Z.divide_mul_r;apply pow_div;lia.
 - exists (64*4^Z.of_nat (PL k (5+j))+10*e). split.
   + replace (4+S j)%nat with (S (4+j)) by lia. rewrite <-(cTf_eq k (S (4+j)) K).
     change (cTf k (S (4+j))) with (4+CONLf (PL k (S (4+j)))+10*cTf k (4+j)).
     rewrite (cTf_eq k (4+j) K),conl_closed.
     change (czG k (S j)) with (17+18*Z.of_nat (PL k (5+j))+10*czG k j). rewrite E.
     change (PL k (5+j)) with (PL k (S (4+j))).
     generalize (4^Z.of_nat (PL k (S (4+j)))). generalize (Z.of_nat (PL k (S (4+j)))),(cT k (4+j)). intros. lia.
   + intros t T. apply Z.divide_add_r;[|apply Z.divide_mul_r;exact (Dv t T)].
     apply Z.divide_mul_r,pow_div. pose proof (PL_mono k (4+j)). change (PL k (5+j)) with (PL k (S (4+j))). lia.
Qed.
Lemma row_residue k j t : (3<=k)%nat -> (2*S t<=PbK k)%nat ->
 (kapT k (4+j)+(lamT (4+j)-1)*czG k j) mod mZ t=0.
Proof.
 intros K T. pose proof (res_tower k t (4+j) K T) as R.
 assert (N0:mZ t<>0) by (unfold mZ;apply Z.pow_nonzero;lia).
 destruct (cz_const k j K) as (e & E & Dv). rewrite E.
 apply (residue_shift _ _ _ _ _ N0 R). apply Dv. cbn [PL]. unfold Pnx,PK,PbK in *. lia.
Qed.
Lemma PL_bound k i : (3<=k)%nat -> 4*Z.of_nat (PL k i)+17<=4^(Z.of_nat k+Z.of_nat i+3).
Proof.
 intro K. induction i as [|i IH].
 - pose proof (P_u k ltac:(lia)) as F. change (PL k 0) with (PK k).
   replace (Z.of_nat k+Z.of_nat 0+3) with (3+Z.of_nat k) by lia. rewrite Z.pow_add_r by lia.
   pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) eq_refl ltac:(lia)). change (4^3) with 64. lia.
 - change (PL k (S i)) with (Pnx (PL k i)). unfold Pnx.
   replace (Z.of_nat k+Z.of_nat (S i)+3) with (1+(Z.of_nat k+Z.of_nat i+3)) by lia.
   rewrite Z.pow_add_r by lia. change (4^1) with 4. lia.
Qed.
Lemma cz_bound k j : (7<=k)%nat -> Z.abs (czG k j)<=4^(Z.of_nat k+11+2*Z.of_nat j).
Proof.
 intro K. induction j as [|j IH].
 - pose proof (P_u k ltac:(lia)) as F. pose proof (lK_Z k ltac:(lia)) as G.
   replace (Z.of_nat k+11+2*Z.of_nat 0) with (11+Z.of_nat k) by lia. rewrite Z.pow_add_r by lia.
   pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) eq_refl ltac:(lia)) as X0. change (4^11) with 4194304.
   change (czG k 0) with (c6z k). unfold c6z,c5z,c4z,c2z. cbn [PL]. unfold Pnx. set (X:=4^Z.of_nat k) in *. clearbody X. lia.
 - change (czG k (S j)) with (17+18*Z.of_nat (PL k (5+j))+10*czG k j).
   pose proof (PL_bound k (5+j) ltac:(lia)) as B.
   replace (Z.of_nat k+Z.of_nat (5+j)+3) with ((Z.of_nat k+8+Z.of_nat j)) in B by lia.
   replace (Z.of_nat k+11+2*Z.of_nat (S j)) with (2+(Z.of_nat k+11+2*Z.of_nat j)) by lia.
   rewrite Z.pow_add_r by lia. change (4^2) with 16.
   assert (M:4^(Z.of_nat k+8+Z.of_nat j)<=4^(Z.of_nat k+11+2*Z.of_nat j)) by (apply Z.pow_le_mono_r;lia).
   pose proof (Nat2Z.is_nonneg (PL k (5+j))) as N0. revert IH B M N0. generalize (4^(Z.of_nat k+11+2*Z.of_nat j)),(4^(Z.of_nat k+8+Z.of_nat j)),(czG k j),(Z.of_nat (PL k (5+j))).
   intros. lia.
Qed.
Theorem row_scale_ok k j : (7<=k)%nat -> scaleOK (PL k (5+j)) (czG k j) (8*k+96+16*j).
Proof.
 intros K y Y.
 pose proof (PL_bound k (5+j) ltac:(lia)) as B.
 replace (Z.of_nat k+Z.of_nat (5+j)+3) with ((Z.of_nat k+8+Z.of_nat j)) in B by lia.
 pose proof (cz_bound k j K) as C.
 set (A:=4^(Z.of_nat k+8+Z.of_nat j)) in *.
 assert (A1:1<=A) by (unfold A;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k+8+Z.of_nat j) eq_refl ltac:(lia));lia).
 assert (C2:4^(Z.of_nat k+11+2*Z.of_nat j)<=A^2).
 { unfold A. rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia. }
 assert (D:4^Z.of_nat (8*k+96+16*j)=4^32*A^8*4^(8*Z.of_nat j)).
 { unfold A. rewrite <-Z.pow_mul_r by lia. rewrite <-!Z.pow_add_r by lia. f_equal. lia. }
 rewrite D.
 assert (W1:1<=4^(8*Z.of_nat j)) by (pose proof (Z.pow_pos_nonneg 4 (8*Z.of_nat j) eq_refl ltac:(lia));lia).
 assert (M:Z.of_nat y+2<=A^2).
 { unfold lin3e714_train.limit in Y. rewrite Nat.pow_2_r in Y. apply Nat2Z.inj_le in Y.
   rewrite Nat2Z.inj_mul in Y. set (z:=Z.of_nat (4*PL k (5+j)+16)) in *.
   assert (H:1<=z) by (unfold z;lia). assert (ZA:z+1<=A) by (unfold z;lia).
   transitivity ((z+1)^2);[nia|apply Z.pow_le_mono_l;lia]. }
 pose proof (BQ_poly y) as Q.
 assert (Q2:2048*(Z.of_nat y+2)^4<=2048*A^8).
 { replace (A^8) with ((A^2)^4) by ring. apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia]. }
 assert (A28:A^2<=A^8) by (apply Z.pow_le_mono_r;lia).
 assert (AA:A<=A^2) by (rewrite <-(Z.pow_1_r A) at 1;apply Z.pow_le_mono_r;lia).
 assert (T:4^32*A^8<=4^32*A^8*4^(8*Z.of_nat j)).
 { rewrite <-(Z.mul_1_r (4^32*A^8)) at 1. apply Z.mul_le_mono_nonneg_l;[|exact W1].
   apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|apply Z.pow_nonneg;lia]. }
 change (4^32) with 18446744073709551616 in *.
 pose proof (Nat2Z.is_nonneg (PL k (5+j))) as N0. pose proof (Nat2Z.is_nonneg y) as Y0.
 revert Q Q2 A28 AA T C C2 B A1 N0. clear.
 generalize (BQ y),(A^8),(A^2),(4^(8*Z.of_nat j)),(4^(Z.of_nat k+11+2*Z.of_nat j)),(czG k j),(Z.of_nat (PL k (5+j))),((Z.of_nat y+2)^4).
 intros. lia.
Qed.
Lemma PL_lift k j : (PL k 5+16*j<=PL k (5+j))%nat.
Proof.
 induction j as [|j IH];[change (5+0)%nat with 5%nat;lia|].
 replace (5+S j)%nat with (S (5+j)) by lia. change (PL k (S (5+j))) with (Pnx (PL k (5+j))).
 pose proof (PL_mono k 4) as M. change (PL k 1) with (Pnx (PK k)) in M. unfold Pnx in *. lia.
Qed.
Lemma row_room k j : (7<=k)%nat -> (j<=k)%nat -> (2*(8*k+96+16*j)<=PbK k /\ 8*k+96+16*j<=PL k (5+j))%nat.
Proof.
 intros K J. pose proof (lK_Z k ltac:(lia)) as G. pose proof (PL_lift k j) as Lf.
 destruct (fifth_room k K) as [_ R5].
 assert (E:4^Z.of_nat k=2^Z.of_nat k*2^Z.of_nat k) by (rewrite <-Z.pow_mul_l;reflexivity).
 pose proof (Z.pow_gt_lin_r 2 (Z.of_nat k) ltac:(lia) ltac:(lia)) as L.
 assert (S7:2^7<=2^Z.of_nat k) by (apply Z.pow_le_mono_r;lia).
 set (Y:=2^Z.of_nat k) in *. assert (H:128*Z.of_nat k<4^Z.of_nat k) by (rewrite E;change (2^7) with 128 in S7;nia).
 assert (H2:16384<=4^Z.of_nat k) by (rewrite E;change (2^7) with 128 in S7;nia).
 split;[unfold PbK,P0K;lia|lia].
Qed.
Lemma lam_divides i : (4|lamT i).
Proof.
 induction i as [|i (q & E)];[exists (lamT 0/4);vm_compute;reflexivity|].
 change (lamT (S i)) with (lamNext (lamT i)). unfold lamNext. rewrite E.
 exists (4*(q*muL (q*4))^2). ring.
Qed.
Theorem row_clear d r k j (u0:nat) :
 (7<=k)%nat -> (j<=k)%nat -> dP d=PL k (5+j) -> dlam d=lamT (4+j) -> dkap d=kapT k (4+j) ->
 plainRow d r -> (2*(8*k+96+16*j)<=u0)%nat -> clearOK d r u0.
Proof.
 intros K J EP EL EK A U0. destruct (row_room k j K J) as [Cap AP].
 refine (clear_general d r (czG k j) (8*k+96+16*j) (PbK k) u0 A ltac:(rewrite EL;exact (lam_divides _)) _ Cap
     ltac:(rewrite EP;exact AP) U0 ltac:(rewrite EP;exact (row_scale_ok k j K))).
 intros t T. rewrite EL,EK. exact (row_residue k j t ltac:(lia) T).
Qed.
