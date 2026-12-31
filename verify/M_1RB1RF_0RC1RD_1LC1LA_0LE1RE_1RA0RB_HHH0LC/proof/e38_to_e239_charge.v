(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e27_to_e38_up e35_to_e702_origin e37_to_e127_toti e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e16_child.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e38_lvl.
Import lin3b1_jump lin3s7_blk lin3e20_zone lin3e35_kap lin3e38_sz.
Local Open Scope N_scope.
Fixpoint PL (ka i : nat) : nat := match i with O => PK ka | S i' => Pnx (PL ka i') end.
(* Both widths have the same short tail calculation.  The level
   increases the large place value, the row the small one. *)
Lemma PL_fam ka i : N.of_nat (PL ka i) + 2 * LpN i = 46 * LpN (ka - 1 + i) + 12.
Proof.
  induction i as [|i IH].
  - rewrite Nat.add_0_r. change (LpN 0) with 1. cbn [PL]. unfold PK, P0K, lK. lia.
  - rewrite Nat.add_succ_r, !LpN_S. cbn [PL]. unfold Pnx. lia.
Qed.
Theorem regPL ka i : (3 <= ka)%nat -> RegSz (PL ka i).
Proof.
  intro K. apply (regular_sizes _ (ka - 1 + i) i); [lia| |apply PL_fam].
  induction i as [|i IH]; [exact (proj1 (regP ka K))|]. cbn [PL]. unfold Pnx. lia.
Qed.
End lin3e38_lvl.

Module lin3e39_sz.
Import lin3e16_child lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e20_zone lin3e27_merge lin3e27_law lin3e35_kap lin3e35_cst lin3e35_hcr
 lin3e36_deb lin3e38_sz lin3e38_lvl lin3e38_k2.
Local Open Scope N_scope.
Definition ChSz (n : nat) : Prop :=
  kapG 3 (2 * n + 3) = N.of_nat (2 * n + 3) + 1 /\ kapG 1 (2 * n + 3) = N.of_nat (2 * n + 3) - 1 /\
  kapG 1 (2 * n + 4) = N.of_nat (2 * n + 4) /\ nb (blkN (2 * n + 3) (LpN (2 * n + 3) - 2)).
Theorem chPL ka i : (3 <= ka)%nat -> ChSz (PL ka i).
Proof.
  intro K. pose proof (PL_fam ka i) as E.
  set (m := (ka - 1 + i)%nat) in *. set (n := PL ka i) in *.
  assert (Q : (S (S i) <= m)%nat) by (unfold m; lia).
  split; [|split; [|split]].
  - rewrite (proj1 (child_width m i (2*n+3) 3 0 Q ltac:(lia) ltac:(lia) ltac:(lia))). lia.
  - rewrite (proj1 (child_width m i (2*n+3) 1 2 Q ltac:(lia) ltac:(lia) ltac:(lia))). lia.
  - rewrite (proj1 (child_width m i (2*n+4) 1 1 Q ltac:(lia) ltac:(lia) ltac:(lia))). lia.
  - exact (proj2 (child_width m i (2*n+3) 2 1 Q ltac:(lia) ltac:(lia) ltac:(lia)) eq_refl).
Qed.
Local Open Scope Z_scope.
Definition CONL (n : nat) : Z :=
  CONa (KR n) (lin3d27_death.tollL n) (OGc (S n) (KR n)) (PEc (S n) (KR n))
       (psi (FE (2 * S n + 2) tE) 0) (Z.of_nat (lin3m2_ahalf.cOv (2 * S n + 2))) (Z.of_nat (2 * n + 3))
       (psi (FO (2 * (2 * n + 3) + 3) tE) 0)
       (Z.of_nat (cQ (2 * (2 * n + 3) + 3)))
       (Z.of_nat (debc (2 * n + 3)) + U16' n) (Z.of_N (LpN (2 * n + 4))).
Lemma FF_LfG n : lin3e16_child.FF (2 * n + 3) = 3 * Z.of_N (LpN (2 * n + 4)) + 1.
Proof. unfold lin3e16_child.FF. rewrite <- pow4_L. f_equal. lia. Qed.
Section Ch.
Variable n : nat.
Hypothesis HR : RegSz n.
Hypothesis HC : ChSz n.
Hypothesis HR2 : RegSz (Pnx n).
Let Hn : (N.to_nat 976 <= n)%nat. Proof. exact (proj1 HR). Qed.
Theorem U16c_R : U16' n = 8 * Z.of_N (LpN (2 * n + 3)) - 6 * Z.of_nat n - 8.
Proof. unfold U16'. rewrite (U16_gen (2 * n + 3) ltac:(lia)). rewrite (proj1 HC). lia. Qed.
Theorem debc_R : debc (2 * n + 3) = 4%nat.
Proof. apply debc_blkN; [lia|]. exact (proj2 (proj2 (proj2 HC))). Qed.
Theorem ccU_R : Z.of_nat (debc (2 * n + 3)) + U16' n = 8 * Z.of_N (LpN (2 * n + 3)) - 6 * Z.of_nat n - 4.
Proof. rewrite U16c_R, debc_R. lia. Qed.
Theorem psiO0_R : psi (FO (2 * (2 * n + 3) + 3) tE) 0 = - (28 * Z.of_nat n + 77).
Proof. replace (2 * (2 * n + 3) + 3)%nat with (S (Pnx n)) by (unfold Pnx; lia). rewrite (psiO_R _ HR2). unfold Pnx. lia. Qed.
Theorem uEcQ_R : Z.of_nat (cQ (2 * (2 * n + 3) + 3)) = 4.
Proof. replace (2 * (2 * n + 3) + 3)%nat with (S (Pnx n)) by (unfold Pnx; lia). rewrite (cQ_R _ HR2). reflexivity. Qed.
Theorem cOv_R : lin3m2_ahalf.cOv (2 * S n + 2) = 4%nat.
Proof.
  pose proof (cOv_gen (2 * n + 3)) as E. replace (S (2 * n + 3)) with (2 * S n + 2)%nat in E by lia.
  rewrite (proj1 (proj2 HC)) in E. replace (2 * S n + 2)%nat with (2 * n + 4)%nat in E |- * by lia.
  rewrite (proj1 (proj2 (proj2 HC))) in E. lia.
Qed.
Theorem psiE0_R : psi (FE (2 * S n + 2) tE) 0 = - (14 * Z.of_nat n + 36).
Proof. replace (2 * S n + 2)%nat with (S (2 * n + 3)) by lia. rewrite psiE_gen. rewrite (proj1 (proj2 HC)). lia. Qed.
Theorem OGPE_R : OGc (S n) (KR n) - PEc (S n) (KR n) = 8 * Z.of_N (LpN n) + 11 * Z.of_nat n + 42.
Proof.
  pose proof (EzR n HR) as E. rewrite (UK_R n HR) in E. pose proof (KR_R n HR) as EK. pose proof (L_A n HR) as EL.
  set (og := OGc (S n) (KR n)) in *. set (pe := PEc (S n) (KR n)) in *. clearbody og pe.
  rewrite EK in E. clear EK. revert E EL. generalize (4 ^ Z.of_nat n), (Z.of_N (LpN n)). intros a l E EL. lia.
Qed.
(* The child contributes twice L(2n+4) minus eight times L(2n+3).
   These are consecutive repunits, so only the constant 2 survives. *)
Theorem CON_R : CONL n = 18 * Z.of_nat n + 13 - 64 * 4 ^ Z.of_nat n.
Proof.
  unfold CONL, CONa. rewrite OGPE_R, ccU_R, psiO0_R, uEcQ_R, cOv_R, psiE0_R.
  rewrite (KR_R n HR), (UK_R n HR).
  replace (2*n+4)%nat with (S (2*n+3)) by lia. rewrite lin3s7_blk.LpN_S.
  pose proof (L_A n HR). lia.
Qed.
End Ch.
Theorem CON_PL ka i : (3 <= ka)%nat ->
  CONL (PL ka i) = 18 * Z.of_nat (PL ka i) + 13 - 64 * 4 ^ Z.of_nat (PL ka i).
Proof. intro Hk. exact (CON_R (PL ka i) (regPL ka i Hk) (chPL ka i Hk) (regPL ka (S i) Hk)). Qed.
End lin3e39_sz.

Module lin3e104_cst.
Import lin3e20_zone lin3e38_sz lin3e38_lvl lin3e39_sz.
Definition SzOK (n : nat) : Prop := RegSz n /\ ChSz n /\ RegSz (Pnx n).
Theorem szPL ka i : (3 <= ka)%nat -> SzOK (PL ka i).
Proof. intro Hk. split; [exact (regPL ka i Hk)|]. split; [exact (chPL ka i Hk)|exact (regPL ka (S i) Hk)]. Qed.
End lin3e104_cst.

Module lin3e212_cost.
(* the bill in closed form: one linear identity in a*a, a*r, a*n and a *)
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e20_zone lin3e27_merge lin3e38_sz lin3e104_cst.
Lemma bill_form n (HS:SzOK n) r : let a:=4^Z.of_nat n in
 1000000<=a /\ 0<=Z.of_nat n /\ 12*Z.of_nat n+4<=4*a /\ (exists L,3*L=4*a-1) /\ 4^Z.of_nat (PEof n)=256*(a*a) /\
 15*(128*a*r+PEc (S n) (KR n)-psi (FE (PEof n) tE) 0)=1920*(a*r)+4096*(a*a)+5760*(a*Z.of_nat n)+7680*a+90*Z.of_nat n+104.
Proof.
 intro a. pose proof (proj1 HS) as HR.
 split;[exact (A_big _ HR)|]. split;[lia|]. split;[exact (n_A _ HR)|].
 split;[exists (Z.of_N (LpN n));exact (L_A _ HR)|]. split.
 - unfold PEof,a. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul.
   replace (Z.of_nat 2*Z.of_nat n) with (Z.of_nat n+Z.of_nat n) by lia.
   rewrite !Z.pow_add_r by lia. change (4^Z.of_nat 4) with 256. ring.
 - replace (PEof n) with (2*S n+2)%nat by (unfold PEof;lia).
   rewrite (lin3e39_sz.psiE0_R n HR (proj1 (proj2 HS))).
   pose proof (lin3e38_lvk.PE_exact n HR) as E. cbv zeta in E. unfold a. lia.
Qed.
Lemma merge_floor n (HS:SzOK n) r : 0 <= r ->
 4 ^ Z.of_nat (PEof n) <
 128 * 4 ^ Z.of_nat n * r + PEc (S n) (KR n) - psi (FE (PEof n) tE) 0.
Proof.
 intro R. destruct (bill_form n HS r) as (A & P & Q & (L & EL) & E & F). cbv zeta in *. rewrite E. set (a:=4^Z.of_nat n) in *.
 pose proof (Z.mul_nonneg_nonneg a r ltac:(lia) R). pose proof (Z.mul_nonneg_nonneg a _ ltac:(lia) P). pose proof (Z.mul_nonneg_nonneg a a ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma bill_ceiling n (HS:SzOK n) r :
 15*(12*Z.of_nat n+16+4*r)<=352*4^Z.of_nat n ->
 128 * 4 ^ Z.of_nat n * r + PEc (S n) (KR n) - psi (FE (PEof n) tE) 0 <
 4 * 4 ^ Z.of_nat (PEof n).
Proof.
 intro R. destruct (bill_form n HS r) as (A & P & Q & (L & EL) & E & F). cbv zeta in *. rewrite E. set (a:=4^Z.of_nat n) in *.
 pose proof (Z.mul_le_mono_nonneg_l (15*(12*Z.of_nat n+16+4*r)) (352*a-1) a ltac:(lia) ltac:(lia)). lia.
Qed.
End lin3e212_cost.

Module lin3e214_ceiling.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e20_zone lin3e27_merge lin3e104_cst lin3e38_lvk lin3e212_cost.
Lemma tight_ceiling n (HS:SzOK n) r : (5<=n)%nat -> 4*r <= 4^Z.of_nat n ->
 4*(128 * 4 ^ Z.of_nat n * r + PEc (S n) (KR n) - psi (FE (PEof n) tE) 0)
   < 5 * 4 ^ Z.of_nat (PEof n).
Proof.
 intros N5 R. pose proof (p4_lin n N5) as Lin. destruct (bill_form n HS r) as (A & P & Q & (L & EL) & E & F). cbv zeta in *. rewrite E. set (a:=4^Z.of_nat n) in *.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) R). pose proof (Z.mul_le_mono_nonneg_r _ _ a ltac:(lia) A).
 assert (60*Z.of_nat n<=a) by lia. pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) H1). lia.
Qed.
Lemma ceiling n (HS:SzOK n) r : (5<=n)%nat -> 4*r <= 4^Z.of_nat n ->
 2*(128 * 4 ^ Z.of_nat n * r + PEc (S n) (KR n) - psi (FE (PEof n) tE) 0)
   < 3 * 4 ^ Z.of_nat (PEof n).
Proof. intros N5 R. pose proof (tight_ceiling n HS r N5 R). pose proof (Z.pow_nonneg 4 (Z.of_nat (PEof n)) ltac:(lia)). lia. Qed.
End lin3e214_ceiling.

Module lin3e239_charge.
Import lin3e9_unit lin3e27_merge lin3e38_lvk lin3e38_sz.
Theorem price_limits n : RegSz n ->
 let a:=4^Z.of_nat n in
 200*(a*a)<=PEc (S n) (KR n)<=1024*(a*a) /\
 128*(a*a)<=OGc (S n) (KR n)<=1024*(a*a).
Proof.
 intros R a.
 pose proof (PE_exact n R) as E. pose proof (OG_exact n R) as O.
 cbv zeta in E,O. pose proof (A_big _ R) as B. pose proof (n_A _ R) as N.
 fold a in E,O,B,N. clearbody a.
 assert (0<=3*(Z.of_nat n*a)<=a*a) by (clear - B N;nia).
 assert (1000000*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Lemma charge_limits n : RegSz n ->
 let a:=4^Z.of_nat n in
 200*(a*a)<=PEc (S n) (KR n)<=1024*(a*a).
Proof. intro R. exact (proj1 (price_limits _ R)). Qed.
End lin3e239_charge.
