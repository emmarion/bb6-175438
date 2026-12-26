From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b1_jump lin3d25_train lin3d28_dd lin3e0_fastphi lin3e102_model lin3e104_cst lin3e17_law lin3e17_val lin3e20_asc lin3e20_zone lin3e212_merge lin3e213_pair lin3e220_merge lin3e221_blocks lin3e27_merge lin3e28_merge lin3e35_kap lin3e35_mwin lin3e35_wok lin3e38_sz lin3e448_cross lin3e525_tick lin3e701_range lin3e767_cross lin3e772_index lin3e772_res lin3e774_clock lin3e774_residue lin3e92_inv lin3e93_sweep lin3e9_inv lin3e9_unit lin3k_phi lin3r13_psi lin3r19_jump lin3r_round lin3s7_blk lin3t_round lin3v02_merge lin3v04_land lin3v04_train.
From L3 Require Import lin3e17_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r13_psi lin3r19_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_val lin3e20_asc lin3e20_zone lin3e27_merge lin3e28_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e525_tick lin3e767_cross lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR lin3e570_row.rowIn.
From L3 Require Import lin3e17_law lin3e774_residue lin3e28_merge lin3e772_res lin3e774_clock lin3e772_index lin3e767_cross lin3e38_sz lin3e35_kap lin3v04_land lin3e35_wok lin3e35_mwin lin3e102_model lin3e104_cst lin3e212_merge lin3e213_pair lin3e220_merge lin3e221_blocks lin3e92_inv lin3e448_cross lin3e701_range lin3v04_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation fullMerge := lin3v02_merge.fullMerge.
Theorem base_seed ka x b :
 let P:=PK ka in let h:=hK ka in let T:=b*scale P-chargeAt P x in
 (3<=ka)%nat -> x mod mZ h=clK ka ->
 digits P h T /\ (0<=T -> goodE P h T).
Proof.
 intros P h T K R.
 pose proof (h_bd ka K) as Hh. fold h in Hh.
 pose proof (P_l ka K) as PL. fold P in PL. unfold lK in PL.
 pose proof (LpN_lin (ka-1)) as Hl.
 assert (Size:(3*h+4<=P)%nat) by lia.
 set (M:=scale (S (S h))). set (A:=chargeAt P (clK ka)).
 destruct (scale_div (S (S h)) P ltac:(lia)) as [v V]. fold M in V.
 assert (W:mwin true P (ka+4) h (Z.to_N (A mod M))=true) by exact (mwin_K ka K).
 assert (F:forall bb,bb*scale P-chargeAt P x= -A+(bb*v-x/mZ h)*M).
 { intro bb. pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as U.
   rewrite R in U. unfold A,chargeAt. rewrite V.
   assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
   rewrite M4. nia. }
 assert (D:digits P h T).
 { split;[exact Size|].
   pose proof (dm_K ka K) as DM. fold P h in DM.
   change (Z.to_N (A mod M)=(4^N.of_nat (S (S h))-Tv (Wd (Nat.odd ka) [pB;pC;pA] (Nat.div2 ka)))%N) in DM.
   pose proof (Exv ka K) as EX. pose proof (EM ka K) as EMv. fold h in EMv.
   pose proof (v_ge ka K) as Hv. pose proof (u_v ka K) as Eu.
   pose proof (lK_4 ka ltac:(lia)) as El. unfold lK in El.
   pose proof (h_m ka K) as Eh. fold h in Eh.
   pose proof (powv ka K 5%nat) as E5. rewrite <-Eh in E5. change (4^N.of_nat 5)%N with 1024%N in E5.
   set (xm:=Tv (Wd (Nat.odd ka) [pB;pC;pA] (Nat.div2 ka))) in *.
   set (v2:=(4^N.of_nat (2*Nat.div2 ka))%N) in *.
   assert (MN:M=Z.of_N (4^N.of_nat (S (S h)))) by (unfold M,scale;rewrite p4_NZ;reflexivity).
   assert (HN:scale h=Z.of_N (4^N.of_nat h)) by (unfold scale;rewrite p4_NZ;reflexivity).
   pose proof (scale_pos (S (S h))) as L. fold M in L.
   pose proof (Z.mod_pos_bound A M L) as Bd.
   pose proof (Z.div_mod A M ltac:(lia)) as Dv.
   assert (Dz:A mod M=M-Z.of_N xm).
   { apply (f_equal Z.of_N) in DM. rewrite Z2N.id in DM by lia.
     rewrite DM,N2Z.inj_sub by (clear -EX EMv Hv;destruct (Nat.odd ka);lia). rewrite <-MN. reflexivity. }
   exists (Z.of_N xm),(b*v-x/mZ h-A/M-1).
   split.
   - unfold T. rewrite (F b). rewrite Dz in Dv.
     assert (Eq: -A=Z.of_N xm-(A/M+1)*M) by (clear -Dv;lia).
     rewrite Eq. change (scale (S (S h))) with M. ring.
   - unfold marginSize. change (scale (S (S h))) with M. rewrite MN,HN,EMv,E5.
     clear -EX Hv Eu El PL. destruct (Nat.odd ka);lia. }
 split;[exact D|]. intro X. split;[exact D|]. split;[exact X|].
 destruct (from_windowE P (ka+4) h A T W ltac:(lia) X (ex_intro _ _ (F b))) as [S1 En].
 split;[exact S1|]. split;[|exact En].
 apply (from_windowE P (ka+4) h A _ W ltac:(lia));[pose proof (scale_pos (S (S P)));lia|].
 exists (b*v-x/mZ h+16*v). unfold T. rewrite (F b),(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
Lemma bill_ceiling n (HS:SzOK n) r :
 15*(12*Z.of_nat n+16+4*r)<=352*4^Z.of_nat n ->
 128 * 4 ^ Z.of_nat n * r + PEc (S n) (KR n) true - psi (FE (PEof n) tE) 0 <
 4 * 4 ^ Z.of_nat (PEof n).
Proof.
 intro H0. pose proof (proj1 HS) as HR. pose proof (proj1 HR) as Hn.
 replace (PEof n) with (2*S n+2)%nat by (unfold PEof;lia).
 rewrite <- (mPE_R n HS), <- (mpsiE0_R n HS). unfold mPE,mpsiE0.
 rewrite (mcK_R n HS). set (p:=Z.of_nat n) in *.
 pose proof (cK_closed n) as EcK. pose proof (L_A n HR) as EL.
 pose proof (n_A n HR) as EN. pose proof (A_big n HR) as EB.
 assert (E1: 4 ^ Z.of_nat (2*S n+2) = 256 * (4 ^ p * 4 ^ p)).
 { replace (Z.of_nat (2*S n+2)) with (p+p+4) by (unfold p;lia).
   rewrite !Z.pow_add_r by (unfold p;lia). change (4^4) with 256. ring. }
  assert (E2 : 4 * 4 ^ (2 * p - 1) = 4 ^ p * 4 ^ p).
  { replace (4 ^ p * 4 ^ p) with (4 ^ (2 * p - 1 + 1)) by (rewrite <- Z.pow_add_r by (unfold p;lia); f_equal; unfold p;lia).
    rewrite Z.pow_add_r by (unfold p;lia). change (4 ^ 1) with 4. ring. }
  assert (E3 : 16 ^ Z.of_nat (S n) = 16 * (4 ^ p * 4 ^ p)).
  { change 16 with (4 ^ 2) at 1. rewrite <- Z.pow_mul_r by (unfold p;lia). replace (2 * Z.of_nat (S n)) with (p + p + 2) by (unfold p;lia).
    rewrite !Z.pow_add_r by (unfold p;lia). change (4 ^ 2) with 16. ring. }
  assert (E4 : 4 ^ Z.of_nat (S n) = 4 * 4 ^ p) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by (unfold p;lia); reflexivity).
  rewrite E1. rewrite E3, E4 in EcK.
  assert (EKC : mK p + mCw p = 12 * Z.of_N (LpN n) - 12 * p - 20) by (unfold mK, mCw,p; rewrite mL_L; ring).
  rewrite EKC.
 fold p in EL,EN,EB,EcK,H0.
 revert EcK EL EN EB H0 E2. generalize (cK n) (Z.of_N (LpN n)) (4^(2*p-1)) (4^p). clearbody p.
 clear. intros cK L b a EcK EL EN EB H0 E2.
 assert (H1:15*(12*p+16+4*r)<=352*a-1) by lia.
 assert (H2:a*(15*(12*p+16+4*r))<=a*(352*a-1)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (H3:a*(3*L)=a*(4*a-1)) by (rewrite EL;reflexivity).
 lia.
Qed.
Lemma base_contact ka i t :
 let P:=PK ka in let x:=remT ka i (2+t) in
 (3<=ka)%nat -> arrival_data ka i t ->
 contactData P x (sixGap P-4)%N (exS P (Z.to_N x)) (exN P (Z.to_N x)).
Proof.
 intros P x K (Y & S1 & U & D). fold P x in Y,S1,U,D.
 pose proof (ample P (regP ka K)) as Am. unfold sixGap in *. rewrite lin3e0_fastphi.LpF_eq in *.
 split;[exact S1|]. split;[lia|]. split;[lia|exact U].
Qed.
Theorem base_merge ka i t :
 (3<=ka)%nat -> valOKh ka i (2+t) -> arrival_data ka i t ->
 15*deficit ka i (2+t)<=352*4^Z.of_nat (PK ka) -> fullMerge ka i t.
Proof.
 intros K V Data Max l w r W.
 pose proof (base_contact ka i t K Data) as C. cbv zeta in C.
 pose proof (remT_resH ka K i (2+t) ltac:(lia) V) as Mod.
 destruct Data as (Y & S1 & U & D).
 set (P:=PK ka) in *. set (x:=remT ka i (2+t)) in *.
 set (a:=exS P (Z.to_N x)) in *. set (b:=exN P (Z.to_N x)) in *.
 assert (Price:trainPriceB P (hK ka) x).
 { split;[exact Y|]. split;[exact Max|]. intros [_ Hi].
   destruct (base_seed ka x 8 K Mod) as [Dg Gd]. fold P in Dg,Gd.
   change (8*scale P-chargeAt P x) with (startT P x) in Dg,Gd. apply Gd.
   destruct (Z_le_gt_dec 0 (startT P x)) as [Ok|Neg];[exact Ok|].
   pose proof (scale_pos P) as Sp.
   pose proof (far_enough _ _ _ _ _ _ Dg (first_clock P (startT P x) ltac:(lia))
     ltac:(pose proof (proj1 Dg);lia) ltac:(lia)) as Far.
   unfold startT,marginSize in *. lia. }
 destruct (train_mergeB P 4 (ka+4) (hK ka) (clK ka) (regP ka K) ltac:(lia) (mwin_K ka K)
    x a b (sixGap P-4)%N [] [] a b Price Mod (crosses_nil _ _ _ _ S1) C)
   as (j & m & H & rho & v & (_ & _ & Run) & (I & Path) & OG & PE).
 exists rho,v. split;[exact I|]. split.
 { unfold demand,billM,lin3e212_merge.debit. fold P x.
   rewrite (used_psi (FE (PEof P) tE) rho rho (or_introl eq_refl)
       ltac:(change (rho<=LpN (PEof P)-1)%N;clear - I;lia) (N.le_refl _)).
   rewrite N.sub_diag,PE. reflexivity. }
 split;[exact OG|]. split.
 { unfold billM,lin3e212_merge.debit,sizeM. fold P x. rewrite p4_eq.
   exact (bill_ceiling P (szPL ka 0 K) x Max). }
 specialize (Run (ls l (btoks (blocks ka i t)))
    (trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat (N.of_nat w)) *> r))).
 specialize (Path (N.of_nat w) (ls l (btoks (blocks ka i t))) r ltac:(lia)).
 replace (N.to_nat (N.of_nat w-4)) with (w-4)%nat in Path by lia.
 unfold before_merge,Arr,trainS. fold P x a b.
 unfold sixGap in Run. rewrite lin3e0_fastphi.LpF_eq in Run.
 exact (evstep_progress_trans _ _ _ _ Run Path).
Qed.
