From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3d25_train lin3e105_skel lin3e107_cfold lin3e111_conv lin3e111_marg lin3e17_val lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e683_rank lin3e714_reserve lin3e714_train lin3e758_atom lin3e758_cash lin3e758_cost lin3e758_floor lin3e758_ice lin3e758_width lin3e82_word lin3e93_frz lin3e93_sweep lin3e98_frz0 lin3f10_guard lin3f14_frozen lin3i03_meter lin3k_phi lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e111_marg lin3e714_reserve lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e131_foldw.vfrzW lin3e131_foldw.frz1F.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
From L3 Require Import lin3e111_marg lin3f10_guard lin3f14_frozen lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
From L3 Require Import lin3e82_word lin3e111_conv lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
From Coq Require Import Bool.
From L3 Require Import lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e51_wake lin3e93_frz lin3e98_frz0 lin3e107_cfold lin3e93_sweep.
Local Open Scope nat_scope.
From L3 Require Import lin3v07_zero.
From L3 Require lin3xb8_zeron lin3x48_law lin3v07_marg lin3f79_pot lin3f79_base lin3xt6_core.
(* lin3xu4_word: the frozen word behind a register on KE with residue 0, head digit 1 (zero_word) or 0 (zeroN_word), in BOTH step relations (StepB):
   before, zero_word had StepM only and zeroN_word StepOKC only. *)
Theorem zeroN_motion s p g a : lin3xb8_zeron.vzeroN s p g=Some a ->
 StepM s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 unfold lin3xb8_zeron.vzeroN. intro H.
 destruct (lin3xb8_zeron.vfrz0n s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN p)) as [v|] eqn:E2;[|discriminate].
 assert (OK:StepOKC s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a).
 { pose proof (StepOKC_trans u _ _ v _ _ a (vtrainC_ok (dtsN p) u v E2) (vendC_ok v false (g-bnE p) a H)) as B.
   intros W G HR l n r. destruct (lin3xb8_zeron.vfrz0n_ok s p g u E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
   destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2,G2,n2. split;[exact HR2|]. split.
   - eapply evstep_trans;[exact R1|exact R2].
   - rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. lia. }
 split;[exact OK|]. intro A.
 assert (U:valid u).
 { destruct A as (W & G & R). destruct (lin3xb8_zeron.vfrz0n_ok s p g u E1 W G R 0inf 0 0inf)
   as (X & Y & n & Rep0 & _). exists X,Y. exact Rep0. }
 pose proof (train_rank _ _ _ E2) as T. rewrite dtsN_length in T.
 pose proof (end_rank _ _ _ _ H) as ER.
 assert (WK:rank s<=rank u<=rank s+2 /\ canStart s /\ (bnE p<=g)%N).
 { clear -E1. destruct s as [[[k hd] q] I]. unfold lin3xb8_zeron.vfrz0n in E1. destruct k;try discriminate E1.
   destruct hd as [|x hd];[|discriminate E1].
   destruct (andb (andb (Nat.leb 1 p) (N.leb (bnE p) g)) (Nat.eqb (bres I) 0)) eqn:C0;[|discriminate].
   apply andb_true_iff in C0 as [C0 _]. apply andb_true_iff in C0 as [_ Hg]. apply N.leb_le in Hg.
   split;[|split;[|exact Hg]].
   - price_branches E1.
   - lower_cases E1. }
 destruct WK as (WK & FL & Hg).
 assert (WP:(Z.of_nat (length (fzBL p (N.to_nat g)))<=68*p4 p+Z.of_N (g-bnE p))%Z).
 { pose proof (lin3e758_width.cell_rate p) as CR. pose proof (frz_room0 p) as HN.
   unfold fzBL. rewrite !length_app,flat_len,!lpow_length. cbn [length rl rtl] in *. unfold bnE in *. lia. }
 exact (frozen_cost s p (g-bnE p)%N _ v a A FL ltac:(lia) ltac:(lia)
   ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U E2) H) WP).
Qed.
Section Pot.
Import lin3f79_pot lin3f79_base.
Local Open Scope Z_scope.
Local Opaque p4 lval mf0Z.
Lemma cells0 p g : (bnE p<=g)%N ->
 Z.of_nat (length (fzBL p (N.to_nat g)))<=14+Z.of_N (g-bnE p)+16*Z.of_N (6*LpN p)+1000.
Proof.
 intro H. pose proof (frz_room0 p) as HN. unfold fzBL. rewrite !length_app,flat_len,!lpow_length. cbn [length rl rtl] in *.
 pose proof (lin3d18_late.Lp_ge p). rewrite LpN_eq. unfold bnE in *. lia.
Qed.
Lemma mf0Z_pos q : 0<=mf0Z (Z.of_nat q).
Proof. rewrite mf0_Z. lia. Qed.
Lemma vfrz0_law s p g s1 W G : vfrz0 s p g=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g)))
 <=16*ivS s+Z.of_nat (length (fbL p (N.to_nat (g-bnE p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrz0 in H.
 destruct k;try discriminate H. destruct Hd as [|hd [|x Hd]];try discriminate H.
 destruct (rep_up _ _ _ _ _ _ HR) as [HH UP]. pose proof (low_iv [hd] q Iv HH) as LO. rewrite fbL_len.
 pose proof (mf0Z_pos q) as MP.
 destruct (andb (andb (Nat.leb 1 p) (N.leb (bnE p) g)) (Nat.eqb (bres Iv) 0)) eqn:C0;[|discriminate].
 apply andb_true_iff in C0 as [C0 _]. apply andb_true_iff in C0 as [_ Hg]. apply N.leb_le in Hg. pose proof (cells0 p g Hg) as CL.
 brk H;props;getS H s1;fin2 HH q.
Qed.
Lemma vfrz0n_law s p g s1 W G : lin3xb8_zeron.vfrz0n s p g=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g)))
 <=16*ivS s+Z.of_nat (length (fbL p (N.to_nat (g-bnE p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold lin3xb8_zeron.vfrz0n in H.
 destruct k;try discriminate H. destruct Hd as [|hd Hd];[|discriminate H].
 destruct (rep_up _ _ _ _ _ _ HR) as [HH UP]. pose proof (low_iv [] q Iv HH) as LO. rewrite fbL_len.
 pose proof (mf0Z_pos q) as MP.
 destruct (andb (andb (Nat.leb 1 p) (N.leb (bnE p) g)) (Nat.eqb (bres Iv) 0)) eqn:C0;[|discriminate].
 apply andb_true_iff in C0 as [C0 _]. apply andb_true_iff in C0 as [_ Hg]. apply N.leb_le in Hg. pose proof (cells0 p g Hg) as CL.
 cbv zeta in H. brk H;props;getS H s1;fin2 HH q.
Qed.
Lemma vzero_okL s p g a : vzero s p g=Some a ->
 StepOKL s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 intro H. apply StepOKL_intro;[exact (proj1 (zero_motion _ _ _ _ H))|]. intros W G HR. unfold vzero in H.
 destruct (vfrz0 s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN p)) as [v|] eqn:E2;[|discriminate].
 pose proof (StepOKL_trans u _ _ v _ _ a (vtrainC_okL (dtsN p) u v E2) (vendC_okL v false (g-bnE p) a H)) as B.
 pose proof (vfrz0_law s p g u W G E1 HR) as F1.
 destruct (vfrz0_ok s p g u E1 W G HR 0inf O 0inf) as (W1 & G1 & n1 & HR1 & _).
 pose proof (StepOKL_law _ _ _ _ _ _ B HR1) as L. rewrite fbL_len in F1. change (length (endc false)) with 14%nat in *. unfold Law in *. lia.
Qed.
Lemma vzeroN_okL s p g a : lin3xb8_zeron.vzeroN s p g=Some a ->
 StepOKL s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
 intro H. apply StepOKL_intro;[exact (lin3xb8_zeron.zeroN_run _ _ _ _ H)|]. intros W G HR. unfold lin3xb8_zeron.vzeroN in H.
 destruct (lin3xb8_zeron.vfrz0n s p g) as [u|] eqn:E1;[|discriminate].
 destruct (vtrain u (dtsN p)) as [v|] eqn:E2;[|discriminate].
 pose proof (StepOKL_trans u _ _ v _ _ a (vtrainC_okL (dtsN p) u v E2) (vendC_okL v false (g-bnE p) a H)) as B.
 pose proof (vfrz0n_law s p g u W G E1 HR) as F1.
 destruct (lin3xb8_zeron.vfrz0n_ok s p g u E1 W G HR 0inf O 0inf) as (W1 & G1 & n1 & HR1 & _).
 pose proof (StepOKL_law _ _ _ _ _ _ B HR1) as L. rewrite fbL_len in F1. change (length (endc false)) with 14%nat in *. unfold Law in *. lia.
Qed.
End Pot.
Import lin3xt6_core.
Lemma shortB s p g a : lin3v07_marg.vshort s p g=Some a -> StepB s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof. intro H. split;[exact (lin3v07_marg.short_motion _ _ _ _ H)|exact (lin3x48_law.vshort_okL _ _ _ _ H)]. Qed.
Lemma zeroB s p g a : vzero s p g=Some a -> StepB s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof. intro H. split;[exact (zero_motion _ _ _ _ H)|exact (vzero_okL _ _ _ _ H)]. Qed.
Lemma zeroNB s p g a : lin3xb8_zeron.vzeroN s p g=Some a -> StepB s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof. intro H. split;[exact (zeroN_motion _ _ _ _ H)|exact (vzeroN_okL _ _ _ _ H)]. Qed.
