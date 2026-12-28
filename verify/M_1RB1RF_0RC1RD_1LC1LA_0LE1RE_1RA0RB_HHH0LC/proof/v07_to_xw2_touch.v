(* 10 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand e0_to_e0_fastphi e111_conv_to_int e131_to_f79_base e134_to_i06_rear e136_to_e608_balance e15_to_e17_bval
 e17_to_e54_endl e478_to_e478_gen e51_to_e107_sweep e54_to_e90_res e93_to_e191_boundary e98_frz0_to_wake r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v07_zero.
(* A KE contact flips the presence of a head digit and doubles zl.
   The gap behind the touched object can be arbitrary. *)
Import lin3b1_jump lin3e17_val lin3e82_word lin3e93_sweep lin3e98_frz0 lin3e105_skel lin3e107_cfold lin3e111_marg lin3e714_reserve lin3e714_step
 lin3e714_train.
Local Opaque p4.
Definition bnE (p:nat) : N := N.of_nat (Nfz p).
Definition contactE (s:sst) (room:N) :=
  match s with
  | (KE,Hd,q,Iv) => turnE Hd q Iv (Z.of_N room) 8 12 16
  | _ => None
  end.

Lemma contact_mg Hd q Iv room m :
  2<=q -> Mg (KE,Hd,q,Iv) m -> (BQ q<=m)%Z -> (BQ q<=Z.of_N room)%Z ->
  exists a, contactE (KE,Hd,q,Iv) room = Some a /\
    (Mg a (2*m-Z.of_N room-40) /\ 2*zl a=4*zl (KE,Hd,q,Iv))%Z.
Proof.
  intros Q M B L. unfold BQ in *. cbv zeta in *. polys q.
  pose proof (p4S' q) as PS. pose proof (bres_lt Iv) as BL.
  cbn [contactE]. unfold turnE,lval. cbv zeta.
  destruct Hd as [|h [|d Hd]]; cbn [Mg] in M; [| |contradiction].
  - cbn [hv]. destruct M as [M|M]; fin_mg2.
  - destruct M as [Hh M]. cbn [hv]. destruct h as [|[|h]]; [| |lia]; fin_mg2.
Qed.

(* The incoming width contributes a multiple of four to the new value.
   Its residue therefore depends only on -2I-room. *)
Lemma contact_fit Hd q Iv room a c :
  length Hd<=1 -> contactE (KE,Hd,q,Iv) room = Some a ->
  bokP c (bres (-2*Iv-Z.of_N room)) ->
  fits a (KE,1-length Hd,q+length Hd,c).
Proof.
  intros L E B. cbn [contactE] in E. unfold turnE in E. cbv zeta in E.
  destruct Hd as [|h [|d Hd]]; cbn [length] in *; [| |lia];
    ifs E; apply Some_inj in E; subst a; unfold fits; cbn [length];
    repeat split; try reflexivity; try lia; unfold bokP,bres in *; lia.
Qed.
Local Opaque BQ.
Lemma contact_margin r X h q b s room c :
  (1<=r)%Z -> (64<=X)%Z -> 64<=q -> (BQ q<=Z.of_N room)%Z ->
  (Z.of_N room+40<=32*X)%Z -> margin r X KE h q b s ->
  (forall Iv, bokP b (bres Iv) -> bokP c (bres (-2*Iv-Z.of_N room))) ->
  exists a, contactE s room = Some a /\ margin r X KE (1-h) (q+h) c a.
Proof.
  intros R A Q L U F C.
  destruct (open_any _ _ _ _ _ _ _ R A (or_introl Q) F)
    as (Hd & Iv & m & -> & <- & J & _ & M & B & D).
  destruct (contact_mg Hd q Iv room m ltac:(lia) M B L) as (a & E & H & T).
  exists a. split; [exact E|]. split.
  - refine (contact_fit Hd q Iv room a _ _ E (C Iv J)).
    destruct Hd as [|d [|t Hd]]; cbn [Mg length] in *; tauto || lia.
  - shut H.
Qed.

(* In a frozen word room = 6*LpN p. The new residue must be even
   and the following train accepts either even value. *)
Definition frozenE (s:sst) p g :=
  if (Nat.leb 1 p && (bnE p <=? g)%N)%bool then
    match contactE s (6*LpN p) with
    | Some u => match vtrain u (dtsN p) with
                | Some v => vend v false (g-bnE p)
                | None => None end
    | None => None end
  else None.

Lemma frozen_margin r P h q b s p g :
  (1<=r)%Z -> 128<=P -> 1<=p<=S P -> 64<=q ->
  (BQ q<=Z.of_N (6*LpN p))%Z -> (Z.of_N (6*LpN p)+40<=32*p4 P)%Z ->
  (bnE p<=g)%N -> (BQ (q+h+p)<=Z.of_N (g-bnE p)<=64*p4 P)%Z ->
  margin r (p4 P) KE h q b s ->
  exists a, frozenE s p g = Some a /\ margin r (p4 P) K1 (1-h) (q+h+p+2) (rN (g-bnE p)) a.
Proof.
  intros R L J Q B U G D F. pose proof (big_price P L) as A.
  assert (C:forall Iv, bokP b (bres Iv) -> bokP 4 (bres (-2*Iv-Z.of_N (6*LpN p)))).
  { intros Iv _. unfold bokP,bres. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6%Z. lia. }
  destruct (contact_margin r _ h q b s _ 4 R A Q B U F C) as (u & Eu & Mu).
  destruct (pay_train r P KE (1-h) (q+h) 4 u p R L ltac:(discriminate)
    J ltac:(lia) (N2Z.is_nonneg _) Mu) as (v & Ev & Mv).
  destruct (end_KE r _ (1-h) (q+h+p) v (g-bnE p)%N R A ltac:(lia) D Mv) as (a & Ea & Ma).
  exists a. split; [|exact Ma]. unfold frozenE.
  assert (H:Nat.leb 1 p=true) by (apply Nat.leb_le;lia).
  apply N.leb_le in G. rewrite H,G,Eu,Ev. exact Ea.
Qed.
End lin3v07_zero.

Module lin3w58_life.
Import lin3r_rules lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_val lin3e17_any lin3e93_frz lin3e107_cons lin3e107_cfold lin3e98_frz0.
Lemma ew_blk q rho : rho < Lp q -> (Ew (blk q rho) + Z.of_N (cellsW (blk q rho)) + 2 * Z.of_nat q = 3 * Z.of_nat rho)%Z.
Proof.
  intro H. assert (HN : (N.of_nat rho < LpN q)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk q rho)) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E3.
  rewrite Ew_Ev, blk_len in E3. rewrite <- blkN_eq in E3 at 1. rewrite idx_blkN in E3 by exact HN. lia.
Qed.
Lemma tlen_dts P : 1 <= P -> tlenN (dtsN P) = 4 * P + 2 * Lp P - 2.
Proof.
  induction P as [|P IH]; intro H; [lia|]. destruct P as [|P]; [reflexivity|].
  specialize (IH ltac:(lia)). remember (S P) as Q. cbn [dtsN tlenN Lp]. rewrite IH, lin3e0_fastphi.LpF_eq, LpN_eq.
  pose proof (Lp_pos Q). lia.
Qed.
Lemma word_cells P g : 1 <= P -> length (fzBL P (Nfz P + g)) = length (fbL P g) + 6 * Lp P + 6.
Proof.
  intro H. rewrite fbL_len, (tlen_dts P H). unfold fzBL. rewrite !length_app, len_p1, len_p1, flat_len.
  pose proof (frz_room0 P) as R. pose proof (Lp_pos P). cbn [rl rtl] in *. lia.
Qed.
Definition polyL (q : nat) : nat := 4 * (mf q + 1) + 12 * q + 12.
End lin3w58_life.

Module lin3xu4_word.
(* A contact changes both the tape and the potential. The object may
   be an ordinary frozen word or a collision leaving a shorter word. *)
Import List Arith Lia NArith ZArith Bool Individual62 ES_v3 lin3r_rules lin3t_round lin3b1_jump lin3k_phi lin3e17_val lin3e51_wakef lin3e93_sweep lin3e98_frz0
 lin3e107_cfold lin3f79_pot lin3f79_base lin3v07_zero lin3w58_life ListNotations.
Local Open Scope nat_scope.
Lemma contact_first Hd q Iv room obj beh Mo Mb a :
  (forall r, obj r=Mo *> r) -> (forall r, beh r=Mb *> r) ->
  lin3zg_core.Touches tE tE (lin3zg_touch.aftE (bres Iv))
    (fun r => [S0]^^(bres Iv) *> obj r) beh (N.to_nat room) ->
  length Mo <= length Mb + 16*N.to_nat room + 1000 ->
  contactE (KE,Hd,q,Iv) room = Some a ->
  First (KE,Hd,q,Iv) obj (length Mo) beh (length Mb) a.
Proof.
  intros EO EB T B E W G HR. split.
  - refine (land_step KE Hd q Iv KE (N.to_nat room) obj beh Mo Mb a EO EB _ W G HR).
    cbn [contactE] in E. rewrite <- N_nat_Z in E.
    refine (turn_lands Hd q Iv _ 8 12 16 _ _ _ _ _ _ T E).
    all: destruct (bres Iv) as [|[|b]]; cbn [lin3zg_touch.oE]; lia.
  - destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
    pose proof (low_iv Hd q Iv HH) as LO.
    cbn [contactE] in E. unfold turnE in E. cbv zeta in E.
    destruct Hd as [|hd [|x Hd]]; [| |discriminate HH];
      brk E; props; getS E a; fin2 HH q.
Qed.

Theorem frozen_ok s p g a : frozenE s p g=Some a ->
  StepOKL s (fun r => fzB p ([S0]^^(N.to_nat g) *> r)) (length (fzBL p (N.to_nat g))) a.
Proof.
  unfold frozenE. destruct (Nat.leb 1 p && (bnE p <=? g)%N)%bool eqn:H; [|discriminate].
  apply andb_true_iff in H as [P G]. apply Nat.leb_le in P. apply N.leb_le in G.
  destruct (contactE s (6*LpN p)) as [u|] eqn:C; [|discriminate].
  destruct (vtrain u (dtsN p)) as [v|] eqn:V; [|discriminate]. intro E.
  pose proof (fbL_okL p (g-bnE p)%N _ _ _ V E) as S.
  rewrite dts_dtsN in S. set (t:=N.to_nat (g-bnE p)) in *.
  replace (N.to_nat g) with (Nfz p + t) by (unfold t,bnE in *;lia).
  refine (first_join _ _ _ _ _ _ _ _ S).
  destruct s as [[[k Hd] q] Iv]. destruct k; try discriminate C.
  refine (contact_first Hd q Iv (6*LpN p) _ _ _ _ _
    (fun r => fzB_L p _ r) (fun r => fbehind_L p t r) _ _ C).
  - replace (N.to_nat (6*LpN p)) with (6*Lp p) by (rewrite LpN_eq;lia).
    exact (lin3zg_touch.touch_wakes (bres Iv) _ _ _ _ ltac:(destruct (bres_spec Iv);lia)
      (lin3zg_touch.frozen_wakes p (Nfz p) t P (frz_room0 p))).
  - rewrite word_cells by exact P. rewrite <- !Nat.add_assoc.
    apply Nat.add_le_mono_l. rewrite LpN_eq. lia.
Qed.
End lin3xu4_word.

Module lin3w58_desc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3s7_blk lin3e82_word lin3c1_entry lin3e51_blife lin3e51_wakef
 lin3e93_frz lin3e93_sweep lin3e136_gap lin3e136_frz lin3e98_frz0 lin3w58_life lin3e107_cons lin3e107_cfold.
Definition gapYn (q P1 e : nat) : Z := (Z.of_nat (6 * Lp P1) - 2 * Z.of_nat e - 18 - 2 * Z.of_nat q - cwx (S q))%Z.
Definition tbeh (q P1 e g : nat) (r : side) : side :=
  mk6 *> [S0]^^(3 * e + 20) *> fzB q ([S0]^^(Z.to_nat (gapYn q P1 e)) *> fbehind P1 g r).
Lemma Lp_mod4 q : 1 <= q -> exists a, Lp q = 4 * a + 1.
Proof. destruct q as [|q]; intro H; [lia|]. exists (Lp q). reflexivity. Qed.
Lemma cellsW_ub w : (N.to_nat (cellsW w) <= 3 * length w).
Proof.
  pose proof (rl_regP [] w eq_refl) as R. unfold regP in R. rewrite rl_enc in R. cbn [app length dsum hc] in R.
  rewrite lin3d14_kappa.dsum_app, length_app, lin3d14_kappa.dg_len' in R. cbn [dsum length] in R. pose proof (dsum_dg_le w). lia.
Qed.
Lemma cwx_ub q : (0 <= cwx q <= 3 * Z.of_nat q)%Z.
Proof. unfold cwx. pose proof (cellsW_ub (blk q (Lp q - 1))) as H. rewrite blk_len in H. lia. Qed.
(* The short life depends on the size of the gap, at either parity. *)
Definition bandR (q e : nat) : Prop :=
  polyL q + 12 * q <= 2 * e /\ (e + 12 <= 3 * Lp q \/ (3 * Lp q + 5 * q <= e /\ e + 11 <= 6 * Lp q)).
Theorem wake_refreezeR h q Iv W G P1 g : 2 <= q -> 1 <= P1 -> Rep (KE, [h], q, Iv) W G ->
  let L := lval [h] q Iv in let F := (-2 * Iv - 4 + 8 * p4 q)%Z in let I1 := (F - Z.of_nat (6 * Lp P1))%Z in
  (8 <= L)%Z -> (2 * L + Z.of_nat (polyL q) + 4 <= 8 * p4 q * (Z.of_nat h + 1))%Z ->
  polyL q + 12 * S q <= 6 * Lp P1 -> (Z.of_nat (polyL q + 12 * S q) <= F)%Z -> (0 <= gfrz (S q) I1)%Z ->
  forall l K n r, exists Zc,
    cfgK KE [h] W (ls l K) n ([S0]^^(N.to_nat G) *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB q ([S0]^^(Z.to_nat (gfrz (S q) I1)) *> fbehind P1 g r)) /\
    (Z.of_nat Zc = Z.of_nat (n + cl KE [h] W + N.to_nat G) + F - 4 * Z.of_nat q - 2)%Z.
Proof.
  intros Hq HP HR L F I1 HL HU HM HF HY l K n r.
  assert (Hh : h <= 1) by (destruct HR as (_ & _ & HH & _); cbn [hok] in HH; apply Nat.leb_le; exact HH).
  destruct (landingC KE [h] q Iv W G HR ltac:(unfold L in HL; lia)) as (X & HXne & LX & EX & EL & R). fold L in EL.
  unfold polyL in *. rewrite ?p4_eq in *.
  assert (B:bres Iv<=3) by (destruct (bres_spec Iv);lia).
  assert (M:lin3zg_touch.mE (bres Iv) q<=mf q).
  { destruct (bres Iv); [unfold lin3zg_touch.mE,mf;nia|apply Nat.le_refl]. }
  pose proof (lin3zg_touch.frozen_wakes P1 _ g HP (frz_room0 P1)) as Wake.
  pose proof (lin3zg_touch.touch_wakes (bres Iv) _ _ _ _ B Wake) as T.
  destruct (lin3zg_touch.touchE_hd (bres Iv) _ _ _ B T h X Hh
    ltac:(destruct (bres Iv) as [|[|b]]; cbn [lin3zg_touch.oE];lia)
    ltac:(rewrite LX;lia) ltac:(rewrite LX;lia))
    as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
  rewrite LX in *.
  assert (HR1 : Rep (KE, [], S q, I1) Z (N.of_nat (6 * Lp P1 - c))).
  { split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|]. unfold I1, F in *. rewrite ?p4_eq in *. lia. }
  destruct (R (ls l K) n (fzB P1 ([S0]^^(Nfz P1 + g) *> r))) as (n' & R' & Q').
  destruct (freeze_P KE (S q) I1 Z (N.of_nat (6 * Lp P1 - c)) ltac:(discriminate) ltac:(clear - Hq;lia) HR1
              ltac:(unfold I1; (clear - A5 F HF HM Hq M;lia)) ltac:(clear - A5 HM Hq M;lia) HY l K (3 * kk + n') (fbehind P1 g r)) as (Zc & RF & QF).
  assert (RC : forall l0 r0, cfgK KE [h] X l0 n' (([S0]^^(bres Iv) ++ fzBL P1 (Nfz P1 + g)) *> r0) -[tm]->*
                             cfgK KE [] Z l0 (3 * kk + n') (([S0]^^(6 * Lp P1 - c) ++ fbL P1 g) *> r0)).
  { intros l0 r0. rewrite !Str_app_assoc, <- fzB_L, <- fbehind_L. apply RL. }
  apply conserve_K in RC. rewrite !length_app, !len_p1, (word_cells P1 g HP) in RC.
  exists Zc. split.
  - eapply evstep_trans; [exact R'|]. eapply evstep_trans; [apply RL|].
    rewrite Nat2N.id in RF. replace (S q - 1) with q in RF by lia. apply progress_evstep. exact RF.
  - rewrite QF. cbn [kT tlen tc length]. unfold I1. cbn [tlen tc length kT] in *. change Sym with sym in *. clear - A5 F HM Hq Q' RC M;lia.
Qed.
Theorem small_life d q P1 e r1 g : d <= 4 -> 2 <= q -> q + 1 <= P1 -> bandR q e ->
  r1 + clO q (2 * Lp q - d) = e + 4 * q + (15 - 3 * d) ->
  forall l K r,
    cfgR (ls l K) 2 (enc (phiO q (2 * Lp q - d))) (tc tE *> [S0]^^r1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    CHr l K (repeat Tp (3 * e + (27 - 3 * d))) (fzB q ([S0]^^(Z.to_nat (gapYn q P1 e)) *> fbehind P1 g r)).
Proof.
  intros Hd Hq HP (B1 & B2) Hr l K r.
  pose proof (Lp_ge5 q ltac:(lia)) as H5.
  assert (HLP : 4 * Lp q + 1 <= Lp P1).
  { clear -HP. induction HP as [|P HP IH]; [replace (q + 1) with (S q) by lia; cbn [Lp]; lia|]. cbn [Lp]. lia. }
  pose proof (cwx_ub (S q)) as CX.
  assert (E0 : enc (phiO q (2 * Lp q - d)) = regP [0] (blk q (Lp q - d - 1))).
  { unfold phiO. replace (2 * Lp q - d =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp q - d <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp q - d - Lp q - 1) with (Lp q - d - 1) by lia. reflexivity. }
  assert (E1 : enc (phiO q (Lp q)) = regP [1] (blk q (Lp q - 1))).
  { unfold phiO. replace (Lp q =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    rewrite Nat.leb_refl. reflexivity. }
  pose proof (ew_blk q (Lp q - d - 1) ltac:(lia)) as W0. pose proof (ew_blk q (Lp q - 1) ltac:(lia)) as W1.
  pose proof (rl_regP [0] (blk q (Lp q - d - 1)) eq_refl) as C0. pose proof (rl_regP [1] (blk q (Lp q - 1)) eq_refl) as C1.
  rewrite blk_len in C0, C1. cbn [hc] in C0, C1.
  pose proof (cellsW_ub (blk q (Lp q - 1))) as U1. rewrite blk_len in U1.
  unfold clO in Hr. rewrite E0, C0 in Hr.
  set (w0 := blk q (Lp q - d - 1)) in *. set (w1 := blk q (Lp q - 1)) in *.
  set (Iv := (3 * Z.of_nat (Lp q) - 7 - Z.of_nat e)%Z).
  assert (P4 : (p4 (S q) = 3 * Z.of_nat (Lp q) + 1)%Z) by apply p4_Lp.
  assert (P4' : (p4 (S q) = 4 * p4 q)%Z) by (rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r; lia).
  (* The value after the blank is a multiple of four. In either
     branch it is at least 5, hence at least 8. *)
  destruct (bres_spec Iv) as (z & D4 & HB).
  assert (EY : gfrz (S q) (-2 * Iv - 4 + 8 * p4 q - Z.of_nat (6 * Lp P1)) = gapYn q P1 e) by (unfold gfrz, gapYn, Iv; lia).
  destruct B2 as [B2|[B2 B2']].
  -
    assert (HR : Rep (KE, [0], q, Iv) w0 (N.of_nat r1)).
    { split; [intro E; apply (f_equal (@length ps)) in E; unfold w0 in E; rewrite blk_len in E; cbn in E; lia|].
      split; [apply blk_len|]. split; [reflexivity|]. unfold Eh, Iv. cbn [hv]. lia. }
    destruct (wake_refreezeR 0 q Iv w0 (N.of_nat r1) P1 g Hq ltac:(clear - Hd H5 HP Hq U1 w1;lia) HR ltac:(unfold lval; cbn [hv]; (clear - Hd B2 D4 H5 HB Iv;lia)) ltac:(unfold lval; cbn [hv]; (clear - Hd B1 H5 HB Iv P4 P4' U1 w1;lia))
                ltac:(clear - Hd B1 B2 C0 D4 H5 HLP Hr Iv w0;lia) ltac:(unfold Iv; (clear - Hd B1 H5 P4 P4';lia)) ltac:(cbv zeta; rewrite EY; unfold gapYn; (clear - Hd B1 B2 C0 CX D4 H5 HLP Hr Iv w0;lia)) l K 2 r) as (Zc & R & QZ).
    cbv zeta in R. rewrite EY in R. rewrite Nat2N.id in R, QZ.
    rewrite (cl_P KE [0] w0 ltac:(discriminate) eq_refl) in QZ. unfold w0 in QZ at 1. rewrite blk_len in QZ. cbn [hc kT tlen tc length] in QZ.
    assert (EZ : Zc = 3 * e + (27 - 3 * d)) by (unfold Iv in QZ; lia). subst Zc.
    rewrite cfgK_P in R by discriminate. rewrite <- E0 in R. exact R.
  -
    set (F := FO q tE). assert (HF : famOK F) by (left; reflexivity).
    pose proof (usedF_eq F (2 * Lp q - d) (Lp q - d) HF ltac:(cbn [maxS F]; lia) ltac:(lia)) as U.
    replace (2 * Lp q - d - (Lp q - d)) with (Lp q) in U by lia.
    unfold cellsF, encF in U. cbn [F phiF fst snd tlen tc length] in U. rewrite E0, E1, C0, C1 in U.
    set (u := usedF F (2 * Lp q - d) (Lp q - d)) in *.
    assert (HR : Rep (KE, [1], q, Iv) w1 (N.of_nat (r1 - u))).
    { split; [intro E; apply (f_equal (@length ps)) in E; unfold w1 in E; rewrite blk_len in E; cbn in E; lia|].
      split; [apply blk_len|]. split; [reflexivity|]. unfold Eh, Iv. replace (length w1) with q by (symmetry; apply blk_len). rewrite <- p4_eq, P4. cbn [hv]. lia. }
    destruct (phi_jump F (2 * Lp q - d) (Lp q - d) (r1 - u) (ls l K) 2 (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) HF ltac:(cbn [maxS F]; (clear - Hd B2 B2' D4 H5 Hq Iv;lia)) ltac:(clear - Hd B2 B2' D4 H5 Hq Iv;lia))
      as (t & _ & RJ).
    replace (2 * Lp q - d - (Lp q - d)) with (Lp q) in RJ by (clear - Hd B2 B2' D4 H5 Hq Iv P4 P4';lia). cbn [F phiF fst snd] in RJ. fold u in RJ.
    replace (u + (r1 - u)) with r1 in RJ by lia. rewrite E1 in RJ.
    destruct (wake_refreezeR 1 q Iv w1 (N.of_nat (r1 - u)) P1 g Hq ltac:(clear - Hd H5 HP Hq;lia) HR ltac:(unfold lval; cbn [hv]; (clear - Hd B2' D4 H5 HB Iv P4 P4';lia)) ltac:(unfold lval; cbn [hv]; (clear - Hd B1 H5 HB Hq Iv P4 P4' U1 w1;lia))
                ltac:(clear - Hd B1 B2' C0 D4 H5 HLP Hr Iv U U1 u w0 w1;lia) ltac:(unfold Iv; (clear - Hd B1 H5 P4 P4';lia)) ltac:(cbv zeta; rewrite EY; unfold gapYn; (clear - Hd B1 B2 B2' CX D4 H5 HLP Hr Iv w0;lia)) l K (3 * (Lp q - d) + 2) r) as (Zc & R & QZ).
    cbv zeta in R. rewrite EY in R. rewrite Nat2N.id in R, QZ.
    rewrite (cl_P KE [1] w1 ltac:(discriminate) eq_refl) in QZ. unfold w1 in QZ at 1. rewrite blk_len in QZ. cbn [hc kT tlen tc length] in QZ.
    assert (EZ : Zc = 3 * e + (27 - 3 * d)) by (unfold Iv in QZ; lia). subst Zc.
    rewrite cfgK_P in R by discriminate.
    eapply evstep_trans; [exact (without_counter _ _ _ _ RJ)|exact R].
Qed.
End lin3w58_desc.

Module lin3xs8_lad.
(* the descent of the wake with too little room, small register at any level q; i = number of levels finished above it (i = 0 is lin3w58_desc). *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3s7_blk lin3e82_word lin3c1_entry lin3e51_blife lin3e51_wake
 lin3e51_wakef lin3e51_vb lin3e93_frz lin3e93_sweep lin3s3_fdesc lin3e98_frz0 lin3w58_life lin3w58_desc.
Section Ladder.
Variables (q P1 e g : nat).
Hypothesis Hq : 2 <= q.
Hypothesis HE : bandR q e.
(* d counts extra rounds already taken on the first rung of this descent. *)
Fixpoint lwt (i d : nat) : list rt :=
  match i with
  | O => repeat Tp (3 * e + 20 - 3 * d)
  | S j => repeat Tp (6 * Lp (q + S j) - 1 - 3 * d) ++ T1 :: T0 :: lwt j 0
  end.
Definition lend (r : side) : side := fzB q ([S0]^^(Z.to_nat (gapYn q P1 e)) *> fbehind P1 g r).
Fixpoint lbody (i : nat) (r : side) : side := match i with O => [S0]^^(3 * e + 20) *> lend r | S j => [S0]^^(6 * Lp (q + S j)) *> mk6 *> lbody j r end.
Definition lbeh (i : nat) (r : side) : side := mk6 *> lbody i r.
Definition E (i : nat) : nat := e + 8 * Lp (q + i) - 8 * Lp q.
Lemma grow_i i : 8 * Lp q + 5 * i <= 8 * Lp (q + i).
Proof. induction i as [|i IH]; [replace (q + 0) with q by lia; lia|]. replace (q + S i) with (S (q + i)) by lia. cbn [Lp]. lia. Qed.
Lemma room_e i : 9 * (q + i) + 13 <= E i + 4 * (q + i) + 6.
Proof.
  destruct HE as (B1 & _). unfold polyL in B1. assert (5 * q + 8 <= mf q) by (unfold mf; nia). pose proof (grow_i i). unfold E. lia.
Qed.
Lemma walk2 m W : walk [2; S (S (S m))] (Tp :: W) = Some (repeat Tp (S m) ++ T1 :: T0 :: W).
Proof. cbn. reflexivity. Qed.
Lemma deep_life i : forall d r1, d <= 1 -> q + 1 <= P1 ->
  r1 + clO (q + i) (2 * Lp (q + i) - (2 + d)) = E i + 4 * (q + i) + (9 - 3 * d) ->
  forall l K r,
    cfgR (ls l K) 2 (enc (phiO (q + i) (2 * Lp (q + i) - (2 + d)))) (tc tE *> [S0]^^r1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    CHr l K (Tp :: lwt i d) (lend r).
Proof.
  induction i as [|i IH]; intros d r1 Hd HP Hr l K r.
  - rewrite Nat.add_0_r in *. unfold E in Hr. rewrite Nat.add_0_r in Hr.
    pose proof (small_life (2 + d) q P1 e r1 g ltac:(lia) Hq HP HE ltac:(lia) l K r) as R.
    replace (3 * e + (27 - 3 * (2 + d))) with (S (3 * e + 20 - 3 * d)) in R by lia. exact R.
  - set (Q := q + i) in *. replace (q + S i) with (S Q) in * by (unfold Q; lia).
    pose proof (Lp_ge5 (S Q) ltac:(lia)) as HL. pose proof (Lp_ge5 Q ltac:(unfold Q; lia)) as HL1.
    destruct (conjO Q (2 * Lp Q - 1) tE (or_introl eq_refl) ltac:(lia)) as [c1 Hc1].
    replace (2 * Lp Q - 1 - 1) with (2 * Lp Q - 2) in Hc1 by lia.
    assert (Hc1' : roundT (enc (phiO (S Q - 1) (2 * Lp (S Q - 1) - 1))) tE = Some (enc (phiO (S Q - 1) (2 * Lp (S Q - 1) - 2)), tE, c1))
      by (replace (S Q - 1) with Q by lia; exact Hc1).
    pose proof (level_cost_s (S Q) (2 * Lp (S Q) - (2 + d)) c1 ltac:(unfold Q; lia) ltac:(lia) Hc1') as LC. replace (S Q - 1) with Q in LC by lia.
    pose proof (clO_le Q (2 * Lp Q - 2)) as BD. pose proof (room_e i) as RE. fold Q in RE.
    assert (EE : E (S i) = E i + 6 * Lp (S Q) + 2).
    { unfold E. replace (q + S i) with (S Q) by (unfold Q; lia). fold Q. pose proof (grow_i i) as G1. fold Q in G1. cbn [Lp]. lia. }
    set (b := usedF (FO (S Q) tE) (2 * Lp (S Q) - (2 + d)) (2 * Lp (S Q) - (2 + d)) + usedEnd (FO (S Q) tE) + c1) in *.
    assert (Hb : b <= r1) by lia.
    destruct (fstep (S Q) tE (2 * Lp (S Q) - (2 + d)) 2 r1 (ls l K) (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) _ _ c1
              (or_introl eq_refl) ltac:(unfold Q; lia) ltac:(lia) Hc1' ltac:(fold b; exact Hb)) as (_ & _ & R1).
    fold b in R1. replace (S Q - 1) with Q in R1 by lia.
    eapply evstep_trans; [exact R1|].
    eapply evstep_trans; [exact (IH 0 (r1 - b) ltac:(lia) HP ltac:(change (2 + 0) with 2; lia) (ls l K) _ r)|].
    replace (6 + 3 * (2 * Lp (S Q) - (2 + d)) + 2) with (S (S (S (6 * Lp (S Q) - 1 - 3 * d)))) by lia.
    eapply evstep_trans; [exact (walk_soundr _ _ _ (ls l K) _ (walk2 _ _) (ex_intro _ _ (or_intror eq_refl)))|].
    replace (repeat Tp (S (6 * Lp (S Q) - 1 - 3 * d)) ++ T1 :: T0 :: lwt i 0) with (Tp :: lwt (S i) d).
    + unfold CHr. cbn [ls]. apply evstep_refl.
    + cbn [lwt]. replace (q + S i) with (S Q) by (unfold Q; lia). reflexivity.
Qed.
End Ladder.
End lin3xs8_lad.

Module lin3xs8_ladfold.
(* The short word has top level z and requires need cells. If the
   descent reaches w, the available room there is g + 8 Lp(w) - need. *)
Import Individual62 lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry lin3e51_wakef lin3e82_word lin3e98_frz0 lin3e107_cfold lin3e136_frz
 lin3v07_zero lin3w58_desc lin3xs8_lad.
Definition onRung z w (g need:N) : Prop :=
  let e := (g+8*LpN w-need)%N in
  2<=w<=z /\ bandR w (N.to_nat e) /\ (g+8*LpN w=e+need)%N.

Definition ladO (p : nat) (g1 g2 : N) (r : side) : side := fzB p ([S0]^^(N.to_nat g1) *> fzB (p + 1) ([S0]^^(N.to_nat g2) *> r)).
Definition ladL (p : nat) (g1 g2 : N) : nat := length (fzBL p (N.to_nat g1)) + length (fzBL (p + 1) (N.to_nat g2)).
Lemma cwx_fzcl q : 1 <= q -> (cwx (S q) = Z.of_nat (rl (Tp :: T1 :: fzr q)) - 6 * Z.of_nat q - 10)%Z.
Proof.
  intro Hq. pose proof (Lp_ge5 q Hq) as H5. rewrite fzr_eq.
  assert (E0 : enc (phiO q (2 * Lp q - 1)) = regP [0] (blk q (Lp q - 2))).
  { unfold phiO. replace (2 * Lp q - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp q - 1 <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp q - 1 - Lp q - 1) with (Lp q - 2) by lia. reflexivity. }
  rewrite E0. pose proof (rl_regP [0] (blk q (Lp q - 2)) eq_refl) as C0. rewrite blk_len in C0. cbn [hc] in C0. rewrite C0.
  unfold cwx. cbn [blk Lp].
  replace (4 * Lp q + 1 - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (4 * Lp q + 1 - 1 <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (4 * Lp q + 1 - 1 <=? 2 * Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (4 * Lp q + 1 - 1 =? 2 * Lp q + 1) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (4 * Lp q + 1 - 1 <=? 3 * Lp q + 1) with false by (symmetry; apply Nat.leb_gt; lia).
  match goal with |- context [blk q ?x] => replace x with (Lp q - 2) by lia end.
  cbn [lin3s7_blk.cellsW]. change (lin3s7_blk.ccl pA) with 1%N. lia.
Qed.
Lemma rung_Y p w e : 2 <= w <= p -> bandR w (N.to_nat e) ->
  Z.to_nat (gapYn w (p + 1) (N.to_nat e)) = N.to_nat (bnE w + (6 * LpN (p + 1) - 8 * LpN w - 2 * e - 20)).
Proof.
  intros [Hw Hp] (B1 & B2). pose proof (grow_i w Hw (p-w)) as L1. replace (w + (p - w)) with p in * by lia.
  pose proof (cwx_fzcl w ltac:(lia)) as C. pose proof (frz_room0 w) as R.
  assert (EL : Lp (p + 1) = 4 * Lp p + 1) by (replace (p + 1) with (S p) by lia; reflexivity).
  pose proof (Lp_ge5 w ltac:(lia)) as H5.
  pose proof (LpN_eq (p + 1)) as E1. pose proof (LpN_eq w) as E2.
  unfold gapYn, bnE. clear - B2 L1 C R EL E1 E2;lia.
Qed.
End lin3xs8_ladfold.

Module lin3xs8_ladder.
Import lin3b1_jump.
Local Notation BQ := lin3e111_marg.BQ.
Lemma LpN_S w : (Z.of_N (LpN (S w))=4*Z.of_N (LpN w)+1)%Z.
Proof. rewrite !LpN_eq. cbn [lin3k_phi.Lp]. lia. Qed.
(* The right endpoint of one rung is the left endpoint of the next,
   since 2 Lp(w+1) = 8 Lp(w) + 2. Use a strict left endpoint. *)
Lemma rung_interval (d:Z) w0 k :
  (2*Z.of_N (LpN w0)<d)%Z -> (d<=8*Z.of_N (LpN (w0+k))+2)%Z ->
  exists w, w0<=w<=w0+k /\ (2*Z.of_N (LpN w)<d<=8*Z.of_N (LpN w)+2)%Z.
Proof.
  intro Lo. induction k as [|k IH]; intro Up.
  - exists w0. rewrite Nat.add_0_r in Up |- *. lia.
  - destruct (Z_le_gt_dec d (8*Z.of_N (LpN (w0+k))+2)) as [A|A].
    + destruct (IH A) as (w & W & D). exists w. split;[lia|exact D].
    + exists (w0+S k). replace (w0+S k) with (S (w0+k)) in * by lia.
      rewrite LpN_S in Up |- *. lia.
Qed.
Lemma pick (S0 d : Z) w0 : (0<=S0)%Z -> (2*Z.of_N (LpN w0)+S0<d)%Z ->
 (forall w,w0<=w -> (S0+3<=Z.abs (d-2*Z.of_N (LpN w)))%Z) -> forall k, (d<=8*Z.of_N (LpN (w0+k))-S0)%Z ->
 exists w,w0<=w<=w0+k /\ (2*Z.of_N (LpN w)+S0<d<=8*Z.of_N (LpN w)-S0)%Z.
Proof.
 intros SS Lo Ed k Up.
 destruct (rung_interval d w0 k ltac:(lia) ltac:(lia)) as (w & W & I).
 pose proof (Ed w ltac:(lia)) as E. pose proof (Ed (S w) ltac:(lia)) as N.
 rewrite LpN_S in N. exists w. lia.
Qed.
Lemma poly_BQ w : (Z.of_nat (lin3w58_life.polyL w)+12*Z.of_nat w+13<=BQ w)%Z.
Proof.
Local Transparent lin3e111_marg.BQ.
unfold lin3w58_life.polyL,lin3e111_marg.BQ. cbv zeta. pose proof (lin3e93_sweep.mf_Z w) as Em. lin3e111_marg.polys w. lia. Qed.
Local Opaque lin3e111_marg.BQ.
End lin3xs8_ladder.

Module lin3w59_bridge.
Import lin3b1_jump.
Lemma bnE_bneed p g : lin3e51_wakef.bchk p g=true -> lin3v07_zero.bnE p=lin3e51_wakef.bneed p.
Proof.
 intro B. unfold lin3e51_wakef.bchk in B. apply andb_true_iff in B as [B _]. apply andb_true_iff in B as [_ F].
 apply Nat.eqb_eq in F. rewrite lin3e51_wakef.fzcl_eq in F.
 pose proof (lin3e98_frz0.frz_room0 p) as R.
 unfold lin3v07_zero.bnE,lin3e51_wakef.bneed. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia.
Qed.
End lin3w59_bridge.

Module lin3xw2_tail.
(* After the first blank both ladders have the same three parts,
   markers, one frozen word at any residue, and the older train. *)
Import Individual62 lin3r_rules lin3d25_train lin3e17_val lin3e51_wakef lin3e93_frz lin3e93_sweep lin3e107_cfold lin3f79_base lin3v07_zero.
Definition vtl (a : sst) (ms : list N) w Y P g : option sst :=
  match vtrain a ms with None => None | Some b =>
  match frozenE b w Y with None => None | Some u =>
  match vtrain u (dtsN P) with None => None | Some v => vend v false g end end end.

Definition tailO (ms : list N) (w : nat) (Y : N) (P : nat) (g : N) (r : side) : side :=
  trainR (List.map N.to_nat ms) (fzB w ([S0]^^(N.to_nat Y) *> fbehind P (N.to_nat g) r)).
Definition tailC (ms : list N) (w : nat) (Y : N) (P : nat) (g : N) : nat :=
  tlenN ms + length (fzBL w (N.to_nat Y)) + length (fbL P (N.to_nat g)).

Theorem vtl_okL a ms w Y P g t : vtl a ms w Y P g = Some t -> StepOKL a (tailO ms w Y P g) (tailC ms w Y P g) t.
Proof.
  unfold vtl. intro H.
  destruct (vtrain a ms) as [b|] eqn:E1; [|discriminate].
  destruct (frozenE b w Y) as [u|] eqn:E2; [|discriminate].
  destruct (vtrain u (dtsN P)) as [v|] eqn:E3; [|discriminate].
  pose proof (fbL_okL P g u v t E3 H) as S. rewrite dts_dtsN in S.
  unfold tailC. rewrite <- Nat.add_assoc.
  exact (StepOKL_trans _ _ _ _ _ _ _ (vtrainC_okL ms a b E1)
    (StepOKL_trans _ _ _ _ _ _ _ (lin3xu4_word.frozen_ok b w Y u E2) S)).
Qed.
End lin3xw2_tail.

Module lin3xw2_touch.
(* A register on KE at residue 0 in front of any object that it touches once (hypothesis touch): the generic contact hypothesis.
   touchL: the object `short frozen word fzB p, too little room g1, older word` is such an object at every rung of the ladder: the small register that
   wakes finishes i levels, dies at level q = p - i and refreezes there. *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3e82_word lin3e88_dec lin3e51_blife lin3e51_vb lin3e51_wake
 lin3e51_wakef lin3e54_wake0 lin3e90_dig lin3e98_frz0 lin3w58_desc lin3xs8_lad lin3zg_core lin3zg_touch.
Section Touch.
Variables (obj beh : side -> side) (N : nat).
Hypothesis TOUCH : forall D K l n r, sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc tE *> obj r) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K ++ [0])) ([S0]^^N *> beh r).
Lemma touch_0 : Touches tE tE (aftE 0) obj beh N.
Proof. intros D K l n r _ H. pose proof (TOUCH D (0 :: K) l n r H) as Q. cbn [rev] in Q. rewrite <- app_assoc in Q. exact Q. Qed.
End Touch.
(* the ladder: the first blank and what stands behind it *)
Definition lfst (q e i : nat) : nat := match i with O => 3 * e + 20 | S _ => 6 * Lp (q + i) end.
Definition lnxt (q P1 e g i : nat) (r : side) : side := match i with O => lend q P1 e g r | S j => lbeh q P1 e g j r end.
Lemma lbody_eq q P1 e g i r : lbody q P1 e g i r = [S0]^^(lfst q e i) *> lnxt q P1 e g i r.
Proof. destruct i; reflexivity. Qed.
Section Rung.
Variables (q P1 e g i : nat) (Y : list rt).
Hypothesis Hq : 2 <= q.
Hypothesis HE : bandR q e.
Hypothesis HP : q + 1 <= P1.
Lemma rs_lwt j d r : d <= 1 ->
  rs (lwt q e j d) (lend q P1 e g r) = [S0]^^(lfst q e j - 3 * d) *> lnxt q P1 e g j r.
Proof.
  revert d. induction j as [|j IH]; intros d Hd; cbn [lwt lfst lnxt].
  - rewrite <- (app_nil_r (repeat Tp (3 * e + 20 - 3 * d))), rs_repP. reflexivity.
  - rewrite rs_repP. cbn [rs]. rewrite (IH 0 ltac:(lia)), Nat.sub_0_r, <- lbody_eq. cbn [rc].
    change ([S0; S1; S1; S1] *> [S1; S1; S1] *> ?x) with (S0 >> mk6 *> x). rewrite zeros_S.
    pose proof (Lp_ge (q + S j)). replace (S (6 * Lp (q + S j) - 1 - 3 * d)) with (6 * Lp (q + S j) - 3 * d) by lia. reflexivity.
Qed.
Local Notation Q := (q + i).
Lemma ladder_walk d g1 : d <= 1 ->
  Tp :: T1 :: Y = enc (phiO Q (2 * Lp Q - (1 + d))) ->
  g1 + rl (Tp :: T1 :: Y) = E q e i + 4 * Q + (12 - 3 * d) ->
  forall K l m r,
    CBr (base (ls (base l m) (stkL K)) 2) [3] Y ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    cfgR l m (enc (2 :: rev K)) ([S0]^^(lfst q e i - 3 * d) *> lnxt q P1 e g i r).
Proof.
  intros Hd EY Hg1 K l m r. pose proof (Lp_ge5 Q ltac:(lia)) as HL.
  destruct (conjO Q (2 * Lp Q - (1 + d)) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp Q - (1 + d) - 1) with (2 * Lp Q - (2 + d)) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. cbn [tlen tc length] in C1. rewrite <- EY in C1, Hc.
  pose proof (clO_le Q (2 * Lp Q - (2 + d))) as BD. unfold clO in BD.
  pose proof (room_e q e Hq HE i) as PB.
  set (r1 := g1 - c). assert (EN : g1 = c + r1) by (unfold r1; lia).
  rewrite EN, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (stkL K)) 2) Y tE _ tE c _ Hc)|].
  eapply evstep_trans; [exact (deep_life q P1 e g Hq HE i d r1 Hd HP ltac:(unfold clO, r1; lia) (base l m) (stkL K) r)|].
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ (walk_stkL K (Tp :: lwt q e i d) eq_refl) (ex_intro _ _ (or_intror eq_refl)))|].
  unfold cfgR, CHr. cbn [tl0]. rewrite rs_app, rs_lwt by assumption. apply evstep_refl.
Qed.
Lemma touchL : Tp :: T1 :: Y = enc (phiO Q (2 * Lp Q - 1)) ->
  forall g1, g1 + rl (Tp :: T1 :: Y) = E q e i + 4 * Q + 12 ->
  forall D K l n r, sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc tE *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K ++ [0])) ([S0]^^(lfst q e i) *> lnxt q P1 e g i r).
Proof.
  intros EY g1 HG D K l n r HS. apply (touch_walk _ _ _ _ _ _ HS).
  eapply evstep_trans; [apply contact7z|].
  pose proof (ladder_walk 0 g1 ltac:(lia) EY HG (0 :: K) l (3 + n) r) as R. rewrite Nat.sub_0_r in R. exact R.
Qed.
Lemma touchK : Tp :: T1 :: Y = enc (phiO Q (2 * Lp Q - 2)) ->
  forall g1, g1 + rl (Tp :: T1 :: Y) = E q e i + 4 * Q + 9 ->
  forall D K l n r, sweepE [3] (enc D) = End (stkL (0 :: K)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K)) ([S0]^^(lfst q e i - 3) *> lnxt q P1 e g i r).
Proof.
  intros EY g1 HG D K l n r HS. apply (touch_walk _ _ _ _ _ _ HS).
  eapply evstep_trans; [exact (wake1_r (base l (3 + n)) (stkL K) Y _)|].
  exact (ladder_walk 1 g1 ltac:(lia) EY HG K l (3 + n) r).
Qed.
End Rung.
End lin3xw2_touch.
