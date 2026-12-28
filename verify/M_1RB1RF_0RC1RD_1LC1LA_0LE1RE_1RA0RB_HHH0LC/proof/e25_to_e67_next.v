(* 13 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds c4_to_e30_gen c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand
 d20_to_d32_climb d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e0_to_e0_fastphi e15_to_e17_bval e19_to_e29_pass e1b_to_e1b_sim8 e22_aend_to_aend
 e22_to_e57_ev e29_to_e55_aoff e31_cert_to_cert e4_to_s17_fast e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e29_first.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d25_train lin3d28_dd lin3d31_child lin3r13_psi lin3s7_blk
 lin3r20_round lin3r20_jumpc lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ddj lin3e29_stop lin3e29_pass.
Local Open Scope N_scope.
Definition EvES (p : nat) (T0 : Z) : Z := ((65536 * 16 ^ Z.of_nat p - 1920 * 4 ^ Z.of_nat p * T0 - 76) / 15)%Z.
Theorem e29_stop_pass p (T0 : Z) w G (n : nat) g l c V Yr R : (1 <= p)%nat -> okG w -> length w = S p ->
  StopOut p T0 w G n g l (D7 (T1 :: V) (tc tE *> [S0]^^c *> R)) ->
  let Y := (EvES p T0 - (Z.of_N g - 4))%Z in
  (0 <= Y)%Z -> Z.to_N Y mod 4 = 0 -> Z.to_N Y < 4 ^ N.of_nat (S (2 * p + 5)) -> okW (lowW (Z.to_N Y) (2 * p + 5)) ->
  5 <= g -> dsweep (T1 :: V) tE = Some (Yr, tE, c) ->
  let wJ := lowW (Z.to_N Y) (2 * p + 5) in
  exists s K' cnt, stk (dg wJ) = s :: K' /\
    (Z.of_nat cnt + Z.of_N (cellsW wJ) =
     Z.of_nat n + Z.of_N (cellsW w) + Z.of_N G + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + Z.of_N g + 10)%Z /\
    cfgR l n (reg true w)
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN (S p)))
         (Dd *> [S0]^^(N.to_nat g) *> D7 (T1 :: V) (tc tE *> [S0]^^c *> R)))
      -[tm]->+
    cfgR (ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3%nat]) ++ [O; cnt])) 2 Yr (tc tE *> R).
Proof.
  intros Hp Hw Lw (u & nE & Hu & Lu & HE & EZ & EQ & R1) Y HY0 HY4 HYlt HYok Hg Hd wJ.
  pose proof (stop_value p T0 u Hp Hu Lu EZ) as EV.
  assert (EE : Ev (wEof false u) = EvES p T0).
  { unfold EvES. apply Z.div_unique_exact; [lia|]. rewrite <- EV. reflexivity. }
  assert (LE : length (wEof false u) = (2 * p + 5)%nat) by (rewrite wE_length, Lu; lia).
  set (rho := idx (wEof false u)) in *.
  destruct (okG_blk _ HE) as (_ & Hlt & _). rewrite LE in Hlt. fold rho in Hlt.
  pose proof (psiE_G (2 * p + 5) _ HE LE) as EP. fold rho in EP. rewrite EE in EP.
  assert (EY : (Z.of_N (Z.to_N Y) = psi (FE (2 * p + 5) tE) rho - Z.of_N (g - 4) + (4 * Z.of_nat (2 * p + 5) + 8))%Z).
  { rewrite Z2N.id by exact HY0. rewrite EP. unfold Y. clear - Hg;lia. }
  destruct (pass_numE (2 * p + 5) rho (g - 4) (Z.to_N Y) l (N.to_nat nE) c V Yr R ltac:(clear - Hg Hp;lia) ltac:(clear - Hg Hlt Hp rho;lia) ltac:(clear - EE EP EV EY HY4 Hg Hp Lw Y rho;lia)
              EY HY4 HYlt HYok Hd) as (Hle & s & K' & Es & R2).
  fold wJ in Hle, Es, R2.
  exists s, K', (3 + (3 * N.to_nat (rho - valW wJ) + N.to_nat nE))%nat.
  split; [exact Es|]. split.
  - pose proof (idx3 _ (okG_fex _ HE)) as I3. rewrite LE in I3. fold rho in I3. rewrite EE in I3.
    pose proof (NF_lowW (Z.to_N Y) (2 * p + 5)) as HnJ. fold wJ in HnJ.
    pose proof (okW_okG _ HYok) as HGJ. fold wJ in HGJ.
    pose proof (idx3 _ (okG_fex _ HGJ)) as I3J. unfold idx in I3J. rewrite (fex_NF _ HnJ), N.sub_0_r in I3J.
    assert (LJ : length wJ = (2 * p + 5)%nat) by apply lowW_length. rewrite LJ in I3J.
    assert (EvJ : Ev wJ = Y).
    { rewrite (Ev_NF _ HnJ). pose proof (Tv_lowW (Z.to_N Y) (2 * p + 5)) as E. fold wJ in E.
      rewrite HY4, (N.mod_small _ _ HYlt) in E. clear - E EP EY Hg Y rho wJ;lia. }
    rewrite EvJ in I3J. unfold Y in I3J. clear - I3 I3J EQ Hle Hg. lia.
  - eapply progress_trans; [exact R1|]. exact R2.
Qed.
Theorem e29_stop_ovf p (T0 : Z) w G (n : nat) g l K rr : (1 <= p)%nat -> okG w -> length w = S p ->
  StopOut p T0 w G n g (ls l K) rr ->
  let PE := (2 * p + 5)%nat in
  let life := (EvES p T0 + 2 * Z.of_nat PE + Z.of_N (gB PE 0))%Z in
  let a := (EvES p T0 + 2 * Z.of_nat PE + Z.of_nat n + Z.of_N (cellsW w) + Z.of_N G
            + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + 16)%Z in
  (life + Z.of_nat (lin3m2_ahalf.cOv PE) + 4 <= Z.of_N g)%Z ->
  exists rho nE,
    (5 + 3 * Z.of_nat rho + Z.of_nat nE = a)%Z /\
    cfgR (ls l K) n (reg true w)
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN (S p))) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + nE))))
      (lin3m2_ahalf.WOv PE *> [S0]^^(Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (lin3m2_ahalf.cOv PE))) *> rr).
Proof.
  intros Hp Hw Lw (u & nE & Hu & Lu & HE & EZ & EQ & R1) PE life a Hroom.
  pose proof (stop_value p T0 u Hp Hu Lu EZ) as EV.
  assert (EE : Ev (wEof false u) = EvES p T0).
  { unfold EvES. apply Z.div_unique_exact; [lia|]. rewrite <- EV. reflexivity. }
  assert (LE : length (wEof false u) = PE) by (unfold PE; rewrite wE_length, Lu; lia).
  set (rho := idx (wEof false u)) in *.
  destruct (okG_blk _ HE) as (_ & Hlt & Hb). rewrite LE in Hlt, Hb. fold rho in Hlt, Hb.
  pose proof (idx3 _ (okG_fex _ HE)) as I3. rewrite LE in I3. fold rho in I3. rewrite EE in I3.
  pose proof (lin3e22_aend.psiE_life PE rho Hlt) as V3. rewrite Hb, EE in V3.
  exists (N.to_nat rho), (N.to_nat nE).
  split; [unfold a; clear - I3 EQ; lia|].
  eapply progress_trans; [exact R1|]. fold PE.
  rewrite <- Z_N_nat. refine (lin3m2_ahalf.ovf_N PE rho l K (N.to_nat nE) _ _ rr Hlt _). unfold life in *. clear - V3 Hroom. lia.
Qed.
End lin3e29_first.

Module lin3e29_chain.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_train lin3d28_dd lin3d31_child lin3s7_blk lin3e17_abs
 lin3e17_val lin3e19_can lin3e19_cert lin3e13_turn lin3e21_chk lin3m2_ahalf lin3e22_fam lin3e22_chk lin3e22_stop lin3e23_body lin3e23_seq lin3e25_stop
 lin3e29_stop lin3e29_first lin3r14_win.
Local Open Scope N_scope.
Definition TsZ (p : nat) (K : lev) (G : N) : Z := (EvF K + 4 ^ Z.of_nat (S (S p)) - Z.of_N G)%Z.
Definition stopB (p k0 jw1 jw : nat) (K : lev) (G g : N) : bool :=
  let T := TsZ p K G in
  let y := Z.to_N T in
  Nat.leb 2 k0 && Nat.leb k0 jw && Nat.leb (2 * k0 + jw) p && Nat.leb k0 jw1 && Nat.leb jw1 p && (4 * N.of_nat (S (S p) + p) + 7 <=? p4 k0) &&
  (0 <=? T)%Z && (8 * p4 (S p) <=? 15 * y) && (y mod 4 =? 0) && (y + 2 <? 4 * p4 (S p)) &&
  winOK y jw1 && winOK (4 * y + 8) jw && (1 <=? G) && (4100 <=? g).
Lemma p4_Z a : Z.of_N (p4 a) = (4 ^ Z.of_nat a)%Z.
Proof. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. Qed.
Theorem stopB_ok p k0 jw1 jw K G g : stopB p k0 jw1 jw K G g = true -> kOK p K = true -> forall n l rr,
  StopOut p (TsZ p K G + 2) (wFresh (S p)) G n g l rr.
Proof.
  intros H HK n l rr. unfold stopB, winOK in H. rewrite !andb_assoc in H. cbv zeta in H.
  repeat (apply andb_prop in H as [H ?]).
  repeat match goal with
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : N.ltb _ _ = true |- _ => apply N.ltb_lt in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : negb _ = true |- _ => apply negb_true_iff in H; apply N.eqb_neq in H
  | H : okb _ = true |- _ => apply okb_ok in H
  end.
  destruct (kOK_ok p K HK) as (EE & _ & _).
  destruct (fresh_reg (S p) ltac:((clear; lia))) as (_ & Hw & Lw & Hi1).
  set (T := TsZ p K G) in *. set (y := Z.to_N T) in *.
  assert (ET : Z.of_N y = T) by (unfold y; apply Z2N.id; assumption).
  rewrite <- ET.
  apply (e29_stop_r0 p k0 jw) with (jw1 := jw1); try assumption.
  rewrite ET. unfold T, TsZ. rewrite EE, p4_Z. reflexivity.
Qed.
Definition YsZ (p : nat) (K : lev) (G g : N) : Z := (EvES p (TsZ p K G + 2) - (Z.of_N g - 4))%Z.
Definition passB1 (p j : nat) (K : lev) (G g : N) : bool :=
  let Y := YsZ p K G g in
  (0 <=? Y)%Z && (Z.to_N Y mod 4 =? 0) && (Z.to_N Y <? p4 (S (2 * p + 5))) &&
  Nat.leb 1 j && Nat.leb j (2 * p + 5) && negb ((Z.to_N Y / p4 j) mod 4 =? 3) && okb (lowW (Z.to_N Y) j) &&
  (4 * N.of_nat (2 * p + 5) + 7 <=? p4 j) && (5 <=? g).
Definition wJs (p : nat) (K : lev) (G g : N) : list ps := lowW (Z.to_N (YsZ p K G g)) (2 * p + 5).
Definition cntZ (p : nat) (K : lev) (G g : N) : Z :=
  (2 + Z.of_N (cellsW (wFresh (S p))) + Z.of_N G + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + Z.of_N g + 10
   - Z.of_N (cellsW (wJs p K G g)))%Z.
Definition firstToks (p : nat) (K : lev) (G g : N) : list nat :=
  match stk (dg (wJs p K G g)) with
  | s :: K' => lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3%nat]) ++ [O; Z.to_nat (cntZ p K G g)]
  | [] => []
  end.
Theorem stop_first p k0 jw1 jw jp K G g l R : (1 <= p)%nat ->
  stopB p k0 jw1 jw K G g = true -> kOK p K = true -> passB1 p jp K G g = true -> debB (2 * p + 3) = true ->
  cfgR l 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc p)
       (Dd *> [S0]^^(N.to_nat g) *> WOv (2 * p + 4) *> [S0]^^(debc (2 * p + 3)) *> R))
  -[tm]->+
  cfgR (ls l (firstToks p K G g)) 2 (enc (phiO (2 * p + 3) (2 * Lp (2 * p + 3) - 2))) R.
Proof.
  intros Hp HS HK HPa Hdeb.
  destruct (fresh_reg (S p) ltac:(lia)) as (ER & Hw & Lw & H1).
  pose proof (deb_dsweep (2 * p + 3) Hdeb) as Hd.
  replace (2 * p + 4)%nat with (S (2 * p + 3)) by lia.
  rewrite (WOv_D7 (S (2 * p + 3))). rewrite (Vpl_head (2 * p + 3) ltac:(lia)) in Hd |- *.
  pose proof (stopB_ok p k0 jw1 jw K G g HS HK 2%nat l
                (D7 (T1 :: T0 :: V2pl (2 * p + 3)) (tc tE *> [S0]^^(debc (2 * p + 3)) *> R))) as HO.
  unfold passB1 in HPa. cbv zeta in HPa. repeat (apply andb_prop in HPa as [HPa ?]).
  repeat match goal with
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : N.ltb _ _ = true |- _ => apply N.ltb_lt in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : negb _ = true |- _ => apply negb_true_iff in H; apply N.eqb_neq in H
  | H : okb _ = true |- _ => apply okb_ok in H
  end.
  assert (HokJ : okW (lowW (Z.to_N (YsZ p K G g)) (2 * p + 5))) by (apply (okW_low _ (2 * p + 5) jp); assumption).
  destruct (e29_stop_pass p (TsZ p K G + 2) (wFresh (S p)) G 2 g l (debc (2 * p + 3)) _ _ R Hp Hw Lw HO
              ltac:(assumption) ltac:(assumption) ltac:(assumption) HokJ ltac:(assumption) Hd)
    as (s & K' & cnt & Es & Ec & Rn).
  fold (YsZ p K G g) in Es, Ec. fold (wJs p K G g) in Es, Ec.
  unfold firstToks. rewrite Es.
  assert (Ecnt : Z.to_nat (cntZ p K G g) = cnt) by (unfold cntZ; change (Z.of_nat 2) with 2%Z in Ec; (clear - Ec;lia)).
  rewrite Ecnt, ER, <- hc_dts. exact Rn.
Qed.
Section Chain.
Variables (p : nat) (c : cst) (K : lev) (kap : nat) (gA0 gB0 NA NB : Z) (k0w jw j0 N1 : nat) (Fb0 : N).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : (0 <= gA0)%Z.
Hypothesis HgB : (0 <= gB0)%Z.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Hypothesis HW : winsB p k0w jw kap j0 = true.
Hypothesis Hk : (1 <= kap)%nat.
Hypothesis HP : (kap + 2 <= S p)%nat.
Hypothesis Hj : (2 * N1 + kap + 2 <= S p)%nat.
Hypothesis HB : bodyB p c K kap gA0 gB0 NA NB 0 N1 Fb0 = true.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Notation RSx := (RS p gAn gBn (xqN kap) 0 Fb0).
Definition gapZ (d : nat) : Z := gK p K (xqN kap d) (FbQ p c K kap gA0 gB0 0 Fb0 d).
Lemma RS_gap R0 d : (d < N1)%nat ->
  RSx R0 (S d) = WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gapZ d)) *> RSx R0 d.
Proof using Hp HgA HgB HC HK HW Hk HP Hj HB.
  intro Hd. rewrite RS_S. destruct (kOK_ok p K HK) as (_ & _ & Eg). rewrite Eg.
  rewrite (FbS_FbQ p c K kap gA0 gB0 NA NB Hp HgA HgB HC HK k0w jw j0 0 N1 Fb0 HW Hk HP Hj HB d ltac:(lia)).
  reflexivity.
Qed.
End Chain.
End lin3e29_chain.

Module lin3e25_win.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3d24_leftend lin3d38_level0 lin3s2_level0 lin3s3_ret.
Lemma barr0_den V : Barr0 (den V 0inf) = denote (C, LL0, S1, preB ++ V).
Proof. rewrite Barr0_eq, denote_eq, !den_app, den_preB, den_app. reflexivity. Qed.
Lemma ge2_ok Tk : forallb (N.leb 2) Tk = true -> Forall (le 2) (map N.to_nat Tk).
Proof.
  induction Tk as [|t Tk IH]; cbn [forallb map]; intro H; [constructor|].
  apply andb_prop in H as [H1 H2]. apply N.leb_le in H1. constructor; [lia|exact (IH H2)].
Qed.
Lemma member_cfg LL RR Tk Dg P R' : left_split LL = Some (2%N, stackN Tk ++ KAR) ->
  lin3s2_train.memOK P Dg = true -> strip (rle_cells (S0 :: flat (enc Dg) ++ tc t1)) RR = Some R' ->
  denote (C, LL, S1, RR) =
  cfgR (ls 0inf (map N.to_nat Tk ++ KA)) 2 (enc (phiO P (lin3d44_partial.fresh P))) (tc t1 *> den R' 0inf).
Proof.
  intros H1 H2 H3. rewrite (lm_in LL RR 2 _ (enc Dg) t1 R' H1 H3).
  destruct (lin3s2_train.memOK_eq _ _ H2) as [_ ->].
  rewrite stackN_den, KAR_den, ls_app3. reflexivity.
Qed.
End lin3e25_win.

Module lin3e56_memo.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3d24_leftend lin3d38_level0 lin3s2_level0 lin3s3_ret lin3e4_loc
 lin3e23_body lin3e23_seq lin3e25_win lin3e25_win5 lin3e25_body.
Definition startW (Tk : list N) : list run := preB ++ retV Tk [].
Definition lmL (Tk : list N) : list run := (S0, 2%N) :: (S1, 2%N) :: stackN Tk ++ KAR.
Definition DgF (P : nat) : list nat := lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2).
Definition memW (P : nat) : list run := rle_cells (S0 :: flat (enc (DgF P)) ++ tc t1).
Lemma retV_den Tk : forall V r, den (retV Tk V) r = retS (map N.to_nat Tk) (den V r).
Proof.
  induction Tk as [|t Tk IH]; intros V r; [reflexivity|].
  cbn [retV map retS]. rewrite IH, !pushm_den.
  replace (N.to_nat (t - 2)) with (N.to_nat t - 2) by lia. reflexivity.
Qed.
Lemma startW_den Tk V : denote (C, LL0, S1, startW Tk ++ V) = Barr0 (retS (map N.to_nat Tk) (den V 0inf)).
Proof.
  unfold startW. rewrite <- app_assoc, <- barr0_den, den_app, retV_den. reflexivity.
Qed.
Lemma strip_self A : forall T, strip A (A ++ T) = Some T.
Proof.
  induction A as [|[b n] A IH]; intro T; [reflexivity|].
  cbn [app strip]. rewrite N.eqb_refl. destruct b; cbn [sym_eqb andb]; apply IH.
Qed.
Lemma left_split_lmL Tk : left_split (lmL Tk) = Some (2%N, stackN Tk ++ KAR).
Proof. reflexivity. Qed.
Lemma member_end P Tk T : lin3s2_train.memOK P (DgF P) = true ->
  denote (C, lmL Tk, S1, memW P ++ T) =
  cfgR (ls 0inf (map N.to_nat Tk ++ KA)) 2 (enc (phiO P (lin3d44_partial.fresh P))) (tc t1 *> den T 0inf).
Proof.
  intro H. exact (member_cfg (lmL Tk) (memW P ++ T) Tk (DgF P) P T (left_split_lmL Tk) H (strip_self _ T)).
Qed.
Lemma den_S0 a Xs : den ((S0, a) :: Xs) 0inf = [S0]^^(N.to_nat a) *> den Xs 0inf.
Proof. reflexivity. Qed.
Lemma move6_wloc : WLoc lin3d1_sim6.move6.
Proof.
  intros [[[q LL] s] RR] [[[q' LL'] s'] RR'] k H X. destruct (lin3d1_sim6.move6_sound _ _ _ H (den X 0inf)) as (t & Ht & R).
  exists t. cbn [lin3s11_tape.appR]. rewrite !denote_eq, !den_app. rewrite !lin3d1_sim6.denoteF_eq in R. split; [lia|exact R].
Qed.
Definition smallMove : instruction := exist _ _ move6_wloc.
Definition opening : list instruction :=
  repeat (exist _ _ L0_wloc) 3 ++ [exist _ _ AX_wloc].
Definition identify : instruction := exist _ _ ident_wloc.
Lemma run_seed p sc start finish gap rest suffix n :
  lin3s2_train.memOK p (DgF p) = true ->
  wrunG sc (C, LL0, S1, padded (startW start) gap 2) =
    Some (C, lmL finish, S1, padded (memW p ++ suffix) rest n) ->
  forall G X, (gap <= G)%N ->
  Barr0 (retS (map N.to_nat start) ([S0]^^(N.to_nat G) *> den X 0inf)) -[tm]->*
  cfgR (ls 0inf (map N.to_nat finish ++ KA)) 2 (enc (phiO p (lin3d44_partial.fresh p)))
       (tc t1 *> den (suffix ++ (S0, (rest + (G - gap))%N) :: X) 0inf).
Proof.
  intros HM HW G X HG.
  pose proof (window_run sc _ _ _ _ _ _ _ _ _ _ _ HW G X HG) as R.
  rewrite startW_den, den_S0, <- app_assoc, (member_end p finish _ HM) in R. exact R.
Qed.
Section Chk.
Variables (p : nat) (c : cst) (gA0 gB0 NA : Z) (TkA TkB : list N) (gSB gSA : N) (scB scA : list instruction).
Local Notation KAc := (map N.to_nat TkA).
Local Notation KBc := (map N.to_nat TkB).
Local Notation gAn := (Z.to_nat gA0).
Local Notation gBn := (Z.to_nat gB0).
Definition MemoSt : Prop :=
  Forall (le 2) KAc /\ Forall (le 2) KBc /\
  MemoAf p KAc KBc gAn (Z.to_nat NA) /\
  (forall NB, MemoBf p KAc KBc gAn gBn NB) /\
  (forall NB0, N.to_nat gSB <= NB0 -> MemoB0f p KAc KBc gAn gBn NB0).
Theorem seed_runs :
  forallb (N.leb 2) TkA = true -> forallb (N.leb 2) TkB = true ->
  1 <= p -> (0 <= gA0)%Z -> (0 <= gB0)%Z -> cstOK p c = true ->
  (1 <= Z.of_N gSB)%Z -> (WA p - cCA c - 3 * zA p c gA0 gB0 0 = Z.of_N gSB)%Z ->
  (gB0 <= Z.of_N gSB)%Z -> (Z.of_N gSA <= NA)%Z ->
  lin3s2_train.memOK p (DgF p) = true -> lin3s2_train.memOK (S p) (DgF (S p)) = true ->
  wrunG scB (C, LL0, S1, padded (startW TkA) gSB 2) =
    Some (C, lmL TkB, S1, padded (memW p ++ []) (Z.to_N gB0) 0) ->
  wrunG scA (C, LL0, S1, padded (startW TkB) gSA 2) =
    Some (C, lmL TkA, S1, padded (memW (S p) ++ [(S0, Z.to_N gA0); (S1, 6%N)]) gSA 2) ->
  MemoSt.
Proof.
  intros HTA HTB Hp HA HB HC Positive Size Bound Room MB MA B A.
  pose proof (run_seed p scB TkA TkB gSB (Z.to_N gB0) [] 0 MB B) as RB.
  pose proof (run_seed (S p) scA TkB TkA gSA gSA [(S0, Z.to_N gA0); (S1, 6%N)] 2 MA A) as RA.
  assert (EB : N.to_nat gSB = S (mA p gAn gBn 0)).
  { pose proof (mA0_eq p c gA0 gB0 Hp HA HB HC ltac:(lia)). lia. }
  assert (EgB : N.to_nat (Z.to_N gB0) = gBn) by lia.
  assert (EgA : N.to_nat (Z.to_N gA0) = gAn) by lia.
  assert (HBle : (Z.to_N gB0 <= gSB)%N) by lia.
  unfold MemoSt.
  split; [apply ge2_ok; assumption|]. split; [apply ge2_ok; assumption|].
  split; [|split].
  - apply (memoAf_of p KAc KBc gAn gSA (Z.to_N gA0)); [|exact EgA|lia].
    intros G X HG. specialize (RA G X HG).
    replace (gSA + (G - gSA))%N with G in RA by lia. exact RA.
  - intro NB. exact (memoBf_of p KAc KBc gAn gBn gSB (Z.to_N gB0) RB EB EgB NB).
  - intros NB0 Hn0. exact (memoB0f_of p KAc KBc gAn gBn gSB (Z.to_N gB0) RB EB EgB HBle NB0 Hn0).
Qed.
End Chk.
Record Lv := mkLv { lp : nat; lc : cst; lgA : Z; lgB : Z; lNA : Z; lTkA : list N; lTkB : list N; lgSB : N; lgSA : N }.
Definition lvSt (l : Lv) : Prop := MemoSt (lp l) (lgA l) (lgB l) (lNA l) (lTkA l) (lTkB l) (lgSB l).
End lin3e56_memo.

Module lin3e29_memo.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd lin3d24_leftend
 lin3d38_level0 lin3m2_ahalf lin3e23_body lin3e23_end lin3e25_body.
Section Memo.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables (KAc KBc : list nat) (gA0 gB0 NA NB : nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Local Notation eB := (eB p gA0 gB0).
Local Notation mA := (mA p gA0 gB0).
Local Notation mB := (mB p gA0 gB0).
Local Notation HA := (HA p gA0 gB0).
Local Notation HB := (HB p gA0 gB0).
Local Notation SA := (SA p KAc gA0 gB0).
Local Notation gd := (gd p).
Hypothesis MA : MemoAf p KAc KBc gA0 NA.
Hypothesis MB : MemoBf p KAc KBc gA0 gB0 NB.
Lemma bhalfF k h X : Fin X ->
  (forall i, i < k -> mOK p (eB i) (HB i)) -> mOK p (eB k) h -> (Kd p <= stepm p (eB k) h)%Z ->
  NB <= hd O (map HB (seq 0 k) ++ [h]) -> NA <= HA 0 ->
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 k) ++ [h]) X)) -[tm]->*
  SA (S k) (Z.to_N (stepm p (eB k) h - Kd p)) X.
Proof using Hp HKB MA MB.
  intros HX HBa HBs HKd HNB HNA.
  pose proof (walk_seq p Hp eB HB (eB_S p gA0 gB0) k h (ls 0inf (KBc ++ KA)) X HBa HBs) as W5.
  rewrite <- (gB0_eq p Hp gA0 gB0) in W5.
  change (map (fun i => lin3s2_train.mmem p (eB i)) (seq 0 (S k))) with (map mB (seq 0 (S k))) in W5.
  rewrite <- ls_app' in W5.
  assert (W4 : Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 k) ++ [h]) X)) -[tm]->*
               cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (2 * Lp p - 2)))
                 (tc t1 *> [S0]^^gB0 *> trainR (map HB (seq 0 k) ++ [h]) X)).
  { destruct (map HB (seq 0 k) ++ [h]) as [|h0 T] eqn:EL.
    - destruct (map HB (seq 0 k)); discriminate.
    - cbn [hd] in HNB. cbn [trainR]. exact (MB h0 (trainR T X) (Fin_trainR T X HX) HNB). }
  destruct HBs as (_ & _ & _ & HBpos).
  set (eE := stepm p (eB k) h) in *.
  pose proof (lin3m1_shed.train_free_x p eE (Z.to_nat (Uout p + eE)) 0inf []
                (dstk (map mB (seq 0 (S k))) ++ KBc ++ KA) 2 X Hp (Forall_nil _) ltac:(lia) HKd) as W6.
  cbn [app] in W6.
  assert (EW : lin3m1_shed.wlist [] p 2 = (6 * Lp p - 1) :: Mdeath (p - 1) 2).
  { unfold lin3m1_shed.wlist. cbn [app]. apply Mdeath_p. exact Hp. }
  rewrite EW in W6. cbn [hd tl lin3w_episodes.fw fold_left] in W6.
  rewrite (rs_tl0_rep 6) in W6.
  change lin3d27_death.Ddeath with Dd in W6.
  rewrite death_tail in W6.
  change (6 * Lp p) with gd in W6.
  pose proof (ret_debris KBc (mB 0) (map mB (seq 1 k)) (gd - 1)
                ([S0] *> trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (eE - Kd p)) *> X)) HKB) as W7.
  change (mB 0 :: map mB (seq 1 k)) with (map mB (seq 0 (S k))) in W7.
  eapply evstep_trans; [exact W4|].
  eapply evstep_trans; [exact W5|].
  apply progress_evstep.
  eapply progress_trans; [exact W6|].
  eapply progress_evstep_trans; [exact W7|].
  assert (Egd : 1 <= gd) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  rewrite trainR_snoc0 by exact Egd.
  assert (HY : Fin (trainR (map S (map mB (seq 1 k)) ++ [gd])
                 (trainR (lin3d32_climb.hc (p - 1)) (Dd *> [S0]^^(Z.to_nat (eE - Kd p)) *> X)))).
  { apply Fin_trainR, Fin_trainR, Fin_app, Fin_pow, HX. }
  pose proof (MA (HA 0) _ HY HNA) as W8.
  unfold lin3e23_body.SA.
  replace (N.to_nat (Z.to_N (eE - Kd p))) with (Z.to_nat (eE - Kd p)) by lia.
  change (seq 0 (S k)) with (O :: seq 1 k). cbn [map app trainR].
  rewrite (map_map mB S) in W8 |- *. change (fun i => S (mB i)) with HA in W8 |- *.
  exact W8.
Qed.
Definition StopCfg (k : nat) (Gs Fb : N) (R : side) : Q * tape :=
  cfgR (ls 0inf (dstk (map mA (seq 0 k)) ++ KAc ++ KA)) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat Gs) *> trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat Fb) *> R)).
Definition StopOvf (Gs g : N) (a : Z) (g' : nat) : Prop := forall l K rr, exists rho nE,
  (5 + 3 * Z.of_nat rho + Z.of_nat nE = a)%Z /\
  cfgR (ls l K) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
    (tc t1 *> [S0]^^(N.to_nat Gs) *> trainR (lin3d32_climb.hc p) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + nE)))) (WOv (2 * p + 5) *> [S0]^^g' *> rr).
Section Static.
Variables (k : nat) (Gs : N).
Hypothesis HSt : forall Fb R, SA (S k) Fb R -[tm]->* StopCfg (S k) Gs Fb R.
Hypothesis HBa : forall i, i < k -> mOK p (eB i) (HB i).
Hypothesis HNA : NA <= HA 0.
Theorem static_half Fb R (a : Z) g' : Fin R -> StopOvf Gs Fb a g' ->
  let h := Z.to_nat (a - 2) in
  mOK p (eB k) h -> (Kd p <= stepm p (eB k) h)%Z -> NB <= hd O (map HB (seq 0 k) ++ [h]) ->
  SA (S k) Fb R -[tm]->* SA (S k) (Z.to_N (stepm p (eB k) h - Kd p)) (WOv (2 * p + 5) *> [S0]^^g' *> R).
Proof using Hp HKA HKB MA MB HSt HBa HNA.
  intros HR HO h HBs HKd HNB.
  set (X := WOv (2 * p + 5) *> [S0]^^g' *> R).
  assert (HX : Fin X) by (apply Fin_app, Fin_pow, HR).
  eapply evstep_trans; [exact (HSt Fb R)|]. unfold StopCfg.
  destruct (HO 0inf (dstk (map mA (seq 0 (S k))) ++ KAc ++ KA) R) as (rho & nE & Ea & W2).
  assert (En : 3 + (3 * rho + nE) = h) by (unfold h; lia).
  rewrite En in W2. fold X in W2.
  pose proof (ret_debris KAc (mA 0) (map mA (seq 1 k)) h X HKA) as W3.
  change (mA 0 :: map mA (seq 1 k)) with (map mA (seq 0 (S k))) in W3.
  rewrite (seq_map_shift mA k), map_map in W3. change (fun i => S (mA (S i))) with HB in W3.
  eapply evstep_trans; [apply progress_evstep; exact W2|].
  eapply evstep_trans; [apply progress_evstep; exact W3|].
  exact (bhalfF k h X HX HBa HBs HKd HNB HNA).
Qed.
Theorem memo_prefix (m' G : nat) X (a : Z) g' : Fin X ->
  let h1 := S m' in
  let X1 := mk6 *> [S0]^^G *> X in
  let Fb1 := Z.to_N (stepm p (eB k) h1 - Kd p) in
  let h2 := Z.to_nat (a - 2) in
  let Fb2 := Z.to_N (stepm p (eB k) h2 - Kd p) in
  mOK p (eB k) h1 -> (Kd p <= stepm p (eB k) h1)%Z -> NB <= hd O (map HB (seq 0 k) ++ [h1]) ->
  StopOvf Gs Fb1 a g' ->
  mOK p (eB k) h2 -> (Kd p <= stepm p (eB k) h2)%Z -> NB <= hd O (map HB (seq 0 k) ++ [h2]) ->
  Barr0 (retS (dstk (map mA (seq 0 (S k)) ++ [m']) ++ KAc) ([S0]^^G *> X)) -[tm]->*
  StopCfg (S k) Gs Fb2 (WOv (2 * p + 5) *> [S0]^^g' *> X1).
Proof using Hp HKA HKB MA MB HSt HBa HNA.
  intros HX h1 X1 Fb1 h2 Fb2 HB1 HK1 HN1 HO HB2 HK2 HN2.
  assert (HX1 : Fin X1) by (apply (Fin_app mk6), Fin_pow, HX).
  assert (E0 : retS (dstk (map mA (seq 0 (S k)) ++ [m']) ++ KAc) ([S0]^^G *> X) =
               retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 k) ++ [h1]) X1)).
  { rewrite retS_app, retS_dstk. change (seq 0 (S k)) with (O :: seq 1 k). cbn [map app gtr].
    rewrite gtr_train, map_app, (seq_map_shift mA k), !map_map. change (fun i => S (mA (S i))) with HB.
    cbn [map]. rewrite <- app_assoc. cbn [app]. rewrite (trainR_app (map HB (seq 0 k)) [h1; G]).
    rewrite (trainR_app (map HB (seq 0 k)) [h1]). reflexivity. }
  rewrite E0.
  eapply evstep_trans; [exact (bhalfF k h1 X1 HX1 HBa HB1 HK1 HN1 HNA)|].
  eapply evstep_trans; [exact (static_half Fb1 X1 a g' HX1 HO HB2 HK2 HN2)|].
  apply HSt.
Qed.
End Static.
End Memo.
End lin3e29_memo.

Module lin3e29_m3.
Import lin3r_rules lin3r_round lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d38_level0 lin3s7_blk
 lin3r20_round lin3e17_law lin3m2_ahalf lin3e22_aend lin3e22_fam lin3e22_chk lin3e23_body lin3e23_seq lin3e23_end lin3e25_body lin3e25_stop
 lin3e29_first lin3e29_chain lin3e29_memo.
Local Open Scope Z_scope.
Definition lifeSZ (p : nat) (K : lev) (G : N) : Z :=
  EvES p (TsZ p K G + 2) + 2 * Z.of_nat (2 * p + 5) + Z.of_N (cellsW (blkFast (2 * p + 5) 0)).
Definition roomB (p : nat) (K : lev) (G g : N) : bool :=
  lifeSZ p K G + Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)) + 4 <=? Z.of_N g.
Definition aSZ (p : nat) (K : lev) (G : N) : Z :=
  EvES p (TsZ p K G + 2) + 2 * Z.of_nat (2 * p + 5) + 2 + Z.of_N (cwF K) + Z.of_N G
  + Z.of_N (6 * LpN p + qKv K) + 16.
Definition gSZ (p : nat) (K : lev) (G g : N) : Z :=
  Z.of_N g - 4 - lifeSZ p K G - Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)).
Lemma kOK_more p K : (1 <= p)%nat -> kOK p K = true -> cellsW (wFresh (S p)) = cwF K /\ qK (p - 1) = qKv K.
Proof.
  intro Hp. unfold kOK. cbv zeta. rewrite !blkFast_eq, lin3e0_fastphi.LpF_eq. fold (wFresh (S p)).
  intro H. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply N.eqb_eq in H2. apply Z.eqb_eq in H3. split; [exact H2|].
  pose proof (qK_closed (p - 1)) as E. destruct p as [|p]; [lia|].
  replace (S p - 1)%nat with p in * by lia. lia.
Qed.
Theorem stopovf_fresh p k0 jw1 jw K G g : (1 <= p)%nat ->
  stopB p k0 jw1 jw K G g = true -> kOK p K = true -> roomB p K G g = true ->
  StopOvf p G g (aSZ p K G) (Z.to_nat (gSZ p K G g)).
Proof.
  intros Hp HS HK HR l Kl rr.
  destruct (fresh_reg (S p) ltac:(lia)) as (ER & Hw & Lw & Hi1).
  destruct (kOK_more p K Hp HK) as [Ecw Eq].
  pose proof (stopB_ok p k0 jw1 jw K G g HS HK 2%nat (ls l Kl) rr) as HO.
  unfold roomB in HR. apply Z.leb_le in HR. unfold lifeSZ in HR.
  rewrite blkFast_eq, lin3m3_ovf.cOvN_eq in HR. fold (gB (2 * p + 5) 0) in HR.
  assert (HL5 : (5 <= LpN p)%N) by (destruct p as [|q]; [lia|]; rewrite LpN_S; pose proof (LpN_pos q); lia).
  destruct (e29_stop_ovf p (TsZ p K G + 2) (wFresh (S p)) G 2 g l Kl rr Hp Hw Lw HO HR) as (rho & nE & Ea & Rn).
  exists rho, nE. split.
  - rewrite Ea. unfold aSZ. rewrite Ecw, (absQ_G p _ Hp), Eq. change (Z.of_nat 2) with 2. lia.
  - rewrite ER, <- hc_dts. unfold gSZ, lifeSZ. rewrite blkFast_eq, lin3m3_ovf.cOvN_eq. fold (gB (2 * p + 5) 0). exact Rn.
Qed.
Section Step.
Variables (p : nat) (c : cst) (K : lev) (gA0 gB0 NA NB : Z) (k : nat).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Hypothesis Haff : affL p c (S k) (gA0 - cUA c) (gB0 - cUB c) = true.
Hypothesis Hk1 : (1 <= k)%nat.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Notation zb := (zB p c gA0 gB0 k).
Notation Gs := (Z.to_N (cUA c + zA p c gA0 gB0 (S k))).
Definition eEnd (h : Z) : Z := 4 * zb + (h - WB p) + cCB c.
Definition FbE (h : Z) : N := Z.to_N (eEnd h - cKd c).
Definition endB (h : Z) : bool := (0 <=? h) && (0 <=? eEnd h + cUB c) && (cKd c <=? eEnd h).
Definition prefB (k0 jw1 jw : nat) (tp : N) : bool :=
  let h1 := Z.of_N tp - 2 in
  let Fb1 := FbE h1 in
  let h2 := aSZ p K Gs - 2 in
  (3 <=? tp)%N && endB h1 && endB h2 &&
  (NB <=? WA p - cCA c - 3 * zA p c gA0 gB0 1) && (NA <=? WB p - cCB c - 3 * zB p c gA0 gB0 0) &&
  stopB p k0 jw1 jw K Gs Fb1 && roomB p K Gs Fb1.
Lemma aff_i i : (i < S k)%nat -> affOK p c gA0 gB0 i = true.
Proof using Hp Haff Hk1. intro Hi. apply (affL_ok p c gA0 gB0 Hp (S k) O Haff). lia. Qed.
Lemma end_ok (h : nat) : endB (Z.of_nat h) = true ->
  mOK p (eB p gAn gBn k) h /\ (Kd p <= stepm p (eB p gAn gBn k) h)%Z /\
  stepm p (eB p gAn gBn k) h - Kd p = eEnd (Z.of_nat h) - cKd c.
Proof using Hp HgA HgB HC Haff Hk1.
  unfold endB. intro H. repeat (apply andb_prop in H as [H ?]).
  repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  pose proof (z_eq p c gA0 gB0 Hp HgA HgB HC (S k) aff_i) as HZ.
  destruct (HZ k ltac:(lia)) as [_ EBk].
  destruct (affOK_ok p c gA0 gB0 k (aff_i k ltac:(lia))) as (_ & (B1 & B2 & B3 & _) & _).
  assert (ES : stepm p (eB p gAn gBn k) h = eEnd (Z.of_nat h)).
  { rewrite stepm_eq, EBk, ECB. unfold muZ, eEnd, WB. reflexivity. }
  split; [|split; [rewrite ES, EKd; assumption | rewrite ES, EKd; reflexivity]].
  unfold mOK. rewrite ES, EBk, ETB, EUB. repeat split; assumption.
Qed.
Variables (KAc KBc : list nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Hypothesis MA : MemoAf p KAc KBc gAn (Z.to_nat NA).
Hypothesis MB : MemoBf p KAc KBc gAn gBn (Z.to_nat NB).
Theorem memo_step k0 jw1 jw (tp : N) (G : nat) X : prefB k0 jw1 jw tp = true -> Fin X ->
  let h2 := aSZ p K Gs - 2 in
  Barr0 (retS ([2%nat; N.to_nat tp] ++ dstk (map (mA p gAn gBn) (seq 0 (S k))) ++ KAc) ([S0]^^G *> X)) -[tm]->*
  StopCfg p KAc gAn gBn (S k) Gs (FbE h2)
    (WOv (2 * p + 5) *> [S0]^^(Z.to_nat (gSZ p K Gs (FbE (Z.of_N tp - 2)))) *> mk6 *> [S0]^^G *> X).
Proof using All.
  intros HB HX h2. unfold prefB in HB. cbv zeta in HB. fold h2 in HB.
  repeat (apply andb_prop in HB as [HB ?]).
  match goal with H : (3 <=? tp)%N = true |- _ => apply N.leb_le in H; rename H into Htp end.
  repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  pose proof (z_eq p c gA0 gB0 Hp HgA HgB HC (S k) aff_i) as HZ.
  set (m' := (N.to_nat tp - 3)%nat).
  assert (Etp : N.to_nat tp = (3 + m')%nat) by (unfold m'; lia).
  assert (Eh1 : Z.of_nat (S m') = Z.of_N tp - 2) by (unfold m'; lia).
  assert (HBa : forall i, (i < k)%nat -> mOK p (eB p gAn gBn i) (HB p gAn gBn i)).
  { intros i Hi. destruct (HZ i ltac:(lia)) as [_ E1]. destruct (HZ (S i) ltac:(lia)) as [_ E2].
    destruct (affOK_ok p c gA0 gB0 i (aff_i i ltac:(lia))) as (_ & (B1 & B2 & B3 & B4) & _).
    unfold mOK. rewrite <- eB_S, E1, E2, ETB, EUB. auto. }
  destruct (affOK_ok p c gA0 gB0 O (aff_i O ltac:(lia))) as (_ & _ & A5 & A6 & _).
  destruct (HZ O ltac:(lia)) as [_ EB0]. destruct (HZ 1%nat ltac:(lia)) as [EA1 _].
  assert (EHA0 : Z.of_nat (HA p gAn gBn 0) = WB p - cCB c - 3 * zB p c gA0 gB0 0).
  { unfold HA, mB. rewrite mmem_S; rewrite EB0, ECB; unfold muZ; fold (WB p); [reflexivity | exact A5]. }
  assert (EHB0 : Z.of_nat (HB p gAn gBn 0) = WA p - cCA c - 3 * zA p c gA0 gB0 1).
  { unfold HB, mA. rewrite mmem_S; rewrite EA1, ECA; unfold muZ; fold (WA p); [reflexivity | exact A6]. }
  assert (HNA : (Z.to_nat NA <= HA p gAn gBn 0)%nat) by lia.
  assert (Ehd : forall h, hd O (map (HB p gAn gBn) (seq 0 k) ++ [h]) = HB p gAn gBn 0).
  { intro h. destruct k as [|k']; [lia|]. reflexivity. }
  match goal with H : endB (Z.of_N tp - 2) = true |- _ => rename H into He1 end.
  match goal with H : endB h2 = true |- _ => rename H into He2 end.
  rewrite <- Eh1 in He1. destruct (end_ok (S m') He1) as (M1 & K1 & F1).
  assert (Hh2 : 0 <= h2) by (unfold endB in He2; repeat (apply andb_prop in He2 as [He2 ?]); apply Z.leb_le in He2; exact He2).
  rewrite <- (Z2Nat.id h2 Hh2) in He2. destruct (end_ok (Z.to_nat h2) He2) as (M2 & K2 & F2).
  rewrite (Z2Nat.id h2 Hh2) in F2. rewrite Eh1 in F1.
  assert (HSt : forall Fb R, SA p KAc gAn gBn (S k) Fb R -[tm]->* StopCfg p KAc gAn gBn (S k) Gs Fb R).
  { intros Fb R. unfold StopCfg. rewrite Z_N_nat. exact (stop_ok p c gA0 gB0 KAc (S k) Fb R Hp HgA HgB HC Haff). }
  assert (HO : StopOvf p Gs (FbE (Z.of_N tp - 2)) (aSZ p K Gs) (Z.to_nat (gSZ p K Gs (FbE (Z.of_N tp - 2))))).
  { apply (stopovf_fresh p k0 jw1 jw); assumption. }
  pose proof (memo_prefix p Hp KAc KBc gAn gBn (Z.to_nat NA) (Z.to_nat NB) HKA HKB MA MB k Gs HSt HBa HNA
                m' G X (aSZ p K Gs) (Z.to_nat (gSZ p K Gs (FbE (Z.of_N tp - 2)))) HX) as W.
  cbv zeta in W. fold h2 in W. rewrite !Ehd, F1, F2 in W.
  unfold FbE in HO |- *.
  rewrite Etp.
  replace ([2%nat; (3 + m')%nat] ++ dstk (map (mA p gAn gBn) (seq 0 (S k))) ++ KAc)
    with (dstk (map (mA p gAn gBn) (seq 0 (S k)) ++ [m']) ++ KAc) by (rewrite dstk_snoc', <- app_assoc; reflexivity).
  apply W; try assumption; (clear - A6 EHB0 H2;lia).
Qed.
End Step.
End lin3e29_m3.

Module lin3e65_child.
Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d18_frame lin3d18_comp lin3d18_late lin3d18_lock lin3m3_child lin3e16_child lin3r13_psi.
Local Open Scope Z_scope.
Lemma cO_dsum P s : cO P (N.of_nat s) = Z.of_nat (dsum (phiO P s)) + 3 * Z.of_nat (2 * P + 3).
Proof. unfold cO. rewrite lin3d23_casc.phiON_eq, rl_enc, len_phiO. lia. Qed.
Lemma UO_psi P s : (s <= 2 * Lp P)%nat -> UO P t1 s = psi (FO P tE) (N.of_nat s) + cO P 0.
Proof.
  intro Hs. rewrite (UO_formula P s Hs), psiO_cells, (cO_dsum P s).
  change 0%N with (N.of_nat 0). rewrite (cO_dsum P 0). lia.
Qed.
Lemma Vreg_cO P n s : (s <= 2 * Lp P)%nat -> Vreg P n s = Z.of_nat n + 3 * Z.of_nat s + 5 + cO P 0.
Proof.
  intro Hs. rewrite <- (Vreg_jump P n s 0 ltac:(lia) Hs). unfold Vreg.
  rewrite (UO_formula P 0 ltac:(lia)), cellsF_FO_dsum.
  change 0%N with (N.of_nat 0). rewrite (cO_dsum P 0). lia.
Qed.
Lemma Vreg_UO P n s : (s <= 2 * Lp P)%nat -> Vreg P n s - UO P t1 s = Z.of_nat n + cO P (N.of_nat s) + 5.
Proof. intro Hs. rewrite (Vreg_cO P n s Hs), (UO_psi P s Hs), psiO_cells. lia. Qed.
Definition UcR (P : nat) (Y : Z) (uf : Z) : Z :=
  22 * FF P ^ 2 - 120 * (Z.of_nat P + 3) * (FF P + 1) - 127 - 30 * FF P * Y - 15 * (uf - 4).
Theorem child_UV P rho gbc ct P' s' uf inc c (n : nat) : childChk P rho gbc ct = Some (P', s', uf, inc, c) ->
  (s' <= 2 * LpN P')%N ->
  P' = (2 * P + 3)%nat /\
  15 * (UO P' t1 (N.to_nat s') - cO P' 0) = UcR P (psi (FE (S P) tE) rho - Z.of_N gbc) (Z.of_nat uf) /\
  3 * (Vreg P' (N.to_nat inc + n) (N.to_nat s') - UO P' t1 (N.to_nat s') - Z.of_nat n - 5) =
    3 * cE (S P) rho + 3 * Z.of_N gbc + 2 * FF P + 12 * Z.of_nat P + 43 + 3 * Z.of_nat uf.
Proof.
  intros Hc Hs.
  destruct (child_value P rho gbc ct P' s' uf inc c Hc Hs) as (E1 & E2 & E3).
  assert (Hs' : (N.to_nat s' <= 2 * Lp P')%nat) by (rewrite LpN_eq in Hs; lia).
  split; [exact E1|]. split.
  - rewrite (UO_psi P' _ Hs'), N2Nat.id. unfold UcR. lia.
  - rewrite (Vreg_UO P' _ _ Hs'), N2Nat.id. lia.
Qed.
Local Open Scope N_scope.
End lin3e65_child.

Module lin3e29_p4.
Import lin3e22_chk lin3e29_first lin3e29_chain.
Local Open Scope N_scope.
Definition YgZ (p : nat) (K : lev) (G g : N) (gc : nat) : Z :=
  (EvES p (TsZ p K G + 2) - (Z.of_N g - 4) + Z.of_nat gc)%Z.
End lin3e29_p4.

Module lin3e65_tp.
Import lin3d25_comp lin3d27_death lin3e16_child lin3e19_cert lin3e22_chk lin3e23_seq lin3e29_m3 lin3e29_p4 lin3e65_child.
Local Open Scope Z_scope.
Section TP.
Variables (p : nat) (c : cst) (K : lev) (gA0 gB0 : Z) (k : nat).
Definition GsL : N := Z.to_N (cUA c + zA p c gA0 gB0 (S k)).
Definition Fb2L : N := FbE p c gA0 gB0 k (aSZ p K GsL - 2).
Definition YgL : Z := YgZ p K GsL Fb2L 2.
Definition tpF15 (e : Z) : Z :=
  15 * (e + cO (4 * p + 11) 0 + Uout (2 * p + 4) + Kd (2 * p + 4) + 4 + Z.of_nat (debc (2 * p + 4)) + lifeSZ p K GsL
        + Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)) + 4 + cKd c - cCB c + WB p - 4 * zB p c gA0 gB0 k + 2)
  + UcR (2 * p + 4) (YgL - 8 * Z.of_nat p - 30) 4.
End TP.
End lin3e65_tp.

Module lin3e67_pre.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d18_frame lin3d24_leftend lin3d25_comp lin3d25_train lin3d26_debris
 lin3d27_death lin3d28_dd lin3d38_level0 lin3m3_child lin3e13_turn lin3e16_child lin3e19_cert lin3r13_psi lin3s7_blk lin3e15_psi lin3e17_word
 lin3e17_abs lin3e17_val lin3e17_ddj lin3e22_fam lin3e22_chk lin3e23_body lin3e23_seq lin3e25_body lin3e19_land lin3e29_stop lin3e29_pass
 lin3e29_first lin3e29_chain lin3e29_memo lin3e29_m3 lin3e29_p4 lin3e31_cert lin3e65_child lin3e65_tp.
Local Open Scope Z_scope.
Lemma cE_cellsW Pe wE : okG wE -> length wE = Pe ->
  cE Pe (idx wE) = Z.of_N (cellsW wE) + 6 * Z.of_nat Pe + 8.
Proof.
  intros Hok Hl.
  pose proof (psiE_G Pe wE Hok Hl) as E1. rewrite psiE_cells in E1.
  pose proof (idx3 _ (okG_fex _ Hok)) as E2. rewrite Hl in E2. lia.
Qed.
Definition nEcE (p : nat) (G : N) : Z :=
  Z.of_N (cellsW (wFresh (S p))) + Z.of_N G + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + 12 * Z.of_nat p + 51.
Theorem stop_child_N p k0 jw1 jw K G g kr k0c j h1 r1 k2 (gs : nat) lb K0 R : (1 <= p)%nat ->
  lin3e29_chain.stopB p k0 jw1 jw K G g = true -> kOK p K = true -> debB (2 * p + 4) = true ->
  let Yz := lin3e29_p4.YgZ p K G g 2 in
  0 <= Yz -> (7 <= g)%N ->
  certF2B (2 * p + 4) (Z.to_N Yz) kr k0c j h1 r1 k2 = true ->
  (debc (2 * p + 4) <= gs)%nat ->
  Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4 <= Z.of_nat gs ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat /\
    15 * (UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf) - cO (4 * p + 11) 0) = UcR (2 * p + 4) (Yz - 8 * Z.of_nat p - 30) 4 /\
    3 * (Z.of_nat nf + 3 * Z.of_N sf) =
      3 * (UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf) - cO (4 * p + 11) 0) + 3 * nEcE p G + 3 * (Z.of_N g - 4)
      + 2 * FF (2 * p + 4) + 24 * Z.of_nat p + 103 /\
    Z.of_nat gf = Z.of_nat gs - Z.of_nat (debc (2 * p + 4)) - Uout (2 * p + 4) - Kd (2 * p + 4) - 4 /\
    cfgR (ls lb K0) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc p)
         (Dd *> [S0]^^(N.to_nat g) *> lin3m2_ahalf.WOv (2 * p + 5) *> [S0]^^gs *> R))
    -[tm]->+
    cfgR (ls lb K0) nf (enc (phiO (4 * p + 11) (N.to_nat sf))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> R).
Proof.
  intros Hp HS HK Hdeb Yz HY0 Hg HC Hcg Hroom.
  destruct (fresh_reg (S p) ltac:(lia)) as (ER & Hw & Lw & Hi1).
  destruct (stopB_ok p k0 jw1 jw K G g HS HK 2%nat (ls lb K0) (lin3m2_ahalf.WOv (2 * p + 5) *> [S0]^^gs *> R))
    as (u & nE & Hu & Lu & HE & EZ & EQ & Rn).
  pose proof (stop_value p _ u Hp Hu Lu EZ) as EV.
  assert (EE : Ev (wEof false u) = EvES p (lin3e29_chain.TsZ p K G + 2)).
  { unfold EvES. apply Z.div_unique_exact; [lia|]. rewrite <- EV. reflexivity. }
  assert (R1 : cfgR (ls lb K0) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc p)
         (Dd *> [S0]^^(N.to_nat g) *> lin3m2_ahalf.WOv (2 * p + 5) *> [S0]^^gs *> R))
    -[tm]->+
    cfgR (ls lb K0) (N.to_nat nE)
      (enc (fst (lin3b1_jump.phiFN (lin3b1_jump.FE (2 * p + 5) lin3t_round.tE) (idx (wEof false u)))))
      (lin3t_round.tc lin3t_round.tE *> [S0]^^(N.to_nat (g - 4)) *> lin3m2_ahalf.WOv (2 * p + 5) *> [S0]^^gs *> R)).
  { rewrite ER, <- hc_dts. exact Rn. }
  assert (LE : length (wEof false u) = (2 * p + 5)%nat) by (rewrite wE_length, Lu; lia).
  pose proof (cE_cellsW (2 * p + 5) _ HE LE) as EcE.
  set (rho := idx (wEof false u)) in *.
  destruct (okG_blk _ HE) as (_ & Hlt & _). rewrite LE in Hlt. fold rho in Hlt.
  pose proof (psiE_G (2 * p + 5) _ HE LE) as EP. fold rho in EP. rewrite EE in EP.
  set (c := debc (2 * p + 4)) in *.
  assert (E25 : (2 * p + 5 = S (2 * p + 4))%nat) by lia.
  assert (EY : (Z.of_N (Z.to_N Yz) = psi (FE (S (2 * p + 4)) tE) rho - Z.of_N (g - 4) + (4 * Z.of_nat (S (2 * p + 4)) + 8) + 2)%Z).
  { rewrite Z2N.id by exact HY0. rewrite <- E25, EP. unfold Yz, lin3e29_p4.YgZ. lia. }
  destruct (certF2_dec (2 * p + 4) rho (g - 4) (Z.to_N Yz) kr k0c j h1 r1 k2 Hdeb HC ltac:(rewrite <- E25; (clear - Hg Hlt Hp rho;lia)) ltac:(clear - Hg;lia) EY)
    as (ct & sf & inc & hf & wf & Ech & HSf & EVo).
  fold c in Ech.
  destruct (OSt_facts _ _ _ _ HSf) as (HsL & _).
  destruct (child_UV (2 * p + 4) rho (g - 4) ct _ sf 4 inc c (N.to_nat nE) Ech HsL) as (_ & EU & EN).
  replace (2 * (2 * p + 4) + 3)%nat with (4 * p + 11)%nat in * by (clear;lia).
  assert (HsL' : (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat) by (rewrite LpN_eq in HsL; (clear - HsL;lia)).
  set (gf := Z.to_nat (Z.of_nat gs - Z.of_nat c - Uout (2 * p + 4) - Kd (2 * p + 4) - 4)).
  exists sf, (N.to_nat inc + N.to_nat nE)%nat, gf.
  split; [exact HsL'|]. split; [|split; [|split]].
  - rewrite EU. f_equal. rewrite Z2N.id in EY by exact HY0. clear - EY Hg Yz rho;lia.
  - rewrite (Vreg_cO (4 * p + 11) _ _ HsL') in EN. rewrite <- E25 in EN. rewrite EcE in EN.
    unfold nEcE. change (Z.of_nat 4) with 4 in EN.
    set (UU := UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf)) in *. set (CO := cO (4 * p + 11) 0) in *.
    set (FFv := FF (2 * p + 4)) in *. set (aq := absQ (6 * LpN p - 4) (dtsN p)) in *.
    set (cwv := cellsW (wFresh (S p))) in *. set (cwe := cellsW (wEof false u)) in *.
    clearbody UU CO FFv aq cwv cwe. clear - EN EQ Hg. lia.
  - unfold gf; (clear - Hg Hroom c;lia).
  - eapply progress_trans; [exact R1|].
    rewrite WOv_D7, E25.
    replace gs with (c + (gs - c))%nat at 1 by (clear - Hcg Hg Hp c;lia).
    rewrite <- lin3d23_casc.phiON_eq, N2Nat.id.
    apply (childChk_run (2 * p + 4) rho (g - 4) ct (4 * p + 11) sf 4 inc c lb K0 (N.to_nat nE) (gs - c) gf R Ech); unfold gf; (clear - Hcg Hg Hp Hroom c;lia).
Qed.
Definition N15 p c K gA0 gB0 k : Z :=
  UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4
  + 5 * (3 * nEcE p (GsL p c gA0 gB0 k) + 3 * (Z.of_N (Fb2L p c K gA0 gB0 k) - 4) + 2 * FF (2 * p + 4) + 24 * Z.of_nat p + 103).
Theorem pre_child p c K gA0 gB0 NA NB k (KAc KBc : list nat) k0 jw1 jw (t : N) j0 j1 j2 kr k0c j h1 r1 k2 (G : nat) X :
  (1 <= p)%nat -> 0 <= gA0 -> 0 <= gB0 -> cstOK p c = true -> kOK p K = true ->
  affL p c (S k) (gA0 - cUA c) (gB0 - cUB c) = true -> (1 <= k)%nat ->
  Forall (le 2%nat) KAc -> Forall (le 2%nat) KBc ->
  MemoAf p KAc KBc (Z.to_nat gA0) (Z.to_nat NA) -> MemoBf p KAc KBc (Z.to_nat gA0) (Z.to_nat gB0) (Z.to_nat NB) ->
  prefB p c K gA0 gB0 NA NB k k0 jw1 jw t = true -> Fin X ->
  lin3e29_chain.stopB p j0 j1 j2 K (GsL p c gA0 gB0 k) (Fb2L p c K gA0 gB0 k) = true -> debB (2 * p + 4) = true ->
  0 <= YgL p c K gA0 gB0 k -> (7 <= Fb2L p c K gA0 gB0 k)%N ->
  certF2B (2 * p + 4) (Z.to_N (YgL p c K gA0 gB0 k)) kr k0c j h1 r1 k2 = true ->
  Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4
    <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N t - 2)) ->
  Z.of_nat (debc (2 * p + 4)) <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N t - 2)) ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat /\
    15 * (UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf) - cO (4 * p + 11) 0) =
      UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4 /\
    15 * (Z.of_nat gf - UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf)) = 15 * Z.of_N t - tpF15 p c K gA0 gB0 k 0 /\
    15 * (Z.of_nat nf + 3 * Z.of_N sf) = N15 p c K gA0 gB0 k /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 (S k))) ++ KAc) ([S0]^^G *> X))
    -[tm]->+
    cfgR (ls 0inf (dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 (S k))) ++ KAc ++ KA)) nf
      (enc (phiO (4 * p + 11) (N.to_nat sf))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros Hp HgA HgB HC HK Haff Hk1 HKA HKB MA MB HP HX HS Hdeb HY0 HF7 HCt Hroom Hcg.
  pose proof (memo_step p c K gA0 gB0 NA NB k Hp HgA HgB HC HK Haff Hk1 KAc KBc HKA HKB MA MB k0 jw1 jw t G X HP HX) as R1.
  cbv zeta in R1. fold (GsL p c gA0 gB0 k) in R1. fold (Fb2L p c K gA0 gB0 k) in R1.
  set (Gs := GsL p c gA0 gB0 k) in *. set (Fb2 := Fb2L p c K gA0 gB0 k) in *.
  set (g1z := gSZ p K Gs (FbE p c gA0 gB0 k (Z.of_N t - 2))) in *.
  unfold StopCfg in R1.
  destruct (stop_child_N p j0 j1 j2 K Gs Fb2 kr k0c j h1 r1 k2 (Z.to_nat g1z) 0inf
              (dstk (map (mA p (Z.to_nat gA0) (Z.to_nat gB0)) (seq 0 (S k))) ++ KAc ++ KA) (mk6 *> [S0]^^G *> X)
              Hp HS HK Hdeb HY0 HF7 HCt ltac:(lia) ltac:(lia)) as (sf & nf & gf & HsL & EU & EN & Egf & R2).
  exists sf, nf, gf. split; [exact HsL|]. split; [exact EU|]. split; [|split].
  - unfold prefB in HP. cbv zeta in HP. repeat (apply andb_prop in HP as [HP ?]).
    match goal with H : endB _ _ _ _ _ (Z.of_N t - 2) = true |- _ => rename H into HE1 end.
    unfold endB in HE1. repeat (apply andb_prop in HE1 as [HE1 ?]).
    repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end.
    assert (Eg1 : Z.of_nat (Z.to_nat g1z) = g1z) by lia. rewrite Eg1 in Egf.
    unfold g1z, gSZ in Egf. unfold FbE in Egf. rewrite Z2N.id in Egf by lia. unfold eEnd in Egf.
    unfold tpF15. fold Gs. unfold YgL. fold Gs Fb2.
    unfold YgL in EU. fold Gs Fb2 in EU.
    set (UU := UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf)) in *.
    set (RR := UcR (2 * p + 4) (YgZ p K Gs Fb2 2 - 8 * Z.of_nat p - 30) 4) in *.
    clearbody UU RR. lia.
  - unfold N15. fold Gs Fb2. unfold YgL in EU |- *. fold Gs Fb2 in EU |- *.
    set (UU := UO (4 * p + 11) lin3t_round.t1 (N.to_nat sf)) in *.
    set (RR := UcR (2 * p + 4) (YgZ p K Gs Fb2 2 - 8 * Z.of_nat p - 30) 4) in *.
    set (FFv := FF (2 * p + 4)) in *. set (ne := nEcE p Gs) in *.
    clearbody UU RR FFv ne. clear - EU EN. lia.
  - eapply evstep_progress_trans; [exact R1|]. exact R2.
Qed.
Lemma retS_two (x : nat) (Sk : list nat) v : retS (2%nat :: x :: Sk) v = retS Sk ([S0]^^(x - 2) *> mk6 *> v).
Proof. reflexivity. Qed.
End lin3e67_pre.

Module lin3e67_alg.
Import lin3b1_jump lin3d25_comp lin3d27_death lin3e16_child lin3e19_cert lin3s7_blk lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e29_first
 lin3e29_chain lin3e29_m3 lin3e65_child lin3e65_tp lin3e67_pre.
Local Open Scope Z_scope.
Definition LkC (p : nat) (c : cst) (K : lev) : Z :=
  3 * (2 * Z.of_N (cwF K) + 2 * cUA c - 2 * WA p + 2 * cCA c - 2 * cKd c + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + Z.of_N (6 * LpN p + qKv K)
       - Z.of_N (cellsW (blkFast (2 * p + 5) 0)) - cO (4 * p + 11) 0 - Uout (2 * p + 4) - Kd (2 * p + 4)
       - Z.of_nat (debc (2 * p + 4)) - Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)))
  + 2 * FF (2 * p + 4) + 60 * Z.of_nat p + 262.
Theorem lock_alg p c K gA0 gB0 k : (1 <= p)%nat -> kOK p K = true ->
  0 <= cUA c + zA p c gA0 gB0 (S k) ->
  cKd c <= eEnd p c gA0 gB0 k (aSZ p K (GsL p c gA0 gB0 k) - 2) ->
  N15 p c K gA0 gB0 k - tpF15 p c K gA0 gB0 k 0 = 5 * (LkC p c K + 6 * IZ c gA0 gB0).
Proof.
  intros Hp HK HG HF.
  destruct (kOK_more p K Hp HK) as [Ecw _].
  pose proof (cb_inv p c gA0 gB0 k) as EI. pose proof (zA_S p c gA0 gB0 k) as ES. unfold stA in ES.
  unfold N15, tpF15, nEcE, LkC. rewrite Ecw.
  set (RR := UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4).
  unfold Fb2L, FbE. rewrite Z2N.id by lia.
  unfold eEnd in HF |- *. unfold aSZ in HF |- *. unfold lifeSZ.
  assert (EG : Z.of_N (GsL p c gA0 gB0 k) = cUA c + zA p c gA0 gB0 (S k)) by (unfold GsL; lia).
  rewrite EG in *.
  set (ev := EvES p (lin3e29_chain.TsZ p K (GsL p c gA0 gB0 k) + 2)) in *.
  set (za := zA p c gA0 gB0 (S k)) in *. set (zb := zB p c gA0 gB0 k) in *. set (za0 := zA p c gA0 gB0 k) in *.
  set (aq := absQ (6 * LpN p - 4) (dtsN p)). set (cb := cellsW (blkFast (2 * p + 5) 0)).
  set (FFv := FF (2 * p + 4)). set (co := cO (4 * p + 11) 0). set (q6 := (6 * LpN p + qKv K)%N) in *.
  clearbody RR ev za zb za0 aq cb FFv co q6. clear HF EG. lia.
Qed.
End lin3e67_alg.

Module lin3e65_use.
Import lin3k_phi lin3d16_seeds lin3d25_comp lin3m1_shed lin3d26_hand lin3d27_levels lin3e65_tail.
Section Use.
Definition tokB1Z (m : nat) : Z := (2 ^ muZ (pk (S m)) - 240 * Z.of_nat (Lp m) - 150)%Z.
Lemma tokB1_val m : Z.of_nat (tokB1 m) = tokB1Z m.
Proof.
  unfold tokB1, tokB1Z, mS.
  pose proof (wk_room (S m) ltac:(lia)) as Hw. replace (S m - 1)%nat with m in Hw by lia.
  pose proof (six_Lp (pk (S m))) as H6.
  unfold wk in *. lia.
Qed.
End Use.
End lin3e65_use.

Module lin3e67_next.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_comp lin3d16_seeds lin3d18_frame lin3d18_comp lin3d18_lock lin3d20_eA
 lin3d24_leftend lin3d25_comp lin3d26_debris lin3d26_hand lin3d27_death lin3d36_late lin3d38_level0 lin3d44_partial lin3e19_cert lin3e22_chk
 lin3e23_body lin3e23_seq lin3e25_body lin3e29_chain lin3e29_m3 lin3e31_cert lin3e57_ev lin3e57_fun lin3e65_tail lin3e65_use lin3e65_const lin3e65_tp
 lin3e67_pre.
Local Open Scope Z_scope.
Section Next.
Variables (p : nat) (c : cst) (K : lev) (gA0 gB0 NA NB : Z) (k : nat) (KAc KBc : list nat) (m : nat).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : 0 <= gA0.
Hypothesis HgB : 0 <= gB0.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Hypothesis Haff : affL p c (S k) (gA0 - cUA c) (gB0 - cUB c) = true.
Hypothesis Hk1 : (1 <= k)%nat.
Hypothesis HKA : Forall (le 2%nat) KAc.
Hypothesis HKB : Forall (le 2%nat) KBc.
Hypothesis MA : MemoAf p KAc KBc (Z.to_nat gA0) (Z.to_nat NA).
Hypothesis MB : MemoBf p KAc KBc (Z.to_nat gA0) (Z.to_nat gB0) (Z.to_nat NB).
Hypothesis EQ : (4 * p + 11 = pk (S m))%nat.
Variables (k0 jw1 jw j0 j1 j2 kr k0c j : nat) (h1 r1 : N) (k2 : nat) (tp tA : N).
Hypothesis PB : prefB p c K gA0 gB0 NA NB k k0 jw1 jw tp = true.
Hypothesis PA : prefB p c K gA0 gB0 NA NB k k0 jw1 jw tA = true.
Hypothesis HS : lin3e29_chain.stopB p j0 j1 j2 K (GsL p c gA0 gB0 k) (Fb2L p c K gA0 gB0 k) = true.
Hypothesis Hdeb : debB (2 * p + 4) = true.
Hypothesis HY0 : 0 <= YgL p c K gA0 gB0 k.
Hypothesis HF7 : (7 <= Fb2L p c K gA0 gB0 k)%N.
Hypothesis HCt : certF2B (2 * p + 4) (Z.to_N (YgL p c K gA0 gB0 k)) kr k0c j h1 r1 k2 = true.
Hypothesis RB : Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4
    <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N tp - 2)).
Hypothesis RB2 : Z.of_nat (debc (2 * p + 4)) <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N tp - 2)).
Hypothesis RA2 : Z.of_nat (debc (2 * p + 4)) <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N tA - 2)).
Hypothesis RA : Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4
    <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N tA - 2)).
Hypothesis LB : 15 * Z.of_N tp - tpF15 p c K gA0 gB0 k 0 = 15 * eBk (S m).
Hypothesis LA : 15 * Z.of_N tA - tpF15 p c K gA0 gB0 k 0 = 15 * eAk (S m).
Hypothesis LN : 15 * (Z.of_N tA - 6) = N15 p c K gA0 gB0 k.
Hypothesis HzA : 0 <= Uout (pk (S m)) + zAk m.
Hypothesis HzB : 0 <= gapB m.
Hypothesis HzB2 : gapB m <= 2 ^ muZ (pk (S m)).
Local Notation Q := (pk (S m)).
Local Notation p' := (pk (S m) - 1)%nat.
Local Notation gAn := (Z.to_nat gA0).
Local Notation gBn := (Z.to_nat gB0).
Definition K1n : list nat := dstk (map (mA p gAn gBn) (seq 0 (S k))) ++ KAc.
Definition KAn : list nat := [2%nat; N.to_nat tp] ++ K1n.
Definition KBn : list nat := [2%nat; tokB1 m; 2%nat; N.to_nat tA] ++ K1n.
Definition gAn' : nat := Z.to_nat (Uout Q + zAk m).
Definition gBn' : nat := Z.to_nat (gapB m).
Definition HBn : nat := S (mA p' gAn' gBn' 0).
Lemma Q_ge : (13 <= Q)%nat. Proof. apply pk_ge. Qed.
Lemma SpQ : S p' = Q. Proof. pose proof Q_ge. lia. Qed.
Lemma HBn_val : Z.of_nat HBn = 2 ^ muZ Q + 1200 * Z.of_nat (Lp m) + 676.
Proof.
  unfold HBn, mA. rewrite SpQ.
  assert (E : eA p' gAn' gBn' 0 = zAk m).
  { unfold eA. cbn [eAB fst]. unfold eA0. rewrite SpQ. unfold gAn'. lia. }
  rewrite E. pose proof (gSB_locked m) as G. unfold aL in G.
  assert (0 <= 2 ^ muZ Q) by (apply Z.pow_nonneg; lia).
  rewrite mmem_S; [lia|]. rewrite <- G. lia.
Qed.
Lemma hA_val : Z.of_nat (tokB1 m - 2) = Hblank Q (eAk (S m)) 1 gAn'.
Proof.
  pose proof (tokB1_val m) as ET. unfold tokB1Z in ET.
  assert (H2 : (2 <= tokB1 m)%nat) by (unfold tokB1; lia).
  destruct (level_closed m) as (_ & _ & _ & HAe & _). cbv zeta in HAe.
  pose proof (cA_closed m) as HcA. unfold cA in HcA.
  unfold Hblank, gAn'. change (gterm 1) with 24. rewrite HAe. unfold zAk, aL in *. lia.
Qed.
Lemma K1_ge2 : Forall (le 2%nat) K1n.
Proof. unfold K1n. apply Forall_app. split; [apply dstk_ge2 | exact HKA]. Qed.
Lemma tp_ge3 : (3 <= tp)%N /\ (3 <= tA)%N.
Proof.
  split.
  - unfold prefB in PB. cbv zeta in PB. repeat (apply andb_prop in PB as [PB ?]). apply N.leb_le. assumption.
  - unfold prefB in PA. cbv zeta in PA. repeat (apply andb_prop in PA as [PA ?]). apply N.leb_le. assumption.
Qed.
Lemma child_t (t : N) (e : Z) (G : nat) X : prefB p c K gA0 gB0 NA NB k k0 jw1 jw t = true ->
  Z.of_nat (debc (2 * p + 4)) + Uout (2 * p + 4) + Kd (2 * p + 4) + 4 <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N t - 2)) ->
  Z.of_nat (debc (2 * p + 4)) <= gSZ p K (GsL p c gA0 gB0 k) (FbE p c gA0 gB0 k (Z.of_N t - 2)) ->
  15 * Z.of_N t - tpF15 p c K gA0 gB0 k 0 = 15 * e -> Fin X ->
  exists sf nf gf, (sf <= 2 * Lp Q)%nat /\ Z.of_nat gf = UO Q lin3t_round.t1 sf + e /\
    Z.of_nat nf + 3 * Z.of_nat sf = Z.of_N tA - 6 /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ K1n) ([S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (K1n ++ KA)) nf (enc (phiO Q sf)) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros HP R1 R2 HL HX.
  destruct (pre_child p c K gA0 gB0 NA NB k KAc KBc k0 jw1 jw t j0 j1 j2 kr k0c j h1 r1 k2 G X
              Hp HgA HgB HC HK Haff Hk1 HKA HKB MA MB HP HX HS Hdeb HY0 HF7 HCt R1 R2)
    as (sf & nf & gf & HsL & EU & Eg & EN & Rn).
  rewrite EQ in HsL, Eg, Rn.
  exists (N.to_nat sf), nf, gf. split; [exact HsL|]. split; [(clear - Eg HL;lia)|]. split; [lia|].
  unfold K1n. rewrite <- app_assoc. exact Rn.
Qed.
Lemma runB_next (r : side) : Fin r ->
  Barr0 (retS KAn ([S0]^^HBn *> r)) -[tm]->+
  cfgR (ls 0inf (KBn ++ KA)) 2 (enc (phiO p' (fresh p'))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gBn' *> r).
Proof.
  intro Hr.
  destruct (child_t tp (eBk (S m)) HBn r PB RB RB2 LB Hr) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (level_closed m) as (_ & _ & _ & _ & HBe & _). cbv zeta in HBe.
  pose proof HBn_val as EH.
  pose proof (tailB_run m (N.of_nat sf) (N.of_nat nf) (N.of_nat gf) (N.of_nat HBn) (ls 0inf (K1n ++ KA)) r
                (LateComp_all (S m) ltac:(clear;lia)) ltac:(rewrite Nat2N.id; exact HsL)
                ltac:(rewrite Nat2N.id; (clear - Eg HBe;lia)) ltac:(clear - EH;lia)) as R2.
  rewrite !Nat2N.id in R2.
  assert (ET : tokB3 (N.of_nat sf) (N.of_nat nf) = N.to_nat tA) by (unfold tokB3; lia).
  rewrite ET in R2.
  change (ls 0inf (KBn ++ KA)) with (ls 0inf ((2%nat :: tokB1 m :: (2%nat :: N.to_nat tA :: K1n)) ++ KA)).
  rewrite (ls_two 0inf 2 (tokB1 m) (2%nat :: N.to_nat tA :: K1n) KA).
  rewrite (ls_two 0inf 2 (N.to_nat tA) K1n KA).
  eapply progress_trans; [exact R1|].
  exact R2.
Qed.
Lemma runA_next (r : side) : Fin r ->
  Barr0 (retS KBn r) -[tm]->+
  cfgR (ls 0inf (KAn ++ KA)) 2 (enc (phiO Q (fresh Q))) (lin3t_round.tc lin3t_round.t1 *> [S0]^^gAn' *> mk6 *> r).
Proof.
  intro Hr.
  assert (HX : Fin (mk6 *> r)) by (apply Fin_app; exact Hr).
  change (retS KBn r) with (retS (2%nat :: tokB1 m :: ([2%nat; N.to_nat tA] ++ K1n)) r).
  rewrite retS_two.
  destruct (child_t tA (eAk (S m)) (tokB1 m - 2) (mk6 *> r) PA RA RA2 LA HX) as (sf & nf & gf & HsL & Eg & EN & R1).
  destruct (sA_range (S m)) as [S1 S2]. destruct (U_eA (S m)) as [U1 U2].
  destruct (regimes (S m)) as (HT & _).
  destruct (child_comp1 Q (eAk (S m)) sf nf (sA (S m)) gf (tokB1 m - 2) gAn' (ls 0inf (K1n ++ KA)) (mk6 *> r)
              ltac:(lia) HsL HT (eA_mod4 (S m)) ltac:(lia) U1 ltac:(lia) (C1_at_sA (S m)) Eg hA_val) as (mm & Hm & R2).
  rewrite (Vreg_lin Q nf sf HsL) in Hm.
  assert (ES : Sc Q = eAk (S m) - dk (S m)) by (unfold eAk; lia).
  assert (EF : Fc Q = eBk (S m) + 3 * eAk (S m) - 24 - dk (S m)) by (unfold eBk; lia).
  assert (Etok : (3 + mm)%nat = N.to_nat tp).
  { rewrite ES, EF in Hm. clear - Hm EN LB LA. lia. }
  rewrite Etok in R2.
  change (ls 0inf (KAn ++ KA)) with (ls 0inf ((2%nat :: N.to_nat tp :: K1n) ++ KA)).
  rewrite (ls_two 0inf 2 (N.to_nat tp) K1n KA).
  eapply progress_trans; [exact R1 | exact R2].
Qed.
Lemma KAn_ge2 : Forall (le 2%nat) KAn.
Proof.
  destruct tp_ge3 as [T1 _]. unfold KAn. cbn [app].
  apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. exact K1_ge2.
Qed.
Lemma KBn_ge2 : Forall (le 2%nat) KBn.
Proof.
  destruct tp_ge3 as [_ T2]. unfold KBn. cbn [app].
  apply Forall_cons; [apply le_n|]. apply Forall_cons; [unfold tokB1; lia|].
  apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. exact K1_ge2.
Qed.
Theorem memoB_next NBx : MemoBf p' KAn KBn gAn' gBn' NBx.
Proof.
  intros n v Hv _. apply progress_evstep. fold HBn.
  exact (runB_next (mk6 *> [S0]^^n *> v) (Fin_app mk6 _ (Fin_pow n v Hv))).
Qed.
Theorem memoA_next NAx : MemoAf p' KAn KBn gAn' NAx.
Proof.
  intros n v Hv _. apply progress_evstep. rewrite SpQ.
  exact (runA_next ([S0]^^n *> v) (Fin_pow n v Hv)).
Qed.
Theorem memoB0_next NB0 : (HBn <= NB0)%nat -> MemoB0f p' KAn KBn gAn' gBn' NB0.
Proof.
  intros HN n v Hv Hn. apply progress_evstep. fold HBn.
  pose proof (runB_next ([S0]^^(n - HBn) *> v) (Fin_pow _ v Hv)) as R.
  assert (E : forall a b, [S0]^^a *> [S0]^^b *> v = [S0]^^(a + b) *> v)
    by (intros a b; rewrite lpow_add, Str_app_assoc; reflexivity).
  rewrite !E in R.
  assert (HgH : (gBn' <= HBn)%nat).
  { pose proof HBn_val as EH. unfold gBn'.
    pose proof HzB2. lia. }
  replace (HBn + (n - HBn))%nat with n in R by (clear - HN Hn;lia).
  replace (gBn' + (n - HBn))%nat with (n - (HBn - gBn'))%nat in R by lia.
  exact R.
Qed.
Theorem memo_next :
  Forall (le 2%nat) KAn /\ Forall (le 2%nat) KBn /\
  (forall NAx, MemoAf p' KAn KBn gAn' NAx) /\ (forall NBx, MemoBf p' KAn KBn gAn' gBn' NBx) /\
  (forall NB0, (HBn <= NB0)%nat -> MemoB0f p' KAn KBn gAn' gBn' NB0) /\
  Z.of_nat HBn = 2 ^ muZ Q + 1200 * Z.of_nat (Lp m) + 676.
Proof using All.
  split; [exact KAn_ge2|]. split; [exact KBn_ge2|]. split; [exact memoA_next|]. split; [exact memoB_next|].
  split; [exact memoB0_next | exact HBn_val].
Qed.
End Next.
End lin3e67_next.
