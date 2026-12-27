(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d28_to_d44_partial d31_to_e16_pi d40_to_r20_jumpc
 e12_to_e17_bval e17_to_e19_step e19_chain_to_chain e22_aend_to_aend m1_to_m2_reent.
From L3 Require lin3e29_pass.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e29_stop.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d28_dd lin3r19_jump lin3r20_round lin3r20_jumpc
 lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ddj lin3e17_bval lin3e19_can lin3e22_climb lin3e22_aend.
Lemma stOf_tf P a b : stOf P true a = a + LpN P + 1 /\ stOf P false b = b + 1.
Proof. unfold stOf, offR. cbn [isOdd levF regN N.eqb Pos.eqb]. split; lia. Qed.
Lemma Kc_tf P : (Kc (FO P t1) (regN true) - Kc (FO P t1) (regN false) = Z.of_N (p4 (S P)))%Z.
Proof.
  unfold Kc, offR. cbn [isOdd levF regN N.eqb Pos.eqb]. pose proof (six_LpN P). lia.
Qed.
Theorem wjumpX P w X D G l n rr : okG w -> okG X -> length w = P -> length X = P -> 1 <= idx w -> 1 <= idx X ->
  (Ev w + Z.of_N (p4 (S P)) - Ev X = Z.of_N D)%Z -> D <= G ->
  idx X < LpN P /\
  cfgR l n (reg true w) (tc t1 *> [S0]^^(N.to_nat G) *> rr) -[tm]->*
  cfgR l (3 * N.to_nat (idx w + LpN P - idx X) + n) (reg false X) (tc t1 *> [S0]^^(N.to_nat (G - D)) *> rr).
Proof.
  intros Hw HX Lw LX H1 H1X HE HG.
  set (F := FO P t1). assert (HF : famOK F) by (right; reflexivity).
  destruct (okG_blk w Hw) as (_ & Hlt & _). rewrite Lw in Hlt.
  destruct (okG_blk X HX) as (_ & HltX & _). rewrite LX in HltX.
  split; [exact HltX|].
  destruct (stOf_spec P true (idx w) Hlt H1) as (_ & _ & _ & Hm).
  pose proof (stOf_psi_G P true w Hw Lw H1) as Pw. pose proof (stOf_psi_G P false X HX LX H1X) as PX.
  pose proof (Kc_tf P) as EK. destruct (stOf_tf P (idx w) (idx X)) as [S1 S2].
  set (k := idx w + LpN P - idx X).
  assert (Esk : stOf P true (idx w) - k = stOf P false (idx X)) by (unfold k; lia).
  assert (Hk : k <= stOf P true (idx w)) by (unfold k; lia).
  pose proof (used_psi F (stOf P true (idx w)) k HF Hm Hk) as Hu. rewrite Esk in Hu. fold F in Pw, PX, EK.
  assert (Hused : usedFN F (stOf P true (idx w)) k = D) by lia.
  destruct (phi_jump_N F (stOf P true (idx w)) k G l n rr HF Hm Hk ltac:(lia)) as (t & _ & Rj).
  rewrite Esk, Hused in Rj.
  destruct (reg_phi P true w Hw Lw H1) as [E1 E2]. destruct (reg_phi P false X HX LX H1X) as [E3 E4].
  fold F in E1, E2, E3, E4. rewrite E1, E2, E3, E4 in Rj.
  apply multistep_evstep_iff. exists t. exact Rj.
Qed.
Lemma fex_NF w : NF w -> fex w = 0.
Proof. intro H. pose proof (fex_app w [] H) as E. rewrite app_nil_r in E. cbn [fex] in E. lia. Qed.
Lemma Ev_snocD X : NF X -> Ev (X ++ [pD]) = (4 * Ev X)%Z.
Proof.
  intro HX. assert (HZn : NF (X ++ [pD])) by (apply NF_app; split; [exact HX | repeat constructor]).
  rewrite (Ev_NF _ HZn), (Ev_NF _ HX), Tv_app. change (Tv [pD]) with 0. change (4 ^ N.of_nat (length [pD])) with 4. lia.
Qed.
Theorem markX0 P w X G (h : nat) l n rr : okG w -> length w = P -> (2 <= P)%nat -> 1 <= idx w ->
  1 <= G -> (4 <= h)%nat -> NF X -> okW X -> length X = P ->
  (Ev w + Z.of_N (p4 (S P)) - Ev X = Z.of_N G)%Z ->
  okG (X ++ [pD]) /\ 1 <= idx (X ++ [pD]) /\ Ev (X ++ [pD]) = (4 * Ev X)%Z /\
  exists n', N.of_nat n' + cellsW (X ++ [pD]) = N.of_nat n + cellsW w + G + 3 /\
    cfgR l n (reg true w) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^h *> rr) -[tm]->+
    cfgR l n' (reg false (X ++ [pD])) (tc t1 *> [S0]^^(h - 4) *> rr).
Proof.
  intros Hw Lw HP H1 HG Hh HX HokX LX HE.
  assert (I3 := idx3 w (okG_fex w Hw)). rewrite Lw in I3.
  pose proof (six_LpN P) as E6.
  pose proof (okW_okG X HokX) as HGX.
  assert (HXne : X <> []) by (intro E; rewrite E in LX; cbn in LX; lia).
  assert (H1X : 1 <= idx X).
  { unfold idx. rewrite (fex_NF X HX). pose proof (lin3e19_head.valW_NF_pos X HX HXne). lia. }
  assert (HZn : NF (X ++ [pD])) by (apply NF_app; split; [exact HX | repeat constructor]).
  assert (HokZ : okW (X ++ [pD])) by (exact (okW_snocD X 1 HX HokX)).
  split; [exact (okW_okG _ HokZ)|].
  split.
  { unfold idx. rewrite (fex_NF _ HZn).
    pose proof (lin3e19_head.valW_NF_pos (X ++ [pD]) HZn ltac:(destruct X; discriminate)). lia. }
  split.
  { exact (Ev_snocD X HX). }
  destruct (wjumpX P w X G G l n (mk6 *> [S0]^^h *> rr) Hw HGX Lw LX H1 H1X HE ltac:(lia)) as [Hlt Rj].
  rewrite N.sub_diag in Rj.
  assert (ER : rnd (X ++ [pC]) = (X ++ [pD], false, true)) by (unfold rnd; apply (rndc_NF_nc X HX); reflexivity).
  pose proof (bridge [hdd false] (X ++ [pC]) t1 (hdd_le false) (or_intror eq_refl)) as HB. rewrite ER in HB.
  assert (EX : enc (2 :: [hdd false] ++ dg (X ++ [pC]) ++ [0])%nat = reg false X ++ [T0; T0]).
  { unfold reg. rewrite dg_app. cbn [dg pdig]. change (2 :: [hdd false] ++ ?a)%nat with ((2 :: [hdd false]) ++ a)%nat.
    rewrite !enc_app. cbn [enc dt repeat app]. rewrite <- !app_assoc. reflexivity. }
  rewrite EX in HB. cbn [addLast] in HB.
  pose proof (t1_g0_round _ _ _ _ l (3 * N.to_nat (idx w + LpN P - idx X) + n) ([S0]^^(h - 4) *> rr) HB) as Rc.
  assert (I3X := idx3 X (okG_fex X HGX)). rewrite LX in I3X.
  exists (3 + (3 * N.to_nat (idx w + LpN P - idx X) + n))%nat. split.
  - rewrite cellsW_app'. change (cellsW [pD]) with 1. lia.
  - eapply evstep_progress_trans; [exact Rj|].
    replace h with (4 + (h - 4))%nat at 1 by lia. rewrite lpow_add, Str_app_assoc. exact Rc.
Qed.
Definition StopOut (p : nat) (T0 : Z) (w : list ps) (G : N) (n : nat) (g : N) (l rr : side) : Prop :=
  exists u nE,
    NF u /\ length u = (2 * p - 1)%nat /\ okG (wEof false u) /\
    Ev (u ++ [pB; pDp; pB]) = absT (4 * T0 - 8) (6 * LpN p - 4) (dtsN p) /\
    nE + cellsW (wEof false u) = N.of_nat n + cellsW w + G + 3 + absQ (6 * LpN p - 4) (dtsN p) + 8 /\
    cfgR l n (reg true w)
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN (S p))) (Dd *> [S0]^^(N.to_nat g) *> rr))
      -[tm]->+
    cfgR l (N.to_nat nE) (enc (fst (phiFN (FE (2 * p + 5) tE) (idx (wEof false u))))) (tc tE *> [S0]^^(N.to_nat (g - 4)) *> rr).
Section Tail.
Variables (p k0 jw : nat) (x' : N).
Hypothesis Hk0 : (2 <= k0)%nat.
Hypothesis Hkj : (k0 <= jw)%nat.
Hypothesis Hp : (2 * k0 + jw <= p)%nat.
Hypothesis Hsz : 4 * N.of_nat (S (S p) + p) + 7 <= p4 k0.
Hypothesis Hx4 : x' mod 4 = 0.
Hypothesis Hxlt : x' < 10 * p4 (S p).
Hypothesis Hdj : (x' / p4 jw) mod 4 <> 3.
Hypothesis Hwj : okW (lowW x' jw).
Theorem stop_tail Z1 (n1 : nat) g l rr :
  okG Z1 -> length Z1 = S (S p) -> 1 <= idx Z1 -> 4100 <= g ->
  (Ev Z1 - Z.of_N (6 * LpN p - 6) = Z.of_N (x' + 2 * p4 (S p) + p4 (S (S p))))%Z ->
  exists u nE,
    NF u /\ length u = (2 * p - 1)%nat /\ okG (wEof false u) /\
    Ev (u ++ [pB; pDp; pB]) = absT (Ev Z1) (6 * LpN p - 4) (dtsN p) /\
    nE + cellsW (wEof false u) = N.of_nat n1 + cellsW Z1 + absQ (6 * LpN p - 4) (dtsN p) + 8 /\
    cfgR l n1 (reg false Z1)
      (tc t1 *> [S0]^^(N.to_nat (6 * LpN p - 4)) *> trainR (map N.to_nat (dtsN p)) (Dd *> [S0]^^(N.to_nat g) *> rr))
      -[tm]->+
    cfgR l (N.to_nat nE) (enc (fst (phiFN (FE (2 * p + 5) tE) (idx (wEof false u))))) (tc tE *> [S0]^^(N.to_nat (g - 4)) *> rr).
Proof using Hk0 Hkj Hp Hsz Hx4 Hxlt Hdj Hwj.
  intros KZ1 LZ1 IZ1 Hg ET.
  assert (Hp1 : (5 <= p)%nat) by (clear - Hdj Hk0 Hkj Hp; lia).
  pose proof (p4_pos p) as Hpp.
  assert (HL5 : 5 <= LpN p) by (destruct p as [|q]; [(clear - Hp1; lia)|]; rewrite LpN_S; pose proof (LpN_pos q); (clear - H Hdj Hp1; lia)).
  set (T1 := x' + 2 * p4 (S p) + p4 (S (S p))) in *.
  assert (HS : ClimbAt p (S (S p)) x' 0 p (S (S p)) T1).
  { pose proof Hxlt as Hx2. unfold ClimbAt, T1. rewrite !pow4_S in *. change (p4 0) with 1.
    split; [clear; lia|]. split; [clear; lia|]. split; [clear - Hx2 Hpp; lia|]. exists 0, 1. clear; lia. }
  destruct (climb_from p (S (S p)) k0 jw 0 x' ltac:((clear - Hk0; lia)) Hkj Hp ltac:((clear - HL5 Hdj Hk0 Hp Hp1; lia)) Hsz Hx4 Hdj
              ltac:(cbn [N.of_nat]; rewrite N.pow_0_r, N.mul_1_l, Nat.add_0_r; exact Hwj)
              0 p (S (S p)) T1 HS ltac:(unfold T1; rewrite !pow4_S; clear; lia) ltac:((clear; lia)) ltac:((clear - Hdj Hkj Hp Hp1; lia))) as [HC (u0 & Hu0 & EZ)].
  assert (ET1 : (Ev Z1 - Z.of_N (6 * LpN p - 4 - 2) = Z.of_N T1)%Z).
  { replace (6 * LpN p - 4 - 2) with (6 * LpN p - 6) by (clear - HL5 Hdj Hp1; lia). exact ET. }
  pose proof (abs_CL p (S (S p)) T1 Z1 (6 * LpN p - 4) ltac:((clear - Hp1; lia)) ltac:((clear - Hp1; lia)) ltac:((clear - ET ET1 HL5 Hdj Hp1 T1; lia)) ET1 HC) as HA. rewrite EZ in HA.
  destruct (abs_run _ _ _ _ _ _ HA false l n1 (Dd *> [S0]^^(N.to_nat g) *> rr) KZ1 LZ1 ltac:((clear - Hp1; lia)) IZ1)
    as (KZ & LZ & IZ & EvZ & n2 & Q2 & R2).
  rewrite dtsN_length in LZ.
  set (u := u0 ++ repCA (k0 - 1)) in *.
  assert (Lu : length u = (2 * p - 1)%nat) by (rewrite length_app in LZ; cbn [length] in LZ; (clear - LZ T1 u; lia)).
  assert (Hu : NF u) by (apply NF_app; split; [exact Hu0 | apply NF_repCA]).
  assert (HE : okG (wEof false u)).
  { unfold u. replace (k0 - 1)%nat with (S (k0 - 2)) by (clear - Hk0 T1; lia). apply okG_wE; [exact Hu0|].
    unfold u in Lu. rewrite length_app, repCA_length in Lu.
    pose proof (LpN_ge (2 * (k0 - 2) + 6)) as B1.
    assert (Hle : (k0 <= 2 * (k0 - 2) + 6)%nat) by (clear - T1; lia).
    pose proof (p4_le k0 (2 * (k0 - 2) + 6)%nat Hle) as B2.
    assert (N.of_nat (length u0 + 2) <= N.of_nat (S (S p) + p)) by (clear - Lu T1; lia). clear - B1 B2 H Hsz. lia. }
  assert (Hn2 : 62 <= N.of_nat n2).
  { pose proof (cellsW_le3 (u ++ [pB; pDp; pB])) as B. rewrite LZ in B.
    rewrite (absQ_G p _ ltac:((clear - Hp1; lia))) in Q2. pose proof (qK_ge (p - 1)) as B2.
    assert (Hle : (k0 <= p - 1)%nat) by (clear - ET ET1 HL5 Hdj Hkj Hp Hp1 T1; lia). pose proof (p4_le k0 (p - 1)%nat Hle) as B3.
    clear - B B2 B3 Q2 Hsz. lia. }
  pose proof (e17_ddj_iter false u g l (N.of_nat n2) rr Hu HE Hn2 Hg) as R3.
  rewrite Nat2N.id in R3. replace (length u + 6)%nat with (2 * p + 5)%nat in R3 by (clear - Hp1 Lu T1 u; lia).
  exists u, (N.of_nat n2 + 9).
  split; [exact Hu|]. split; [exact Lu|]. split; [exact HE|]. split; [exact EvZ|]. split.
  - pose proof (cells_wE false u Hu) as EC. cbn [hdd] in EC. clear - EC Q2. lia.
  - eapply evstep_progress_trans; [exact R2|]. exact R3.
Qed.
End Tail.
Lemma okW_T0 p jw k0 (y : N) : (1 <= jw)%nat -> (jw <= p)%nat -> (k0 <= jw)%nat ->
  4 * N.of_nat (S p) + 7 <= p4 k0 -> (y / p4 jw) mod 4 <> 3 -> okW (lowW y jw) ->
  okW (lowW (y + 2 * p4 (S p)) (S p)).
Proof.
  intros Hj Hjp Hkj Hsz Hdj Hwj.
  assert (Esp : 2 * p4 (S p) = 2 * p4 (S p - S jw) * p4 (S jw)).
  { rewrite <- N.mul_assoc, <- p4_add. f_equal. f_equal. f_equal. lia. }
  apply (okW_low _ (S p) jw Hj ltac:(lia)).
  - rewrite Esp, (pow4_S jw).
    replace (2 * p4 (S p - S jw) * (4 * p4 jw)) with (2 * p4 (S p - S jw) * 4 * p4 jw) by lia.
    rewrite N.div_add by (pose proof (p4_pos jw); lia). rewrite N.Div0.mod_add. exact Hdj.
  - rewrite lin3r20_jumpc.lowW_mod, Esp, N.Div0.mod_add, <- lin3r20_jumpc.lowW_mod. exact Hwj.
  - pose proof (p4_le k0 jw Hkj) as Hm. clear - Hm Hsz. lia.
Qed.
Section Stop.
Variables (p k0 jw : nat).
Hypothesis Hk0 : (2 <= k0)%nat.
Hypothesis Hkj : (k0 <= jw)%nat.
Hypothesis Hp : (2 * k0 + jw <= p)%nat.
Hypothesis Hsz : 4 * N.of_nat (S (S p) + p) + 7 <= p4 k0.
Theorem e29_stop_r0 (y : N) (jw1 : nat) w G (n : nat) g l rr :
  y mod 4 = 0 -> y + 2 < 2 * p4 (S p) -> (k0 <= jw1)%nat -> (jw1 <= p)%nat ->
  (y / p4 jw1) mod 4 <> 3 -> okW (lowW y jw1) ->
  ((4 * y + 8) / p4 jw) mod 4 <> 3 -> okW (lowW (4 * y + 8) jw) ->
  okG w -> length w = S p -> 1 <= idx w -> 1 <= G -> 4100 <= g ->
  (Ev w + Z.of_N (p4 (S (S p))) - Z.of_N G = Z.of_N (y + 2 * p4 (S p)))%Z ->
  StopOut p (Z.of_N (y + 2 * p4 (S p)) + 2) w G n g l rr.
Proof using Hk0 Hkj Hp Hsz.
  intros Hy4 Hylt Hkj1 Hj1p Hdj Hwj Hdj' Hwj' Hw Lw H1 HG Hg ET.
  set (Tx := y + 2 * p4 (S p)) in *.
  pose proof (p4_pos p) as Hpp.
  assert (HL5 : 5 <= LpN p) by (destruct p as [|q]; [(clear - Hdj Hdj' Hk0 Hkj Hp; lia)|]; rewrite LpN_S; pose proof (LpN_pos q); (clear - H Hdj Hdj'; lia)).
  pose proof (six_LpN p) as E6.
  assert (T4 : Tx mod 4 = 0).
  { unfold Tx. rewrite (pow4_S p). replace (y + 2 * (4 * p4 p)) with (y + 2 * p4 p * 4) by (clear; lia).
    rewrite N.Div0.mod_add. exact Hy4. }
  assert (Tlt : Tx < p4 (S (S p))) by (unfold Tx; rewrite (pow4_S (S p)); (clear - Hylt; lia)).
  pose proof (okW_T0 p jw1 k0 y ltac:((clear - Hk0 Hkj1; lia)) Hj1p Hkj1 ltac:((clear - Hsz; lia)) Hdj Hwj) as Hok0. fold Tx in Hok0.
  set (X := lowW Tx (S p)) in *.
  assert (HX : NF X) by apply NF_lowW. assert (LX : length X = S p) by apply lowW_length.
  assert (EvX : Ev X = Z.of_N Tx).
  { rewrite (Ev_NF X HX). pose proof (Tv_lowW Tx (S p)) as E. fold X in E.
    rewrite T4, (N.mod_small _ _ Tlt) in E. (clear - E Hdj Hdj' Tx X; lia). }
  unfold StopOut. change (dtsN (S p)) with (6 * lin3e0_fastphi.LpF p :: dtsN p). rewrite lin3e0_fastphi.LpF_eq. cbn [map trainR].
  destruct (markX0 (S p) w X G (N.to_nat (6 * LpN p)) l n
              (trainR (map N.to_nat (dtsN p)) (Dd *> [S0]^^(N.to_nat g) *> rr))
              Hw Lw ltac:((clear - Hk0 Hp; lia)) H1 HG ltac:((clear - HL5; lia)) HX Hok0 LX ltac:(rewrite EvX; (clear - ET Tx; lia))) as (KZ1 & IZ1 & EZ1 & n1 & Q1 & R1).
  assert (LZ1 : length (X ++ [pD]) = S (S p)) by (rewrite length_app, LX; cbn [length]; (clear; lia)).
  assert (Hx'lt : 4 * y + 8 < 10 * p4 (S p)) by (clear - Hylt; lia).
  assert (Hx'4 : (4 * y + 8) mod 4 = 0).
  { replace (4 * y + 8) with ((y + 2) * 4) by (clear; lia). apply N.Div0.mod_mul. }
  assert (ETl : (Ev (X ++ [pD]) - Z.of_N (6 * LpN p - 6) = Z.of_N (4 * y + 8 + 2 * p4 (S p) + p4 (S (S p))))%Z).
  { rewrite EZ1, EvX. unfold Tx. rewrite !pow4_S in *. (clear - E6 HL5 Tx; lia). }
  destruct (stop_tail p k0 jw (4 * y + 8) Hk0 Hkj Hp Hsz Hx'4 Hx'lt Hdj' Hwj' (X ++ [pD]) n1 g l rr KZ1 LZ1 IZ1 Hg ETl)
    as (u & nE & Hu & Lu & HE & EvZ & QE & R2).
  exists u, nE. split; [exact Hu|]. split; [exact Lu|]. split; [exact HE|]. split.
  - rewrite EvZ, EZ1, EvX. f_equal. (clear - Tx; lia).
  - split; [clear - QE Q1; lia|].
    eapply progress_trans; [exact R1|].
    replace (N.to_nat (6 * LpN p) - 4)%nat with (N.to_nat (6 * LpN p - 4)) by (clear; lia). exact R2.
Qed.
End Stop.
Theorem stop_value p (T0 : Z) u : (1 <= p)%nat -> NF u -> length u = (2 * p - 1)%nat ->
  Ev (u ++ [pB; pDp; pB]) = absT (4 * T0 - 8) (6 * LpN p - 4) (dtsN p) ->
  (15 * Ev (wEof false u) = 65536 * 16 ^ Z.of_nat p - 1920 * 4 ^ Z.of_nat p * T0 - 76)%Z.
Proof.
  intros Hp Hu Lu EZ.
  pose proof (Ev_wE false u Hu) as EE. rewrite EZ in EE.
  pose proof (absT_closed p (4 * T0 - 8) (6 * LpN p - 4) Hp) as EA.
  assert (HL5 : 5 <= LpN p) by (destruct p as [|q]; [lia|]; rewrite LpN_S; pose proof (LpN_pos q); lia).
  pose proof (six_LpN p) as E6.
  rewrite Lu in EE. replace (S (2 * p - 1)) with (2 * p)%nat in EE by lia.
  assert (E2 : (4 ^ Z.of_nat (2 * p) = 16 ^ Z.of_nat p)%Z).
  { replace (Z.of_nat (2 * p)) with (2 * Z.of_nat p)%Z by lia. rewrite Z.pow_mul_r by lia. reflexivity. }
  assert (E3 : (Z.of_N (6 * LpN p - 4 - 2) = 2 * (4 * 4 ^ Z.of_nat p) - 8)%Z).
  { rewrite pow4_S in E6. assert (Z.of_N (p4 p) = 4 ^ Z.of_nat p)%Z by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity). lia. }
  rewrite E2 in EE. rewrite E3 in EA. cbn [hdd] in EE. rewrite (p16 p) in *.
  set (a := (4 ^ Z.of_nat p)%Z) in *. set (A := absT (4 * T0 - 8) (6 * LpN p - 4) (dtsN p)) in *.
  clearbody a A. clear - EE EA.
  set (aT := (a * T0)%Z) in *.
  replace (15 * a * (4 * T0 - 8 - (2 * (4 * a) - 8)))%Z with (60 * aT - 120 * (a * a))%Z in EA by (unfold aT; ring).
  replace (1920 * a * T0)%Z with (1920 * aT)%Z by (unfold aT; ring).
  set (aa := (a * a)%Z) in *. clearbody aT aa. lia.
Qed.
End lin3e29_stop.

Module lin3e29_first.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d25_train lin3d28_dd lin3d31_child lin3r13_psi lin3s7_blk
 lin3r20_round lin3r20_jumpc lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ddj lin3e29_stop lin3e29_pass.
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
  pose proof (phiFN_eq (FE PE tE) (N.to_nat rho)) as EP. rewrite N2Nat.id in EP. rewrite EP. cbn [phiF fst].
  pose proof (usedFN_eq (FE PE tE) (N.to_nat rho) (N.to_nat rho)) as EU. rewrite N2Nat.id in EU.
  assert (Hr' : (N.to_nat rho < Lp PE)%nat) by (rewrite LpN_eq in Hlt; lia).
  pose proof (lin3m2_ahalf.bc_ovf_x PE (N.to_nat rho) l K (N.to_nat nE)
                (Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (lin3m2_ahalf.cOv PE))) rr Hr') as R2.
  replace (usedF (FE PE tE) (N.to_nat rho) (N.to_nat rho) + lin3m2_ahalf.cOv PE
           + Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (lin3m2_ahalf.cOv PE)))%nat
    with (N.to_nat (g - 4)) in R2 by (unfold life in *; (clear - EU Hp Hroom PE V3 rho;lia)).
  exact R2.
Qed.
End lin3e29_first.

Module lin3e55_aoff.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d25_train lin3d28_dd lin3d31_child lin3r13_psi lin3s7_blk
 lin3r20_round lin3r20_jumpc lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_law lin3e17_ddj lin3e17_bval lin3m2_ahalf
 lin3e22_climb lin3e22_aend lin3e29_stop lin3e29_pass.
Definition AOffOut (q M : nat) (hb : bool) (w : list ps) (G : N) (n : nat) (g : N) (l rr : side) : Prop :=
  exists u nE,
    NF u /\ length u = (M + q - 3)%nat /\ okG (wEof hb u) /\
    Ev (u ++ [pB; pDp; pB]) = absT (Ev w) G (dtsN q) /\
    nE + cellsW (wEof hb u) = N.of_nat n + cellsW w + absQ G (dtsN q) + 7 + N.of_nat (hdd hb) /\
    cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN q)) (Dd *> [S0]^^(N.to_nat g) *> rr))
      -[tm]->+
    cfgR l (N.to_nat nE) (enc (fst (phiFN (FE (M + q + 3) tE) (idx (wEof hb u))))) (tc tE *> [S0]^^(N.to_nat (g - 4)) *> rr).
Section Off.
Variables (q M k0 jw : nat) (x m : N).
Hypothesis Hk0 : (2 <= k0)%nat.
Hypothesis Hkj : (k0 <= jw)%nat.
Hypothesis Hq : (2 * k0 + jw <= q)%nat.
Hypothesis HjM : (jw <= M)%nat.
Hypothesis Hsz : 4 * N.of_nat (M + q) + 7 <= p4 k0.
Hypothesis Hx4 : x mod 4 = 0.
Hypothesis Hdj : (x / p4 jw) mod 4 <> 3.
Hypothesis Hwj : okW (lowW x jw).
Hypothesis Hlo : p4 M + p4 q <= x + 2 * p4 (S q) + p4 (S (S q)) * m.
Hypothesis Hhi : x + 2 * p4 (S q) + p4 (S (S q)) * m < p4 (S M).
Theorem aoff hb w G (n : nat) g l rr : okG w -> length w = M -> 1 <= idx w -> 6 <= G -> 4100 <= g ->
  (Ev w - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S q) + p4 (S (S q)) * m))%Z -> AOffOut q M hb w G n g l rr.
Proof using Hk0 Hkj Hq HjM Hsz Hx4 Hdj Hwj Hlo Hhi.
  intros Hw Lw H1 HG Hg ET.
  set (T := x + 2 * p4 (S q) + p4 (S (S q)) * m) in *.
  assert (HS : ClimbAt q M x 0 q M T).
  { unfold ClimbAt, T. change (p4 0) with 1. split; [clear; lia|]. split; [clear; lia|]. split; [exact Hhi|]. exists 0, m. clear; lia. }
  destruct (climb_from q M k0 jw 0 x ltac:((clear - Hk0; lia)) Hkj Hq HjM Hsz Hx4 Hdj
              ltac:(cbn [N.of_nat]; rewrite N.pow_0_r, N.mul_1_l, Nat.add_0_r; exact Hwj)
              0 q M T HS ltac:(clear - Hlo T; subst T; lia) ltac:((clear; lia)) ltac:((clear - HG Hdj Hk0 Hkj Hq; lia))) as [HC (u0 & Hu0 & EZ)].
  pose proof (abs_CL q M T w G ltac:((clear - HG Hdj Hk0 Hkj Hq; lia)) ltac:((clear - HG Hdj HjM Hk0 Hkj; lia)) HG ET HC) as HA. rewrite EZ in HA.
  destruct (abs_run _ _ _ _ _ _ HA hb l n (Dd *> [S0]^^(N.to_nat g) *> rr) Hw Lw ltac:((clear - HG Hdj HjM Hk0 Hkj; lia)) H1)
    as (KZ & LZ & IZ & EvZ & n1 & Q & R).
  rewrite dtsN_length in LZ.
  set (u := u0 ++ repCA (k0 - 1)) in *.
  assert (Lu : length u = (M + q - 3)%nat) by (rewrite length_app in LZ; cbn [length] in LZ; (clear - HG Hdj HjM Hk0 Hkj Hq LZ u; lia)).
  assert (Hu : NF u) by (apply NF_app; split; [exact Hu0 | apply NF_repCA]).
  assert (HE : okG (wEof hb u)).
  { unfold u. replace (k0 - 1)%nat with (S (k0 - 2)) by (clear - HG Hdj Hk0 Hkj Hq; lia). apply okG_wE; [exact Hu0|].
    unfold u in Lu. rewrite length_app, repCA_length in Lu.
    pose proof (LpN_ge (2 * (k0 - 2) + 6)) as B1.
    assert (Hle : (k0 <= 2 * (k0 - 2) + 6)%nat) by (clear - HG Hdj Hk0 Lu; lia).
    pose proof (p4_le k0 (2 * (k0 - 2) + 6)%nat Hle) as B2.
    assert (N.of_nat (length u0 + 2) <= N.of_nat (M + q)) by (clear - HG Hdj HjM Hk0 Hkj Hq Lu; lia). clear - B1 B2 H Hsz. lia. }
  assert (Hn1 : 62 <= N.of_nat n1).
  { pose proof (cellsW_le3 (u ++ [pB; pDp; pB])) as B. rewrite LZ in B.
    rewrite (absQ_G q _ ltac:((clear - HG Hdj Hk0 Hkj Hq; lia))) in Q. pose proof (qK_ge (q - 1)) as B2.
    assert (Hle : (k0 <= q - 1)%nat) by (clear - HG Hdj HjM Hk0 Hkj Hq; lia). pose proof (p4_le k0 (q - 1)%nat Hle) as B3.
    assert (H4 : 4 <= N.of_nat (M + q)) by (clear - HG Hdj HjM Hk0 Hkj Hq; lia).
    clear - B B2 B3 Q Hsz H4. lia. }
  pose proof (e17_ddj_iter hb u g l (N.of_nat n1) rr Hu HE Hn1 Hg) as R3.
  rewrite Nat2N.id in R3. replace (length u + 6)%nat with (M + q + 3)%nat in R3 by (clear - HG Hdj HjM Hk0 Hkj Hq Lu u; lia).
  exists u, (N.of_nat n1 + 9).
  split; [exact Hu|]. split; [exact Lu|]. split; [exact HE|]. split; [exact EvZ|]. split.
  - pose proof (cells_wE hb u Hu) as EC. clear - EC Q. lia.
  - eapply evstep_progress_trans; [exact R|]. exact R3.
Qed.
End Off.
Definition EvEo (q M : nat) (h T0 : Z) : Z :=
  ((30720 * (h + 1) * 4 ^ Z.of_nat (M + q - 2) + 256 * 16 ^ Z.of_nat q - 480 * 4 ^ Z.of_nat q * T0 - 76) / 15)%Z.
Theorem aoff_value q M hb w u G (n : nat) nE : (1 <= q)%nat -> (3 <= M + q)%nat -> NF u ->
  length u = (M + q - 3)%nat -> okG (wEof hb u) ->
  Ev (u ++ [pB; pDp; pB]) = absT (Ev w) G (dtsN q) ->
  nE + cellsW (wEof hb u) = N.of_nat n + cellsW w + absQ G (dtsN q) + 7 + N.of_nat (hdd hb) ->
  let T0 := (Ev w - Z.of_N (G - 2))%Z in
  let h := Z.of_nat (hdd hb) in
  let PE := (M + q + 3)%nat in
  Ev (wEof hb u) = EvEo q M h T0 /\
  (5 + 3 * Z.of_N (idx (wEof hb u)) + Z.of_N nE =
   Ev (wEof hb u) + Z.of_nat n + Z.of_N (cellsW w) + Z.of_N G + Z.of_N (qK (q - 1)) + h + 2 * Z.of_nat PE + 16)%Z /\
  idx (wEof hb u) < LpN PE /\
  Z.of_N (usedFN (FE PE tE) (idx (wEof hb u)) (idx (wEof hb u))) =
    (Ev (wEof hb u) + 2 * Z.of_nat PE + Z.of_N (gB PE 0))%Z /\
  (3 * Z.of_N (idx (wEof hb u)) = Ev (wEof hb u) + Z.of_N (cellsW (wEof hb u)) + 2 * Z.of_nat PE)%Z.
Proof.
  intros Hq HMq Hu Lu HE EZ EQ T0 h PE.
  pose proof (Ev_wE hb u Hu) as EE. rewrite EZ in EE.
  pose proof (absT_closed q (Ev w) G Hq) as EA. fold T0 in EA.
  pose proof (idx3 _ (okG_fex _ HE)) as I3. rewrite wE_length, Lu in I3.
  destruct (okG_blk _ HE) as (_ & Hlt & Hb). rewrite wE_length, Lu in Hlt, Hb.
  replace (M + q - 3 + 6)%nat with PE in * by (unfold PE; lia).
  assert (V1 : (15 * Ev (wEof hb u) =
                30720 * (h + 1) * 4 ^ Z.of_nat (M + q - 2) + 256 * 16 ^ Z.of_nat q - 480 * 4 ^ Z.of_nat q * T0 - 76)%Z).
  { rewrite Lu in EE. replace (S (M + q - 3)) with (M + q - 2)%nat in EE by lia.
    fold h in EE. clearbody T0 h. clear - EE EA.
    set (a := (4 ^ Z.of_nat q)%Z) in *. set (b := (16 ^ Z.of_nat q)%Z) in *. set (c := (4 ^ Z.of_nat (M + q - 2))%Z) in *.
    set (A := absT (Ev w) G (dtsN q)) in *. set (aT := (a * T0)%Z) in *.
    replace (15 * a * T0)%Z with (15 * aT)%Z in EA by (unfold aT; ring).
    replace (480 * a * T0)%Z with (480 * aT)%Z by (unfold aT; ring).
    set (ch := (c * (h + 1))%Z) in *.
    replace (2048 * c * (h + 1))%Z with (2048 * ch)%Z in EE by (unfold ch; ring).
    replace (30720 * (h + 1) * c)%Z with (30720 * ch)%Z by (unfold ch; ring).
    clearbody a b c A aT ch. lia. }
  assert (EE' : Ev (wEof hb u) = EvEo q M h T0).
  { unfold EvEo. apply Z.div_unique_exact; [lia|]. rewrite <- V1. reflexivity. }
  split; [exact EE'|]. split.
  - rewrite (absQ_G q G Hq) in EQ. fold h. unfold PE in *. clear - I3 EQ. lia.
  - split; [exact Hlt|]. split; [rewrite (psiE_life _ _ Hlt), Hb; reflexivity|]. clear - I3. lia.
Qed.
Theorem aoff_ovf q M hb w G (n : nat) g l K rr : (1 <= q)%nat -> (3 <= M + q)%nat ->
  AOffOut q M hb w G n g (ls l K) rr ->
  let PE := (M + q + 3)%nat in
  let h := Z.of_nat (hdd hb) in
  let EvE := EvEo q M h (Ev w - Z.of_N (G - 2)) in
  let a := (EvE + Z.of_nat n + Z.of_N (cellsW w) + Z.of_N G + Z.of_N (qK (q - 1)) + h + 2 * Z.of_nat PE + 16)%Z in
  let life := (EvE + 2 * Z.of_nat PE + Z.of_N (gB PE 0))%Z in
  (life + Z.of_nat (cOv PE) + 4 <= Z.of_N g)%Z ->
  exists rho nE,
    (5 + 3 * Z.of_nat rho + Z.of_nat nE = a)%Z /\
    cfgR (ls l K) n (reg hb w)
         (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN q)) (Dd *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp (S (3 + (3 * rho + nE))))
         (WOv PE *> [S0]^^(Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (cOv PE))) *> rr).
Proof.
  intros Hq HMq (u & nE & Hu & Lu & HE & EZ & EQ & R) PE h EvE a life Hroom.
  destruct (aoff_value q M hb w u G n nE Hq HMq Hu Lu HE EZ EQ) as (V1 & V2 & Hlt & V3 & _).
  cbv zeta in V1, V2, Hlt, V3. fold h in V1, V2. fold PE in V2, Hlt, V3, R. fold EvE in V1.
  rewrite V1 in V2, V3.
  set (rho := idx (wEof hb u)) in *.
  exists (N.to_nat rho), (N.to_nat nE).
  split; [unfold a; lia|].
  eapply progress_trans; [exact R|].
  pose proof (phiFN_eq (FE PE tE) (N.to_nat rho)) as EP. rewrite N2Nat.id in EP. rewrite EP. cbn [phiF fst].
  pose proof (usedFN_eq (FE PE tE) (N.to_nat rho) (N.to_nat rho)) as EU. rewrite N2Nat.id in EU.
  assert (Hr' : (N.to_nat rho < Lp PE)%nat) by (rewrite LpN_eq in Hlt; lia).
  pose proof (bc_ovf_x PE (N.to_nat rho) l K (N.to_nat nE)
                (Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (cOv PE))) rr Hr') as R2.
  replace (usedF (FE PE tE) (N.to_nat rho) (N.to_nat rho) + cOv PE + Z.to_nat (Z.of_N g - 4 - life - Z.of_nat (cOv PE)))%nat
    with (N.to_nat (g - 4)) in R2 by (unfold life in *; lia).
  exact R2.
Qed.
Theorem aoff_pass q M hb w G (n : nat) g l c V Yr R : (1 <= q)%nat -> (3 <= M + q)%nat ->
  AOffOut q M hb w G n g l (D7 (T1 :: V) (tc tE *> [S0]^^c *> R)) ->
  let PE := (M + q + 3)%nat in
  let h := Z.of_nat (hdd hb) in
  let Y := (EvEo q M h (Ev w - Z.of_N (G - 2)) - (Z.of_N g - 4))%Z in
  (0 <= Y)%Z -> Z.to_N Y mod 4 = 0 -> Z.to_N Y < 4 ^ N.of_nat (S PE) -> okW (lowW (Z.to_N Y) PE) ->
  5 <= g -> dsweep (T1 :: V) tE = Some (Yr, tE, c) ->
  let wJ := lowW (Z.to_N Y) PE in
  exists s K' cnt, stk (dg wJ) = s :: K' /\
    (Z.of_nat cnt + Z.of_N (cellsW wJ) =
     Z.of_nat n + Z.of_N (cellsW w) + Z.of_N (absQ G (dtsN q)) + Z.of_N g + h + 6)%Z /\
    cfgR l n (reg hb w)
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN q))
         (Dd *> [S0]^^(N.to_nat g) *> D7 (T1 :: V) (tc tE *> [S0]^^c *> R)))
      -[tm]->+
    cfgR (ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3%nat]) ++ [O; cnt])) 2 Yr (tc tE *> R).
Proof.
  intros Hq HMq (u & nE & Hu & Lu & HE & EZ & EQ & R1) PE h Y HY0 HY4 HYlt HYok Hg Hd wJ.
  destruct (aoff_value q M hb w u G n nE Hq HMq Hu Lu HE EZ EQ) as (EE & _ & Hlt & _ & I3).
  cbv zeta in EE, Hlt, I3. fold h in EE. fold PE in Hlt, I3, R1.
  assert (LE : length (wEof hb u) = PE) by (rewrite wE_length, Lu; unfold PE; lia).
  set (rho := idx (wEof hb u)) in *.
  pose proof (psiE_G PE _ HE LE) as EP. fold rho in EP. rewrite EE in EP.
  assert (EY : (Z.of_N (Z.to_N Y) = psi (FE PE tE) rho - Z.of_N (g - 4) + (4 * Z.of_nat PE + 8))%Z).
  { rewrite Z2N.id by exact HY0. rewrite EP. unfold Y. lia. }
  destruct (pass_numE PE rho (g - 4) (Z.to_N Y) l (N.to_nat nE) c V Yr R ltac:(unfold PE; (clear - HMq;lia)) ltac:(clear - EE EP EY HMq HY0 HY4 Hg Hlt I3 PE Y h rho;lia) ltac:(clear - HY4 Hg PE Y;lia)
              EY HY4 HYlt HYok Hd) as (Hle & s & K' & Es & R2).
  fold wJ in Hle, Es, R2.
  exists s, K', (3 + (3 * N.to_nat (rho - valW wJ) + N.to_nat nE))%nat.
  split; [exact Es|]. split.
  - pose proof (NF_lowW (Z.to_N Y) PE) as HnJ. fold wJ in HnJ.
    pose proof (okW_okG _ HYok) as HGJ. fold wJ in HGJ.
    pose proof (idx3 _ (okG_fex _ HGJ)) as I3J. unfold idx in I3J. rewrite (fex_NF _ HnJ), N.sub_0_r in I3J.
    assert (LJ : length wJ = PE) by apply lowW_length. rewrite LJ in I3J.
    assert (EvJ : Ev wJ = Y).
    { rewrite (Ev_NF _ HnJ). pose proof (Tv_lowW (Z.to_N Y) PE) as E. fold wJ in E.
      rewrite HY4, (N.mod_small _ _ HYlt) in E. clear - E EP EY HY4 Hg PE Y h rho wJ;lia. }
    rewrite EvJ in I3J. rewrite EE in I3. unfold Y in I3J. fold h. clear - I3 I3J EQ Hle Hg. lia.
  - eapply progress_trans; [exact R1|]. exact R2.
Qed.
End lin3e55_aoff.
