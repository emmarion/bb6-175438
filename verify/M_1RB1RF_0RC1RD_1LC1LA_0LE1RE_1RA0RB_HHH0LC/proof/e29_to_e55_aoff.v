(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e15_to_e17_bval e19_to_e29_pass e22_aend_to_aend
 e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e29_stop.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d28_dd lin3r19_jump lin3r20_round lin3r20_jumpc
 lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ddj lin3e17_bval lin3e19_can lin3e22_climb lin3e22_aend.
Lemma Kc_tf P : (Kc (FO P t1) (regN true) - Kc (FO P t1) (regN false) = Z.of_N (p4 (S P)))%Z.
Proof.
  unfold Kc, offR. cbn [isOdd levF regN N.eqb Pos.eqb]. pose proof (six_LpN P). lia.
Qed.
Lemma fex_NF w : NF w -> fex w = 0.
Proof. intro H. pose proof (fex_app w [] H) as E. rewrite app_nil_r in E. cbn [fex] in E. lia. Qed.
Lemma Ev_snocD X : NF X -> Ev (X ++ [pD]) = (4 * Ev X)%Z.
Proof.
  intro HX. assert (HZn : NF (X ++ [pD])) by (apply NF_app; split; [exact HX | repeat constructor]).
  rewrite (Ev_NF _ HZn), (Ev_NF _ HX), Tv_app. change (Tv [pD]) with 0. change (4 ^ N.of_nat (length [pD])) with 4. lia.
Qed.
(* The zero-gap marker adds a D. Count the head digit on both sides:
   keeping it gives the four-cell gain, changing 0 to 1 gives three. *)
Theorem mark_zero P a b w X G (h n : nat) : okG w -> length w = P -> (1 <= P)%nat -> 1 <= idx w ->
  1 <= G -> (4 <= h)%nat -> NF X -> okW X -> length X = P ->
  (Ev w + Kc (FO P t1) (regN a) - (Ev X + Kc (FO P t1) (regN b)) = Z.of_N G)%Z ->
  okG (X ++ [pD]) /\ 1 <= idx (X ++ [pD]) /\ Ev (X ++ [pD]) = (4 * Ev X)%Z /\
  exists n', N.of_nat n' + cellsW (X ++ [pD]) + regN b = N.of_nat n + cellsW w + G + 4 + regN a /\
    forall l rr, cfgR l n (reg a w) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^h *> rr) -[tm]->+
      cfgR l n' (reg b (X ++ [pD])) (tc t1 *> [S0]^^(h - 4) *> rr).
Proof.
  intros Hw Lw HP H1 HG Hh HX HokX LX HE.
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
  destruct (wjump_heads P a b w X G G Hw HGX Lw LX H1 H1X HE ltac:(lia) (N.le_refl _)) as (j & _ & Q & Jump).
  exists (3 + (3 * N.to_nat j + n))%nat. split.
  { rewrite cellsW_app. change (cellsW [pD]) with 1. lia. }
  intros l rr. specialize (Jump l n (mk6 *> [S0]^^h *> rr)). rewrite N.sub_diag in Jump.
  assert (ER : rnd (X ++ [pC]) = (X ++ [pD], false, true)) by (unfold rnd; apply (rndc_NF_nc X HX); reflexivity).
  pose proof (bridge [hdd b] (X ++ [pC]) t1 (hdd_le b) (or_intror eq_refl)) as HB. rewrite ER in HB.
  assert (EX : enc (2 :: [hdd b] ++ dg (X ++ [pC]) ++ [0])%nat = reg b X ++ [T0; T0]).
  { unfold reg. rewrite dg_app. cbn [dg pdig]. change (2 :: [hdd b] ++ ?a)%nat with ((2 :: [hdd b]) ++ a)%nat.
    rewrite !enc_app. cbn [enc dt repeat app]. rewrite <- !app_assoc. reflexivity. }
  rewrite EX in HB. cbn [addLast] in HB.
  eapply evstep_progress_trans; [exact Jump|].
  replace h with (4 + (h - 4))%nat at 1 by lia. rewrite lpow_add, Str_app_assoc.
  exact (t1_g0_round _ _ _ _ l (3 * N.to_nat j + n) ([S0]^^(h - 4) *> rr) HB).
Qed.
End lin3e29_stop.

Module lin3e55_aoff.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3d25_train lin3d28_dd lin3d31_child lin3r13_psi lin3s7_blk
 lin3r20_round lin3r20_jumpc lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_law lin3e17_ddj lin3e17_bval lin3m2_ahalf
 lin3e22_climb lin3e22_aend lin3e29_stop lin3e29_pass.
Import lin3e19_cert lin3e19_can lin3c2_phi lin3e21_chk lin3e13_turn.
Theorem registerE_pass PE g V B jp Pm l R X :
  (PE = S (S Pm)) -> (1 <= Pm)%nat -> debB Pm = true ->
  passWindow PE jp (V - (Z.of_N g - 4)) g = true ->
  atRegisterE PE g V B l (WOv (S Pm) *> [S0]^^(debc Pm) *> R) X ->
  let wJ := lowW (Z.to_N (V - (Z.of_N g - 4))) PE in
  exists s K' cnt, stk (dg wJ) = s :: K' /\
    (Z.of_nat cnt + Z.of_N (cellsW wJ) = B + Z.of_N g + 6)%Z /\
    X -[tm]->+ cfgR (ls l (lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3%nat]) ++ [O; cnt]))
      2 (enc (phiO Pm (2 * Lp Pm - 2))) R.
Proof.
  intros E HP HD H (w & n & Hw & L & EV & C & Run) wJ.
  destruct (passWindow_ok _ _ _ _ H) as (Y0 & H4 & Lt & Ok & Hg).
  set (Y := (V - (Z.of_N g - 4))%Z) in *. set (rho := idx w) in *.
  destruct (okG_blk _ Hw) as (_ & Hr & _). rewrite L in Hr. fold rho in Hr.
  pose proof (deb_dsweep Pm HD) as Sweep.
  rewrite (WOv_D7 (S Pm)) in Run. rewrite (Vpl_head Pm HP) in Sweep, Run.
  assert (EY : (Z.of_N (Z.to_N Y) = psi (FE PE tE) rho - Z.of_N (g - 4) + (4 * Z.of_nat PE + 8))%Z).
  { unfold rho. rewrite Z2N.id by exact Y0. rewrite (psiE_G _ w Hw L). unfold Y. lia. }
  destruct (pass_numE PE rho (g - 4) (Z.to_N Y) l n _ _ _ R ltac:(lia) ltac:(lia) ltac:(lia)
    EY H4 Lt Ok Sweep) as (Hle & s & K' & Es & Last).
  fold wJ in Hle, Es, Last. exists s,K', (3 + (3 * N.to_nat (rho - valW wJ) + n))%nat.
  split; [exact Es|]. split.
  - pose proof (idx3 _ (okG_fex _ Hw)) as I. rewrite L, EV in I. fold rho in I.
    pose proof (NF_lowW (Z.to_N Y) PE) as Nf. fold wJ in Nf.
    pose proof (idx3 _ (okG_fex _ (okW_okG _ Ok))) as J. fold wJ in J.
    assert (LJ : length wJ = PE) by apply lowW_length.
    assert (EvJ : Ev wJ = Y).
    { rewrite (Ev_NF _ Nf). pose proof (Tv_lowW (Z.to_N Y) PE) as T. fold wJ in T.
      rewrite H4, (N.mod_small _ _ Lt) in T. clear - T Y0. lia. }
    unfold idx in J. rewrite (fex_NF _ Nf), N.sub_0_r, LJ, EvJ in J. clear - C I J Hle Hg Y. unfold Y in *. lia.
  - exact (progress_trans _ _ _ _ Run Last).
Qed.
End lin3e55_aoff.
