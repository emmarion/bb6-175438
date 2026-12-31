(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3d14_kappa lin3e16_child.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle c2_to_c9_glue c3_to_d16_seeds d18_to_d26_hand d25_to_s5_absorb e17_to_e54_endl e19_to_e29_pass e22_aend_to_aend e54_to_e90_res
 e9_to_e16_pi lin3e17_word r_to_t_count s_frame_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e29_stop.
Import lin3t_round lin3b1_jump lin3r20_round lin3r20_jumpc lin3e9_unit lin3e15_psi lin3e22_climb.
Lemma Kc_tf P : (Kc (FO P t1) (regN true) - Kc (FO P t1) (regN false) = Z.of_N (p4 (S P)))%Z.
Proof.
  unfold Kc, offR. cbn [isOdd levF regN N.eqb Pos.eqb]. pose proof (six_LpN P). lia.
Qed.
End lin3e29_stop.

Module lin3e55_aoff.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3d31_child lin3s7_blk lin3e15_psi lin3e17_word
 lin3m2_ahalf lin3e22_aend lin3e29_pass lin3e19_land lin3e49_te lin3e16_child lin3c1_entry lin3e17_any lin3e82_word lin3e88_law lin3e90_inv
 lin3e90_pair lin3e93_hd0.
Local Open Scope nat_scope.
Local Notation q4 n := (4 ^ Z.of_nat n)%Z.
Definition lastP h := match h with 0 => pC | 1 => pD | 2 => lin3k_phi.pA | _ => pB end.
(* The head and the word that a register leaves on the left side when it reads the gap G in front of a frozen word. Its value V, less the gap, becomes
   4 V + 4, as at a marker. With a head digit V may be as low as one bank below zero. *)
Definition pushed (Hd : list nat) (G : nat) (w : list ps) : list nat * list ps :=
  let k := reads (G / 4) w in let '(v, c, _) := rndc (2 <=? G mod 4) (itw k w) in (addLast c (hdc (1 <=? cc k w) Hd), v ++ [lastP (G mod 4)]).
Theorem push P Hd w G : 1 <= P -> hok Hd = true -> w <> [] -> (0 <= Eh Hd w + q4 (S (length w)) * Z.of_nat (length Hd) - Z.of_nat G)%Z ->
  let '(Hd', U) := pushed Hd G w in
  hok Hd' = true /\ length Hd' = length Hd /\ length U = S (length w) /\ (Eh Hd' U = 4 * (Eh Hd w - Z.of_nat G) + 4)%Z /\
  (Z.of_nat (3 * reads (G / 4) w) + Z.of_N (cellsW U) + hv Hd' = Z.of_N (cellsW w) + hv Hd + Z.of_nat G)%Z /\
  forall l n r, cfgR l n (regP Hd w) ([S0]^^G *> WOv (S P) *> [S0]^^(debc P) *> r) -[tm]->+
    cfgR (ls l (stk (1 :: Hd' ++ dg U) ++ [0; 3 + (3 * reads (G / 4) w + n)])) 2 (enc (phiO P (2 * Lp P - 2))) r.
Proof.
  intros HP Hh NE V0. unfold pushed. pose proof (Nat.div_mod_eq G 4) as EG. pose proof (Nat.mod_upper_bound G 4 ltac:(lia)) as Hg.
  set (m := G / 4) in *. set (g := G mod 4) in *.
  destruct (seek_reads _ m w (Nat.lt_succ_diag_r _)) as (Rk & NoB). fold (reads m w) in *. set (k := reads m w) in *.
  pose proof (Ew_ub w) as Uw. pose proof (p4pos (S (length w))) as QP.
  destruct (runs_word k w (match Hd with [0] => true | _ => false end) NE) as (c0 & E0 & HC & EX & Run).
  { apply carries. rewrite Rk. unfold Eh in V0. destruct Hd as [|[|[|h]] [|]]; try discriminate; cbn [length hv b2z] in *; lia. }
  subst c0.
  assert (HC' : (1 <=? cc k w) = true -> Hd = [0]) by (intro Z0; specialize (HC Z0); destruct Hd as [|[|h] [|]]; congruence).
  destruct (itw_law k w) as [_ CX]. assert (C1 : cc k w <= 1) by (pose proof (carries k w (match Hd with [0] => true | _ => false end)) as T; rewrite Rk in T; unfold Eh in V0; destruct Hd as [|[|[|h]] [|]]; try discriminate; cbn [length hv b2z] in *; specialize (T ltac:(lia)); lia).
  rewrite Rk in Run, EX, CX. set (X := itw k w) in *. assert (LX : length X = length w) by apply itw_length.
  set (H1 := hdc (1 <=? cc k w) Hd) in *.
  assert (K1 : hok H1 = true /\ length H1 = length Hd /\ Eh H1 X = (Eh Hd w - Z.of_nat (4 * m))%Z /\ hv H1 = (Z.of_nat (cc k w) + hv Hd)%Z).
  { unfold H1, Eh. rewrite LX. destruct (cc k w) as [|[|]]; [| |lia]; cbn [Nat.leb] in *; [|rewrite (HC' eq_refl)]; cbn [hdc length hv b2z] in *; repeat split; first [exact Hh|lia]. }
  destruct K1 as (O1 & L1 & F1 & J1).
  destruct (rndc (2 <=? g) X) as [[Y o] e] eqn:R. destruct (rndc_law _ _ _ _ _ NoB R) as (LY & _ & EY & _ & CY).
  destruct (rndc false X) as [[Z c] f] eqn:F0.
  pose proof (Ew_ub Y) as UY. rewrite LY in UY. rewrite LX in *.
  assert (Pay : (0 <= Eh H1 X + q4 (S (length w)) * Z.of_nat (length Hd) - Z.of_nat g)%Z) by lia.
  assert (K2 : hok (addLast o H1) = true /\ length (addLast o H1) = length Hd /\
    (Ew Y - hv (addLast o H1) * q4 (S (length w)) = Eh H1 X - 4 * b2z (2 <=? g)%nat)%Z /\ (o = true -> H1 = [0]) /\ hv (addLast o H1) = (b2z o + hv H1)%Z).
  { assert (G2 : (4 * b2z (2 <=? g)%nat <= Z.of_nat g + 2 /\ b2z (2 <=? g)%nat <= Z.of_nat g)%Z) by (destruct g as [|[|[|[|]]]]; cbn [Nat.leb b2z]; lia).
    rewrite <- L1. rewrite <- L1 in Pay. unfold Eh in *. rewrite LX in *. clear - O1 Pay EY UY G2 QP. destruct (Ew_mod4 X) as [z Ez]. destruct (Ew_mod4 Y) as [y Ey]. rewrite (p4S (length w)) in *.
    destruct H1 as [|[|[|h]] [|]]; try discriminate; destruct o; cbn [addLast rev app length hv b2z] in *; repeat split; try discriminate; lia. }
  destruct K2 as (O2 & L2 & F2 & Ho & J2). split; [exact O2|]. split; [exact L2|]. split; [rewrite length_app; cbn [length]; lia|]. split.
  - unfold Eh at 1. rewrite length_app, Ew_app, LY. cbn [length Ew]. replace (length w + 1) with (S (length w)) by lia. rewrite (p4S (S (length w))).
    change (4 ^ Z.of_nat 1)%Z with 4%Z. rewrite F1 in F2. clear - F2 EG Hg. destruct g as [|[|[|[|]]]]; [| | | |lia]; cbn [lastP edg Nat.leb b2z] in *; lia.
  - split. { rewrite cellsW_app, J2, J1. clear - CX CY EG Hg. destruct g as [|[|[|[|]]]]; [| | | |lia]; destruct o; cbn [lastP cellsW ccl Nat.leb b2n b2z] in *; lia. }
    intros l n r. replace ([S0]^^G) with ([S0]^^(4 * m + g)) by (f_equal; lia). rewrite zeros_add.
    eapply evstep_progress_trans; [exact (Run false tE Hd (hok_le Hd Hh) (or_introl eq_refl) HC' l n _)|].
    pose proof (sweep_register H1 X Z c f (hok_le _ O1) NoB F0) as Sw.
    destruct (exists_last (l := addLast c (1 :: H1) ++ dg Z) ltac:(apply app_ne, addLast_ne; discriminate)) as (D0 & x & E).
    rewrite E, !stk_snoc in Sw. pose proof (debc_eq P HP) as Db. rewrite (Vpl_head P HP) in Db.
    pose proof (lin3c2_coll7 (keyE g) l (3 * k + n) (enc (H1 ++ dg X ++ [0])) _ _ _ _ _ _ _ r ltac:(unfold lin3s_frame.psweep; rewrite lin3c3_train.bodyA_enc, Sw; reflexivity) Db) as Go.
    rewrite frozen_ls', keyE_T, keyE_g in Go by lia. rewrite WOv_D7, (Vpl_head P HP).
    replace (stk (1 :: addLast o H1 ++ dg (Y ++ [lastP g])) ++ [0; 3 + (3 * k + n)]) with (lin3c9_glue.c7toks (keyE g) (x + 2) ++ stk D0 ++ [0; 3 + (3 * k + n)]); [exact Go|].
    rewrite app_assoc. f_equal.
    assert (Carry : addLast (2 <=? g) (D0 ++ [x]) = (1 :: addLast o H1) ++ dg Y).
    { rewrite <- E. replace (1 :: addLast o H1) with (addLast o (1 :: H1)) by (destruct o; [rewrite (Ho eq_refl)|]; reflexivity).
      destruct (2 <=? g); [pose proof (rndc_carry X NoB) as T; rewrite F0, R in T; exact (proj2 T (1 :: H1))|rewrite F0 in R; injection R as -> -> ->; reflexivity]. }
    rewrite dg_app. change (1 :: addLast o H1 ++ dg Y ++ dg [lastP g]) with ((1 :: addLast o H1) ++ dg Y ++ dg [lastP g]).
    rewrite app_assoc, <- Carry, addLast_snoc, <- app_assoc. unfold stk. rewrite map_app, rev_app_distr. clear - Hg.
    destruct g as [|[|[|[|]]]]; try lia; reflexivity.
Qed.
Lemma kc_left Hd U N : hok Hd = true -> Z.of_nat (kc (stk (1 :: Hd ++ dg U) ++ [0; N])) = (Z.of_nat (N + 3 * length Hd + 6 * length U + 6) + hv Hd + Z.of_N (cellsW U))%Z.
Proof.
  intro O. assert (S0 : forall D, kc (stk D) = dsum D + 3 * length D).
  { induction D as [|d D IH]; [reflexivity|]. unfold stk in *. cbn [map rev dsum length]. rewrite kc_app, IH. cbn [kc]. lia. }
  rewrite kc_app, S0. cbn [dsum length kc]. rewrite lin3d14_kappa.dsum_app, length_app, lin3d14_kappa.dg_len'. pose proof (lin3d14_kappa.dsum_dg U).
  destruct Hd as [|h [|]]; try discriminate; cbn [dsum length hv]; lia.
Qed.
(* What is known of a block: it is a row of digits that some register has pushed, and twice its weight is V. *)
Definition Row (q w : nat) (V : Z) (D : list nat) : Prop := Inv D /\ within (passes q) D /\ length D = 2 * q + 1 + w /\ (2 * fs D = V)%Z.
Lemma row_of Hd U q w V : hok Hd = true -> 1 <= q -> length Hd + 2 * length U = 2 * q + 1 + w -> w <= 1 -> (0 <= V + q4 (length U) * Z.of_nat (length Hd))%Z -> Eh Hd U = (4 * V + 4)%Z ->
  Row q w (2 * q4 (length U) - 4 - 2 * V)%Z (Hd ++ dg U).
Proof.
  intros O Q L W Y0 F. unfold Eh in F. rewrite p4S in F. pose proof (ds_dg U) as Sd. pose proof (Ew_ub U) as B. rewrite p4S in B. unfold Row, Inv, fs, fin. split; [|split; [|split]].
  - destruct Hd as [|h [|]]; try discriminate; cbn [app AD length hv] in *; [apply AD_dg; lia|]. apply Nat.leb_le in O. split; [pose proof (hf_spec h); cbn [fst]; destruct h as [|[|]]; [| |lia]; cbn in *; lia|].
    unfold step. cbn [fst snd]. apply AD_dg; lia.
  - apply within_len. rewrite ds_app, length_app, lin3d14_kappa.dg_len'. unfold passes. destruct Hd as [|h [|]]; try discriminate; cbn [ds length] in *; [|apply Nat.leb_le in O]; lia.
  - rewrite length_app, lin3d14_kappa.dg_len'. lia.
  - destruct Hd as [|h [|]]; try discriminate; cbn [app stD length hv] in *; unfold step; cbn [fst snd]; match goal with |- context [stD (?s, ?t) (dg U)] => destruct (lin3e90_run.stD_dg U s t) as [_ E] end; lia.
Qed.
(* A row of digits is a register again after at most 24 q + 32 cells. They lower its value by as much as the gap, so the value less the gap is known, and so is the count of all cells. *)
Theorem wake q w V D N : 1 <= q -> w <= 1 -> Row q w V D -> (24 * Z.of_nat q + 32 <= V)%Z ->
  exists Hd Z c n, hok Hd = true /\ length Hd = w /\ okG Z /\ length Z = q /\
    (Eh Hd Z + Z.of_nat c = V - 4 * q4 q * Z.of_nat w)%Z /\ c <= 24 * q + 32 /\ S n + rl (regP Hd Z) = kc (stk (1 :: D) ++ [0; N]) + c /\
    forall l r, lin3e13_turn.ready (ls l (stk (1 :: D) ++ [0; N])) ([S0]^^c *> r) -[tm]->* cfgR l n (regP Hd Z) r.
Proof.
  intros Q W (I & P & L & F) V0.
  destruct (finish_head tE D (passes q) q w (or_introl eq_refl) I P L W Q ltac:(unfold passes; lia)) as (Hd & Z & k & c & O & LH & K & LZ & E & C & Run).
  assert (Go : forall l r, lin3e13_turn.ready (ls l (stk (1 :: D) ++ [0; N])) ([S0]^^c *> r) -[tm]->* cfgR l (3 * k + N) (regP Hd Z) r).
  { intros l r. rewrite lin3w_wipe.ls_append. eapply evstep_trans; [exact (lin3e13_turn.walk_digits l N (1 :: D) _ ltac:(discriminate))|exact (Run l _ _)]. }
  exists Hd, Z, c, (3 * k + N). repeat (split; [first [assumption|unfold passes in C; lia]|]). split; [|exact Go].
  pose proof (conserve_CHr (stk (1 :: D) ++ [0; N]) [Tp] ([S0]^^c) [0; 3 * k + N] (regP Hd Z) [] Go) as X. rewrite lpow_length in X. cbn [length] in X.
  change (kc [0; 3 * k + N]) with (S 0 + (S (3 * k + N) + 0)) in X. change (rl [Tp]) with 1 in X. lia.
Qed.
Local Open Scope N_scope.
(* The register behind a train is known by its value only. When it has used settle q blanks it is the first word of the family with the value that is left. *)
Definition settle (q : nat) : N := 24 * N.of_nat q + 4.
Definition landed (q : nat) (V : Z) : list ps :=
  match find (fun r => (Ew (blk q r) =? V)%Z) (seq 0 (Lp q)) with Some r => blk q r | None => [] end.
Theorem lands q g V B l rr X : settle q <= g -> (Z.of_N (settle q) <= V)%Z -> (V mod 4 = 0)%Z -> atRegisterE q g V B l rr X -> let W := landed q (V + 4 - Z.of_N (settle q)) in
  length W = q /\ Ew W = (V + 4 - Z.of_N (settle q))%Z /\ exists n, (Z.of_nat n + Z.of_N (cellsW W) = B + 3 + Z.of_N (settle q))%Z /\ X -[tm]->* cfgR l n (regP [] W) ([S0]^^(N.to_nat (g - settle q)) *> rr).
Proof.
  intros G V4 M4 (w & n & c & Kw & L & Fee & EV & C & Run) W. specialize (Run ltac:(unfold settle in G; lia)).
  destruct (lin3c1_entry.Ew_mod4 w) as [y Ey]. set (F := settle q) in *.
  assert (U4 : exists m, (1 <= m)%nat /\ F = c + 4 * N.of_nat m) by (exists (N.to_nat ((F - c) / 4)); unfold F, settle; lia).
  destruct U4 as (m & M1 & Em). assert (Le : c + 4 <= F) by lia. clearbody F. assert (NE : w <> []) by (intros ->; cbn in EV; lia).
  destruct (jump_any false tE [] m w (Forall_nil _) (or_introl eq_refl) NE ltac:(lia)) as (k & E1 & L1 & _ & K1 & _). specialize (K1 Kw).
  assert (Hit : exists r, (r < Lp q)%nat /\ W = blk q r /\ Ew (blk q r) = (V + 4 - Z.of_N F)%Z).
  { destruct (okG_blk _ K1) as (_ & R & Eb). rewrite L1, L in R, Eb. unfold W, landed. destruct (find _ _) as [r|] eqn:H.
    - apply find_some in H as [I T]. apply in_seq in I. exists r. split; [lia|]. split; [reflexivity|apply Z.eqb_eq, T].
    - exfalso. rewrite LpN_eq in R. pose proof (find_none _ _ H (N.to_nat (idx (itw k w))) ltac:(apply in_seq; lia)) as T. cbv beta in T.
      rewrite <- blkN_eq, N2Nat.id, Eb in T. apply Z.eqb_neq in T. lia. }
  destruct Hit as (r & Hr & -> & Er). assert (Hr' : N.of_nat r < LpN q) by (rewrite LpN_eq; lia).
  pose proof (blk_okG q _ Hr') as Kr. pose proof (idx_blkN q _ Hr') as Ir. rewrite blkN_eq in Kr, Ir. pose proof (blk_len q r) as Lr.
  destruct (okG_blk w Kw) as (_ & Hw & _). rewrite L in Hw.
  destruct (land (FE q tE) (idx w) (idx (blk q r)) (F - c) (or_introl eq_refl) ltac:(clear - Hw; cbn [maxSN]; lia) ltac:(rewrite Ir; clear - Hr'; cbn [maxSN]; lia) ltac:(clear - Le; lia)
    ltac:(rewrite !psiE_G by assumption; clear - Er EV Le; lia)) as [Lr' U].
  split; [exact Lr|]. split; [exact Er|]. exists (3 * N.to_nat (idx w - idx (blk q r)) + n)%nat. split.
  - pose proof (idx3 _ (okG_fex _ Kw)) as I. pose proof (idx3 _ (okG_fex _ Kr)) as J. clear - I J Lr' L Lr C Er EV. lia.
  - eapply evstep_trans; [exact Run|].
    pose proof (phi_jump_N (FE q tE) (idx w) (idx w - idx (blk q r)) (g - c) l n rr (or_introl eq_refl) ltac:(clear - Hw; cbn [maxSN]; lia) ltac:(clear; lia) ltac:(rewrite U; clear - G Le; lia)) as J.
    replace (idx w - (idx w - idx (blk q r))) with (idx (blk q r)) in J by (clear - Lr'; lia). rewrite U in J. replace (g - c - (F - c)) with (g - F) in J by (clear - Le; lia).
    rewrite (regET_phi q _ Kr Lr) in J. exact J.
Qed.
End lin3e55_aoff.
