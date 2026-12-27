From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d20_to_d39_inst d28_to_d44_partial
 d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval e17_to_e19_step e19_chain_to_chain e19_to_e21_chk e22_aend_to_aend e22_to_e55_even e29_to_e55_aoff
 m1_to_m2_reent.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e0_fastphi lin3e9_unit lin3e15_psi lin3e17_abs lin3e19_can lin3e19_cert.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3c3_marker lin3d25_train lin3d28_dd lin3d31_child
 lin3s7_blk lin3r20_round lin3r20_jumpc lin3e0_fastphi lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_law lin3e19_head
 lin3e19_can lin3e19_cert lin3e21_chk lin3e22_climb lin3e22_aend lin3e22_fam lin3e29_stop lin3e13_turn lin3e55_aoff lin3e55_even.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem mark0 P hb w X G (h : nat) l n rr : okG w -> length w = P -> (2 <= P)%nat -> 1 <= idx w ->
  1 <= G -> (4 <= h)%nat -> NF X -> okW X -> length X = P ->
  (Ev w - Ev X = Z.of_N G)%Z ->
  okG (X ++ [pD]) /\ 1 <= idx (X ++ [pD]) /\ Ev (X ++ [pD]) = (4 * Ev X)%Z /\
  exists n', N.of_nat n' + cellsW (X ++ [pD]) = N.of_nat n + cellsW w + G + 4 /\
    cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^h *> rr) -[tm]->+
    cfgR l n' (reg hb (X ++ [pD])) (tc t1 *> [S0]^^(h - 4) *> rr).
Proof.
  intros Hw Lw HP H1 HG Hh HX HokX LX HE.
  assert (I3 := idx3 w (okG_fex w Hw)). rewrite Lw in I3.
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
  destruct (wjump P hb w X G G l n (mk6 *> [S0]^^h *> rr) Hw HGX Lw LX H1 H1X HE HG ltac:(lia)) as [Hlt Rj].
  rewrite N.sub_diag in Rj.
  assert (ER : rnd (X ++ [pC]) = (X ++ [pD], false, true)) by (unfold rnd; apply (rndc_NF_nc X HX); reflexivity).
  pose proof (bridge [hdd hb] (X ++ [pC]) t1 (hdd_le hb) (or_intror eq_refl)) as HB. rewrite ER in HB.
  assert (EX : enc (2 :: [hdd hb] ++ dg (X ++ [pC]) ++ [0])%nat = reg hb X ++ [T0; T0]).
  { unfold reg. rewrite dg_app. cbn [dg pdig]. change (2 :: [hdd hb] ++ ?a)%nat with ((2 :: [hdd hb]) ++ a)%nat.
    rewrite !enc_app. cbn [enc dt repeat app]. rewrite <- !app_assoc. reflexivity. }
  rewrite EX in HB. cbn [addLast] in HB.
  pose proof (t1_g0_round _ _ _ _ l (3 * N.to_nat (idx w - idx X) + n) ([S0]^^(h - 4) *> rr) HB) as Rc.
  assert (I3X := idx3 X (okG_fex X HGX)). rewrite LX in I3X.
  exists (3 + (3 * N.to_nat (idx w - idx X) + n))%nat. split.
  - rewrite cellsW_app'. change (cellsW [pD]) with 1. lia.
  - eapply evstep_progress_trans; [exact Rj|].
    replace h with (4 + (h - 4))%nat at 1 by lia. rewrite lpow_add, Str_app_assoc. exact Rc.
Qed.
Definition Tail (q M : nat) (hb : bool) (w : list ps) (G : N) (n : nat) (q' M' : nat) (T' : Z) (G' : N) (S' : Z) : Prop :=
  exists w' n', okG w' /\ length w' = M' /\ 1 <= idx w' /\
    (Ev w' - Z.of_N (G' - 2) = T')%Z /\ (Z.of_nat n' + Z.of_N (cellsW w') = S')%Z /\
    forall l X,
      cfgR l n (reg hb w) (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN q)) X) -[tm]->*
      cfgR l n' (reg hb w') (tc t1 *> [S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN q')) X).
Lemma tail2 q M hb w G n : okG w -> length w = M -> 1 <= idx w ->
  Tail q M hb w G n q M (Ev w - Z.of_N (G - 2)) G (Z.of_nat n + Z.of_N (cellsW w)).
Proof. intros Hw Lw H1. exists w, n. repeat split; try assumption. intros l X. apply evstep_refl. Qed.
Lemma tail0 q M jw1 hb w G n : okG w -> length w = M -> 1 <= idx w -> (2 <= M)%nat -> (2 <= q)%nat -> 1 <= G ->
  (0 <= Ev w - Z.of_N G)%Z -> Z.to_N (Ev w - Z.of_N G) mod 4 = 0 -> Z.to_N (Ev w - Z.of_N G) < p4 (S M) ->
  (1 <= jw1)%nat -> (jw1 <= M)%nat ->
  (Z.to_N (Ev w - Z.of_N G) / p4 jw1) mod 4 <> 3 -> okW (lowW (Z.to_N (Ev w - Z.of_N G)) jw1) -> 4 * N.of_nat M + 7 <= p4 jw1 ->
  Tail q M hb w G n (q - 1) (S M) (4 * (Ev w - Z.of_N G) - Z.of_N (6 * LpF (q - 1) - 6)) (6 * LpF (q - 1) - 4)
       (Z.of_nat n + Z.of_N (cellsW w) + Z.of_N G + 4).
Proof.
  intros Hw Lw H1 HM Hq HG H0 H4 Hlt Hj1 Hj1M Hdj Hwj Hsz.
  set (Tx := Z.to_N (Ev w - Z.of_N G)) in *.
  destruct q as [|q]; [lia|]. replace (S q - 1)%nat with q by (clear - HM Hdj Hq Tx;lia).
  assert (HL : 1 <= LpF q) by (rewrite LpF_eq; pose proof (LpN_ge q); pose proof (p4_pos q); (clear - H HM Hdj Tx;lia)).
  pose proof (okW_low Tx M jw1 Hj1 Hj1M Hdj Hwj Hsz) as Hok.
  set (X := lowW Tx M) in *.
  assert (HX : NF X) by apply NF_lowW. assert (LX : length X = M) by apply lowW_length.
  assert (EvX : Ev X = Z.of_N Tx).
  { rewrite (Ev_NF X HX). pose proof (Tv_lowW Tx M) as E. fold X in E.
    rewrite H4, (N.mod_small _ _ Hlt) in E. clear - E HM Hdj Tx X;lia. }
  exists (X ++ [pD]).
  destruct (mark0 M hb w X G (N.to_nat (6 * LpF q)) (0inf) n 0inf Hw Lw HM H1 HG ltac:(clear - HL HM Hdj Tx;lia) HX Hok LX
              ltac:(rewrite EvX; unfold Tx; (clear - H0 HM Hdj Tx;lia))) as (KZ & IZ & EZ & n' & Q & _).
  exists n'. split; [exact KZ|]. split; [rewrite length_app, LX; cbn [length]; (clear;lia)|]. split; [exact IZ|].
  split; [rewrite EZ, EvX; unfold Tx; replace (6 * LpF q - 4 - 2) with (6 * LpF q - 6) by (clear - HM Hdj Tx; lia); (clear - H0 HM Hdj Tx; lia)|].
  split; [(clear - HM Hdj Q Tx X;lia)|].
  intros l Y. change (dtsN (S q)) with (6 * LpF q :: dtsN q). cbn [map trainR].
  destruct (mark0 M hb w X G (N.to_nat (6 * LpF q)) l n (trainR (map N.to_nat (dtsN q)) Y) Hw Lw HM H1 HG ltac:(clear - HL HM Hdj Tx;lia) HX Hok LX
              ltac:(rewrite EvX; unfold Tx; (clear - H0 HM Hdj Tx;lia))) as (_ & _ & _ & n2 & Q2 & R).
  assert (n2 = n') by (clear - HM Hdj Q Q2 Tx X;lia). subst n2.
  replace (N.to_nat (6 * LpF q - 4)) with (N.to_nat (6 * LpF q) - 4)%nat by (clear;lia).
  apply progress_evstep. exact R.
Qed.
Definition offB (q M k0 jw : nat) (T : Z) (G g : N) : bool :=
  let t := Z.to_N T in let r := t - 2 * p4 (S q) in let x := r mod p4 (S (S q)) in
  (0 <=? T)%Z && (2 * p4 (S q) <=? t) && Nat.leb 2 k0 && Nat.leb k0 jw && Nat.leb (2 * k0 + jw) q && Nat.leb jw M &&
  (4 * N.of_nat (M + q) + 7 <=? p4 k0) && (x mod 4 =? 0) && negb ((x / p4 jw) mod 4 =? 3) && okb (lowW x jw) &&
  (p4 M + p4 q <=? t) && (t <? p4 (S M)) && (6 <=? G) && (4100 <=? g).
Ltac unb H :=
  repeat (apply andb_prop in H as [H ?]);
  repeat match goal with
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : N.ltb _ _ = true |- _ => apply N.ltb_lt in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : negb _ = true |- _ => apply negb_true_iff in H; apply N.eqb_neq in H
  | H : okb _ = true |- _ => apply okb_ok in H
  end.
Lemma offB_ok q M k0 jw T G g : offB q M k0 jw T G g = true -> forall hb w n l rr,
  okG w -> length w = M -> 1 <= idx w -> (Ev w - Z.of_N (G - 2) = T)%Z -> AOffOut q M hb w G n g l rr.
Proof.
  intros H hb w n l rr Hw Lw H1 ET. unfold offB in H. cbv zeta in H. unb H.
  set (t := Z.to_N T) in *. set (r := t - 2 * p4 (S q)) in *.
  set (x := r mod p4 (S (S q))) in *. set (m := r / p4 (S (S q))).
  assert (Er : r = p4 (S (S q)) * m + x) by (unfold x, m; apply N.div_mod; pose proof (p4_pos (S (S q))); (clear - H14;lia)).
  assert (Hr : r + 2 * p4 (S q) = t) by (unfold r; apply N.sub_add; assumption).
  assert (Et : t = x + 2 * p4 (S q) + p4 (S (S q)) * m) by (rewrite <- Hr; rewrite Er at 1; ring).
  apply (aoff q M k0 jw x m); try assumption; try (rewrite <- Et; assumption).
  rewrite <- Et. unfold t. rewrite Z2N.id by assumption. exact ET.
Qed.
Definition frW (M : nat) : list ps := blkFast M (LpF M - 3).
Lemma frW_eq M : frW M = wFresh M.
Proof. unfold frW, wFresh. rewrite blkFast_eq, LpF_eq. reflexivity. Qed.
Record tl := mkTl { tq : nat; tM : nat; tT : Z; tG : N; tS : Z }.
Definition T0F (M : nat) (G : N) : Z := (Ev (frW M) - Z.of_N (G - 2))%Z.
Definition tailF (M q : nat) (G : N) : tl :=
  let E := Ev (frW M) in let S0 := (2 + Z.of_N (cellsW (frW M)))%Z in
  if (T0F M G mod 4 =? 0)%Z then mkTl q M (T0F M G) G S0
  else mkTl (q - 1) (S M) (4 * (E - Z.of_N G) - Z.of_N (6 * LpF (q - 1) - 6)) (6 * LpF (q - 1) - 4) (S0 + Z.of_N G + 4).
Definition land0B (M q jw1 : nat) (G : N) : bool :=
  let D := (Ev (frW M) - Z.of_N G)%Z in let Tx := Z.to_N D in
  (0 <=? D)%Z && (Tx mod 4 =? 0) && (Tx <? p4 (S M)) && Nat.leb 1 jw1 && Nat.leb jw1 M && negb ((Tx / p4 jw1) mod 4 =? 3) &&
  okb (lowW Tx jw1) && (4 * N.of_nat M + 7 <=? p4 jw1) && Nat.leb 2 M && (1 <=? G).
Definition offAllB (M q k0 jw1 jw : nat) (G g : N) : bool :=
  let t := tailF M q G in
  Nat.leb 1 M && Nat.leb 2 q && (if (T0F M G mod 4 =? 0)%Z then true else land0B M q jw1 G) &&
  offB (tq t) (tM t) k0 jw (tT t) (tG t) g.
Lemma offAll_tail M q k0 jw1 jw G g : offAllB M q k0 jw1 jw G g = true ->
  let t := tailF M q G in
  Tail q M true (wFresh M) G 2 (tq t) (tM t) (tT t) (tG t) (tS t) /\ (tM t + tq t = M + q)%nat /\ (1 <= tq t)%nat /\
  offB (tq t) (tM t) k0 jw (tT t) (tG t) g = true.
Proof.
  intros H t. unfold offAllB in H. cbv zeta in H. fold t in H.
  apply andb_prop in H as [H HO]. apply andb_prop in H as [H HL]. apply andb_prop in H as [HM Hq].
  apply Nat.leb_le in HM, Hq.
  destruct (fresh_reg M HM) as (_ & Hw & Lw & H1).
  unfold t, tailF in *. cbv zeta. rewrite <- frW_eq in Hw, Lw, H1 |- *.
  destruct (T0F M G mod 4 =? 0)%Z.
  - cbn [tq tM tT tG tS]. split; [|split; [lia|split; [lia|exact HO]]].
    exact (tail2 q M true (frW M) G 2 Hw Lw H1).
  - cbn [tq tM tT tG tS] in *. split; [|split; [lia|split; [lia|exact HO]]].
    unfold land0B in HL. cbv zeta in HL. unb HL.
    pose proof (tail0 q M jw1 true (frW M) G 2 Hw Lw H1 ltac:(assumption) Hq ltac:(assumption) ltac:(assumption)
                  ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
                  ltac:(assumption) ltac:(assumption)) as HT.
    replace (2 + Z.of_N (cellsW (frW M)) + Z.of_N G + 4)%Z with (Z.of_nat 2 + Z.of_N (cellsW (frW M)) + Z.of_N G + 4)%Z by lia.
    exact HT.
Qed.
Definition qKz (j : nat) : Z := ((2 * 4 ^ Z.of_nat (S (S j)) - 32 - 6 * Z.of_nat j) / 3)%Z.
Lemma qKz_eq j : Z.of_N (qK j) = qKz j.
Proof. unfold qKz. rewrite <- (qK_closed j), Z.mul_comm, Z.div_mul by lia. reflexivity. Qed.
Definition EvEF (M q : nat) (G : N) : Z := let t := tailF M q G in EvEo (tq t) (tM t) 0 (tT t).
Definition aF (M q : nat) (G : N) : Z :=
  let t := tailF M q G in
  (EvEF M q G + tS t + Z.of_N (tG t) + qKz (tq t - 1) + 2 * Z.of_nat (M + q + 3) + 16)%Z.
Definition lifeF (M q : nat) (G : N) : Z :=
  (EvEF M q G + 2 * Z.of_nat (M + q + 3) + Z.of_N (cellsW (blkFast (M + q + 3) 0)))%Z.
Definition gF (M q : nat) (G g : N) : Z := (Z.of_N g - 4 - lifeF M q G - Z.of_nat (lin3m3_ovf.cOvN (M + q + 3)))%Z.
Definition ovfB (M q : nat) (G g : N) : bool := (lifeF M q G + Z.of_nat (lin3m3_ovf.cOvN (M + q + 3)) + 4 <=? Z.of_N g)%Z.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN.
Theorem offOvf_ok M q k0 jw1 jw G g : offAllB M q k0 jw1 jw G g = true -> ovfB M q G g = true ->
  OffOvf M (lin3d32_climb.hc (q - 1)) (M + q + 3) G g (aF M q G) (Z.to_nat (gF M q G g)).
Proof.
  intros H HV l K rr.
  destruct (offAll_tail M q k0 jw1 jw G g H) as ((w' & n' & Hw' & Lw' & H1' & ET & ES & RT) & EMq & Hq' & HO).
  assert (HM : (1 <= M)%nat /\ (2 <= q)%nat).
  { unfold offAllB in H. cbv zeta in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H _].
    apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1, H2. split; assumption. }
  destruct HM as [HM Hq].
  set (t := tailF M q G) in *.
  pose proof (offB_ok _ _ _ _ _ _ _ HO true w' n' (ls l K) rr Hw' Lw' H1' ET) as HA.
  pose proof (aoff_ovf (tq t) (tM t) true w' (tG t) n' g l K rr Hq' ltac:(lia) HA) as HV2. cbv zeta in HV2.
  replace (tM t + tq t + 3)%nat with (M + q + 3)%nat in HV2 by lia.
  change (Z.of_nat (hdd true)) with 0%Z in HV2. rewrite ET, qKz_eq in HV2.
  unfold gB in HV2. rewrite <- blkFast_eq, <- lin3m3_ovf.cOvN_eq in HV2.
  unfold ovfB, lifeF, EvEF in HV. cbv zeta in HV. fold t in HV. apply Z.leb_le in HV.
  destruct (HV2 HV) as (rho & nE & Ea & Rn).
  exists rho, nE. split.
  - rewrite Ea. unfold aF, EvEF. cbv zeta. fold t. lia.
  - destruct (fresh_reg M HM) as (ER & _). rewrite ER.
    replace (lin3d32_climb.hc (q - 1)) with (map N.to_nat (dtsN q)).
    2: { rewrite <- hc_dts. f_equal. f_equal. lia. }
    eapply evstep_progress_trans; [exact (RT (ls l K) (Dd *> [S0]^^(N.to_nat g) *> rr))|].
    unfold gF, lifeF, EvEF. cbv zeta. fold t.
    match goal with |- _ -[tm]->+ lin3w_wipe.CHr _ _ _ (_ *> [S0]^^?a *> _) =>
      match type of Rn with _ -[tm]->+ lin3w_wipe.CHr _ _ _ (_ *> [S0]^^?b *> _) => replace a with b by (f_equal; lia) end end.
    exact Rn.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN.
Definition YF (M q : nat) (G g : N) : Z := (EvEF M q G - (Z.of_N g - 4))%Z.
Definition passB (M q j : nat) (G g : N) : bool :=
  let Y := YF M q G g in let PE := (M + q + 3)%nat in
  (0 <=? Y)%Z && (Z.to_N Y mod 4 =? 0) && (Z.to_N Y <? p4 (S PE)) && Nat.leb 1 j && Nat.leb j PE &&
  negb ((Z.to_N Y / p4 j) mod 4 =? 3) && okb (lowW (Z.to_N Y) j) && (4 * N.of_nat PE + 7 <=? p4 j) && (5 <=? g).
Definition wJF (M q : nat) (G g : N) : list ps := lowW (Z.to_N (YF M q G g)) (M + q + 3).
Definition cntF (M q : nat) (G g : N) : Z :=
  let t := tailF M q G in
  (tS t + (Z.of_N (tG t) + 4 + qKz (tq t - 1)) + Z.of_N g + 6 - Z.of_N (cellsW (wJF M q G g)))%Z.
Definition toksF (M q : nat) (G g : N) : list nat :=
  match stk (dg (wJF M q G g)) with
  | s :: K' => lin3c9_glue.c7toks (keyE 0) s ++ (K' ++ [3%nat]) ++ [O; Z.to_nat (cntF M q G g)]
  | [] => []
  end.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN.
Theorem offPass_ok M q k0 jw1 jw jp G g Pm : offAllB M q k0 jw1 jw G g = true -> passB M q jp G g = true ->
  debB Pm = true -> (M + q + 3 = S (S Pm))%nat -> (1 <= Pm)%nat ->
  OffPass M (lin3d32_climb.hc (q - 1)) Pm G g (debc Pm) (toksF M q G g).
Proof.
  intros H HPa Hdeb EP HPm l R.
  destruct (offAll_tail M q k0 jw1 jw G g H) as ((w' & n' & Hw' & Lw' & H1' & ET & ES & RT) & EMq & Hq' & HO).
  assert (HM : (1 <= M)%nat /\ (2 <= q)%nat).
  { unfold offAllB in H. cbv zeta in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H _].
    apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1, H2. split; assumption. }
  destruct HM as [HM Hq].
  set (t := tailF M q G) in *.
  pose proof (deb_dsweep Pm Hdeb) as Hd.
  rewrite (WOv_D7 (S Pm)). rewrite (Vpl_head Pm HPm) in Hd |- *.
  pose proof (offB_ok _ _ _ _ _ _ _ HO true w' n' l
                (D7 (T1 :: T0 :: V2pl Pm) (tc tE *> [S0]^^(debc Pm) *> R)) Hw' Lw' H1' ET) as HA.
  unfold passB in HPa. cbv zeta in HPa. unb HPa.
  assert (HokJ : okW (lowW (Z.to_N (YF M q G g)) (M + q + 3))) by (apply (okW_low _ (M + q + 3)%nat jp); assumption).
  pose proof (aoff_pass (tq t) (tM t) true w' (tG t) n' g l (debc Pm) (T0 :: V2pl Pm) (enc (phiO Pm (2 * Lp Pm - 2))) R Hq' ltac:(clear - EMq H3 H7 HM Hq t;lia) HA) as HP2.
  cbv zeta in HP2. replace (tM t + tq t + 3)%nat with (M + q + 3)%nat in HP2 by (clear - EMq H3 H7 HM Hq t; lia).
  change (Z.of_nat (hdd true)) with 0%Z in HP2. rewrite ET in HP2.
  change (EvEo (tq t) (tM t) 0 (tT t)) with (EvEF M q G) in HP2.
  change (EvEF M q G - (Z.of_N g - 4))%Z with (YF M q G g) in HP2.
  destruct (HP2 ltac:(assumption) ltac:(assumption) ltac:(assumption) HokJ ltac:(assumption) Hd)
    as (s & K' & cnt & Es & Ec & Rn).
  change (lowW (Z.to_N (YF M q G g)) (M + q + 3)) with (wJF M q G g) in Es, Ec.
  unfold toksF. rewrite Es.
  assert (Ecnt : Z.to_nat (cntF M q G g) = cnt).
  { unfold cntF. cbv zeta. fold t. rewrite (absQ_G (tq t) _ Hq') in Ec. rewrite <- qKz_eq. (clear - ES Ec H3 H7 HM Hq t; lia). }
  rewrite Ecnt.
  destruct (fresh_reg M HM) as (ER & _). rewrite ER.
  replace (lin3d32_climb.hc (q - 1)) with (map N.to_nat (dtsN q)).
  2: { rewrite <- hc_dts. f_equal. f_equal. (clear - H3 H7 HM Hq; lia). }
  eapply evstep_progress_trans; [exact (RT l _)|]. exact Rn.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN.
