From L3 Require Import b2_to_r6_sym c0_to_c0_closure d31_to_e16_pi d40_to_r20_jumpc r6_to_r20_mtab.
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3r8_sym lin3s7_blk.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_tab lin3s3_fdesc lin3r15_cont lin3r16_win
 lin3r19_jump lin3r20_round lin3r20_jumpc lin3r20_mtab lin3s7_blk lin3r13_psi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition c110 : cls := nth 110 mtab (mkC 0 0 0 (C, [], []) (mkB8 [] [] [] []) [] (C, [], []) 0 0).
Definition p110 : rpd :=
  RP [2%nat] [1%nat; 0%nat] t1 [lin3r8_sym.Kc S0 1; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 10 4 [0; 0; 0; 0]%nat t1 [] [Kv S0 1 2 6].
Lemma c110_in : In c110 mtab.
Proof. apply (nth_error_In mtab 110). vm_compute. reflexivity. Qed.
Lemma c110_rp : rpOf c110 = Some p110.
Proof. vm_compute. reflexivity. Qed.
Lemma c110_bnd : cB c110 = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma c110_law : RowLaw c110 p110.
Proof. exact (rowLaw mtab c110 p110 mtab_ok c110_in c110_rp). Qed.
Lemma uToks_23 U : Forall (fun d => (d <= 1)%nat) U -> Forall (fun t => t = 2%N \/ t = 3%N) (uToks U).
Proof.
  intro H. unfold uToks. apply Forall_rev. apply Forall_map.
  eapply Forall_impl; [|exact H]. intros d Hd. cbv beta in Hd. destruct d as [|[|d]]; [left|right|lia]; reflexivity.
Qed.
Lemma c110_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1%nat; 0%nat])) (tc t1 *> [S0]^^1 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->*
  cfgR l (N.to_nat (c + 6)) (enc ([2%nat] ++ U ++ [0; 0; 0; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 4)) *> rr).
Proof.
  intros Hc Hx HU.
  set (e := mkEnv (fun v => match v with O => c | _ => x end) (fun _ => []) (fun _ => uToks U)).
  assert (Hw : wf8 (cB c110) e).
  { rewrite c110_bnd. split; [split; [|split]|].
    - cbn [bx]. repeat constructor; cbn; lia.
    - constructor.
    - cbn [bt ct cu app]. constructor; [|constructor]. cbn [eT e].
      eapply Forall_impl; [|exact (uToks_23 U HU)]. intros t [->| ->]; lia.
    - cbn [cu]. constructor; [|constructor]. exact (uToks_23 U HU). }
  destruct (c110_law e l rr U Hw eq_refl HU) as (t & _ & R & _).
  apply multistep_evstep_iff. exists t.
  cbn [p110 pTop pLd pTl pRI pA pDd pLd' pTl' pRc pRO semL8 fold_right semI8] in R.
  unfold xv in R. cbn [ex e] in R.
  replace (N.to_nat (x + 0 - 0)) with (N.to_nat x) in R by lia.
  replace (N.to_nat (c + 10 - 4)) with (N.to_nat (c + 6)) in R by lia.
  replace (N.to_nat (x + 2 - 6)) with (N.to_nat (x - 4)) in R by lia.
  exact R.
Qed.
Local Open Scope N_scope.
Definition outP (b : ps) : list ps := match b with pB => [lin3k_phi.pA; pC] | _ => [pC; pC] end.
Definition xdig (b : ps) : nat := match b with pB => 1%nat | _ => 0%nat end.
Lemma Tv_out u b : b = pB \/ b = pD -> Tv (u ++ outP b) = 4 * Tv (u ++ [b]) + 20.
Proof.
  intros [->| ->]; rewrite !Tv_app; cbn [outP length Tv tdg];
    change (4 ^ N.of_nat 2) with 16; change (4 ^ N.of_nat 1) with 4; lia.
Qed.
Lemma sD_out u b : b = pB \/ b = pD -> sD (u ++ outP b) = sD (u ++ [b]) + 1.
Proof. intros [->| ->]; rewrite !sD_app; cbn; lia. Qed.
Lemma sD_bot u b : b = pB \/ b = pD -> 3 <= sD (u ++ [b]).
Proof. intros [->| ->]; rewrite sD_app; cbn; lia. Qed.
Lemma NF_out u b : b = pB \/ b = pD -> NF (u ++ [b]) -> NF (u ++ outP b).
Proof.
  intros Hb H. apply NF_app in H as [Hu _]. apply NF_app. split; [exact Hu|].
  destruct Hb as [->| ->]; repeat constructor.
Qed.
Lemma dg_in u b : b = pB \/ b = pD -> dg (u ++ [b]) = dg u ++ [xdig b; 1%nat].
Proof. intros [->| ->]; rewrite dg_app; reflexivity. Qed.
Lemma dg_out u b : b = pB \/ b = pD -> dg (u ++ outP b) = dg u ++ [xdig b; 0; 0; 0]%nat.
Proof. intros [->| ->]; rewrite dg_app; reflexivity. Qed.
Lemma dg_le1 w : NF w -> Forall (fun d => (d <= 1)%nat) (dg w).
Proof.
  induction 1 as [|x w Hx Hw IH]; [constructor|]. cbn [dg]. apply Forall_app. split; [|exact IH].
  destruct x; cbn in Hx; try discriminate; repeat constructor; lia.
Qed.
Lemma cellsW_le w : cellsW w <= 3 * N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
Definition regN (hb : bool) : N := if hb then 0 else 1.
Definition stOf (P : nat) (hb : bool) (rho : N) : N := rho + offR (FO P t1) (regN hb).
Definition hdd (hb : bool) : nat := if hb then 0%nat else 1%nat.
Lemma stOf_spec P hb rho : rho < LpN P -> 1 <= rho ->
  hdF (FO P t1) (stOf P hb rho) = regN hb /\ rrF (FO P t1) (stOf P hb rho) = rho /\
  offF (FO P t1) (stOf P hb rho) = Z.of_N (offR (FO P t1) (regN hb)) /\ stOf P hb rho <= 2 * LpN P.
Proof.
  intros Hr H1. unfold stOf.
  apply (region_ok (FO P t1) (regN hb) rho (or_intror eq_refl) Hr H1).
  - cbn. discriminate.
  - intros _. destruct hb; [left|right]; reflexivity.
Qed.
Lemma stOf_phi P hb rho : rho < LpN P -> 1 <= rho ->
  fst (phiFN (FO P t1) (stOf P hb rho)) = (2 :: hdd hb :: dg (blkN P rho) ++ [0])%nat.
Proof.
  intros Hr H1. cbn [phiFN fst]. unfold phiON, stOf, offR. cbn [isOdd levF].
  destruct hb; cbn [regN hdd N.eqb Pos.eqb].
  - destruct (N.eqb_spec (rho + (LpN P + 1)) 0); [lia|].
    destruct (N.leb_spec (rho + (LpN P + 1)) (LpN P)); [lia|].
    rewrite blkFast_eq. replace (rho + (LpN P + 1) - LpN P - 1) with rho by lia. reflexivity.
  - destruct (N.eqb_spec (rho + 1) 0); [lia|]. destruct (N.leb_spec (rho + 1) (LpN P)); [|lia].
    rewrite blkFast_eq. replace (rho + 1 - 1) with rho by lia. reflexivity.
Qed.
Lemma stOf_psi P hb w : okW w -> NF w -> length w = P -> 1 <= valW w ->
  psi (FO P t1) (stOf P hb (valW w)) = (Z.of_N (Tv w) + Kc (FO P t1) (regN hb))%Z.
Proof.
  intros Hok Hn Hl H1. destruct (okW_blk w Hok) as [Hlt Hb]. rewrite Hl in Hlt, Hb.
  destruct (stOf_spec P hb (valW w) Hlt H1) as (Hh & Hrr & Hoff & Hm).
  pose proof (psi_fam_T (FO P t1) (stOf P hb (valW w)) (or_intror eq_refl)) as E. cbn [maxSN levF] in E.
  rewrite Hrr in E. rewrite Hb in E. specialize (E Hm Hlt (fzl_NF w Hn)).
  rewrite E, Hoff, Hh, (nfrz_NF w Hn). unfold Kc. cbn [levF]. lia.
Qed.
Definition scN (P : nat) : N := 2 * LpN P - 2.
Definition psiC (P : nat) : Z := psi (FO P t1) (scN P).
Definition AP (P : nat) : Z := (psiC P - Kc (FO P t1) 1)%Z.
Definition Y1 (P : nat) (r : N) : Z := (AP P - 4 * Z.of_N (r / 4))%Z.
Definition cQ (q : nat) : nat :=
  match roundT (enc (phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) t1 with Some (_, _, c) => c | None => 0%nat end.
Definition bOf (q : nat) (s : N) : N := usedFN (FO q t1) s s + N.of_nat (usedEndF q t1) + N.of_nat (cQ q).
Definition KU (P : nat) : Z := (3 * AP P + 3 * Z.of_N (scN P) + 32)%Z.
Definition KR (P : nat) : Z :=
  (4 * AP P + 24 + Kc (FO (S P) t1) 1 - psi (FO (S P) t1) 0 + Z.of_nat (usedEndF (S P) t1) + Z.of_nat (cQ (S P)))%Z.
Lemma flevel_bOf q s G : (2 <= q)%nat -> bOf q s <= G -> flevel q t1 s G = Some (bOf q s).
Proof.
  intros Hq Hb. unfold flevel, bOf, cQ in *.
  assert (EX : phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1) = phiO (q - 1) (2 * Lp (q - 1) - 1)).
  { pose proof (Lp_pos (q - 1)). rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (2 * N.of_nat (Lp (q - 1)) - 1)%N with (N.of_nat (2 * Lp (q - 1) - 1)) by lia. apply phiOF_eq. }
  rewrite EX in *. pose proof (Lp_pos (q - 1)).
  destruct (conjO (q - 1) (2 * Lp (q - 1) - 1) t1 (or_intror eq_refl) ltac:(lia)) as [c Hc].
  rewrite Hc in *. apply N.leb_le in Hb. rewrite Hb. reflexivity.
Qed.
Definition RloN (P : nat) : N := 9 * N.of_nat P + 109.
Definition LandP (P : nat) (r : N) : Prop :=
  r mod 4 = 1 /\ RloN P <= r /\ (0 <= Y1 P r)%Z /\ (Y1 P r < 2 * 4 ^ Z.of_nat (S P))%Z /\ (Y1 P r mod 4 = 0)%Z /\
  exists u b, lowW (Z.to_N (Y1 P r)) P = u ++ [b] /\ (b = pB \/ b = pD) /\ okW (u ++ [b]) /\ okW (u ++ outP b).
Definition slOf (P : nat) (r : N) : N :=
  let Yn := Z.to_N (Y1 P r) in let M := 4 ^ N.of_nat (S P) in
  stOf P (M <=? Yn) ((Yn mod M + sD (lowW Yn P)) / 3).
Definition exS (P : nat) (r : N) : N := slOf P r + Z.to_N (Y1 P r) + 7.
Definition exN (P : nat) (r : N) : N := 3 * (scN P - slOf P r) + 8.
Lemma LpN_ge5 P : (1 <= P)%nat -> 5 <= LpN P.
Proof. destruct P as [|P]; [lia|]. intros _. rewrite LpN_S. pose proof (LpN_pos P). lia. Qed.
Lemma pow4_Lp P : 4 ^ N.of_nat (S P) = 3 * LpN P + 1.
Proof. induction P as [|P IH]; [reflexivity|]. rewrite (pow4_S (S P)), IH, LpN_S. lia. Qed.
Lemma Kc_reg P : (Kc (FO P t1) 0 = Kc (FO P t1) 1 + Z.of_N (4 ^ N.of_nat (S P)))%Z.
Proof. unfold Kc, offR. cbn [isOdd levF baseF N.eqb Pos.eqb]. rewrite pow4_Lp. lia. Qed.
Lemma phiFN_O P s : fst (phiFN (FO P t1) s) = phiO P (N.to_nat s) /\ snd (phiFN (FO P t1) s) = t1.
Proof. pose proof (phiFN_eq (FO P t1) (N.to_nat s)) as E. rewrite N2Nat.id in E. rewrite E. split; reflexivity. Qed.
Section Unit.
Variable P : nat.
Hypothesis HP : (1 <= P)%nat.
Local Notation F := (FO P t1).
Local Notation F' := (FO (S P) t1).
Theorem e9_child r : LandP P r ->
  exS P r <= 2 * LpN (S P) /\ 65 <= exN P r /\
    (3 * Z.of_N (exS P r) + Z.of_N (exN P r) + 3 * Z.of_N r = KU P)%Z /\
    (Z.of_N (bOf (S P) (exS P r)) = KR P - 4 * Z.of_N r)%Z /\
    forall l G2 rr, 4096 <= G2 ->
      cfgR l 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(N.to_nat r) *> [S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) -[tm]->*
      cfgR l (N.to_nat (exN P r)) (enc (phiO (S P) (N.to_nat (exS P r)))) (tc t1 *> [S0]^^(N.to_nat (G2 - 4)) *> rr).
Proof.
  intros (Hm4 & Hlo & HY0 & HY2 & HYm & u & b & Ew & Hb & Hok & Hok').
  pose proof (LpN_ge5 P HP) as HL5. pose proof (pow4_Lp P) as E4.
  set (Yn := Z.to_N (Y1 P r)) in *.
  assert (EYn : Z.of_N Yn = Y1 P r) by (unfold Yn; apply Z2N.id; exact HY0).
  set (M := 4 ^ N.of_nat (S P)) in *.
  assert (HM : (Z.of_N M = 4 ^ Z.of_nat (S P))%Z).
  { unfold M. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. }
  assert (HYlt : Yn < 2 * M) by lia.
  assert (HY4 : Yn mod 4 = 0).
  { apply N2Z.inj. rewrite N2Z.inj_mod, EYn. exact HYm. }
  set (hb := M <=? Yn).
  set (T0 := Yn mod M).
  assert (ET0 : Yn = T0 + (if hb then M else 0)).
  { unfold hb, T0. destruct (N.leb_spec M Yn).
    - rewrite (N.mod_eq Yn M) by (clear - E4 HP M Yn; lia). assert (Yn / M = 1) by (symmetry; apply N.div_unique with (r := Yn - M); (first [clear - E4 H HL5 HM HP HY2 HY4 HYlt Hm4 M Yn; lia | clear - E4 H HL5 HP HY4 HYlt Hm4 M Yn; lia | clear - E4 H HL5 HM HP HY2 HY4 Hm4 M Yn; lia | lia])). (clear - E4 H0 HL5 HM HP HY4 HYlt M Yn; nia).
    - rewrite N.mod_small by (clear - H M Yn;lia). (clear - Yn; lia). }
  set (w := u ++ [b]) in *.
  assert (Hlen : length w = P) by (rewrite <- Ew; apply lowW_length).
  assert (Hn : NF w) by (rewrite <- Ew; apply NF_lowW).
  assert (ETv : Tv w = T0).
  { pose proof (Tv_lowW Yn P) as E. rewrite Ew in E. fold M in E. unfold T0. (clear - E HY4 M Yn w; lia). }
  assert (Ehb : hb = (M <=? Yn)) by reflexivity. assert (ET0' : T0 = Yn mod M) by reflexivity.
  clearbody hb T0. pose proof (Kc_reg P) as EK. fold M in EK.
  pose proof (Kc_reg (S P)) as EK'. rewrite (pow4_S (S P)) in EK'. fold M in EK'.
  set (rho := valW w).
  destruct (okW_blk w Hok) as [Hrlt Hblk]. rewrite Hlen in Hrlt, Hblk. fold rho in Hrlt, Hblk.
  pose proof (T_rel w) as TR. fold rho in TR. pose proof (sD_bot u b Hb) as HsD. fold w in HsD.
  assert (Hr1 : 1 <= rho) by (clear - HsD TR rho w; lia).
  set (sl := stOf P hb rho).
  assert (Esl0 : sl = slOf P r).
  { unfold sl, slOf. cbv zeta. fold Yn M. rewrite Ew. fold w. rewrite <- Ehb, <- ET0'.
    replace ((T0 + sD w) / 3) with rho; [reflexivity|]. rewrite <- ETv, <- TR, N.mul_comm, N.div_mul by (clear;lia). reflexivity. }
  destruct (stOf_spec P hb rho Hrlt Hr1) as (Hh & Hrr & Hoff & Hslm). fold sl in Hh, Hrr, Hoff, Hslm.
  assert (HF : famOK F) by (right; reflexivity).
  assert (Hscm : scN P <= maxSN F) by (unfold scN; cbn [maxSN]; (clear - HL5 HP M Yn; lia)).
  assert (Hpsi : psi F sl = (psiC P - 4 * Z.of_N (r / 4))%Z).
  { unfold sl, rho. rewrite (stOf_psi P hb w Hok Hn Hlen Hr1), ETv.
    assert (EY : (Z.of_N T0 + Kc F (regN hb) = Z.of_N Yn + Kc F 1)%Z) by (destruct hb; cbn [regN]; (first [clear - E4 EK ET0 ET0' HL5 HM HP HY2 HY4 Hm4 M Yn; (first [clear - EK ET0 M Yn; lia | clear - ET0 Yn; lia | lia]) | clear - E4 EK ET0 ET0' HL5 HM HP HY2 HY4 M Yn; lia | clear - E4 ET0 ET0' HL5 HP HY4 Hm4 M Yn; lia | lia])).
    rewrite EY, EYn. unfold Y1, AP. (clear; lia). }
  assert (Hr4 : (4 * Z.of_N (r / 4) = Z.of_N r - 1)%Z).
  { pose proof (N.div_mod r 4 ltac:((clear; lia))) as D. rewrite Hm4 in D. (clear - D E4 HL5 HP HY4 Hm4 M Yn; lia). }
  assert (Hrbig : 109 <= r) by (unfold RloN in Hlo; (clear - E4 HL5 HP Hlo Hm4 Hr4 M Yn; lia)).
  assert (Hsl : sl <= scN P).
  { destruct (N.le_gt_cases sl (scN P)) as [|Hgt]; [assumption|exfalso].
    pose proof (psi_mono F sl (sl - scN P) HF ltac:(cbn [maxSN]; exact Hslm) ltac:((clear - E4 HL5 HP Hgt Hm4 Hr4 Hrbig M Yn sl; lia))) as Hmono.
    replace (sl - (sl - scN P)) with (scN P) in Hmono by (clear - E4 HL5 HP HY4 Hgt Hm4 Hr4 Hrbig M Yn sl; lia). unfold psiC in Hpsi. (clear - HP Hm4 Hmono Hpsi Hr4 Hrbig M Yn sl; lia). }
  set (k := scN P - sl).
  assert (Hk : k <= scN P) by (unfold k; (clear - E4 HL5 HP HY4 Hm4 Hr4 Hrbig M Yn sl; lia)).
  assert (Esl : scN P - k = sl) by (unfold k; (clear - HP Hm4 Hr4 Hrbig Hsl Yn sl; lia)).
  pose proof (used_psi F (scN P) k HF Hscm Hk) as Hu. rewrite Esl, Hpsi in Hu. unfold psiC in Hu.
  assert (Hused : usedFN F (scN P) k = r - 1) by (clear - E4 HL5 HP Hm4 Hr4 Hrbig Hu M Yn k; lia).
  assert (Hk21 : 21 <= k).
  { pose proof (cells_fam F sl HF ltac:(cbn [maxSN]; exact Hslm)) as Ec.
    cbn [levF baseF tlen tc length] in Ec. rewrite Hrr in Ec. unfold gB in Ec. rewrite Hblk in Ec.
    pose proof (cellsW_le w) as Hcw. rewrite Hlen in Hcw.
    assert (Hhd : hdF F sl <= 1) by (rewrite Hh; destruct hb; cbn; (clear; lia)).
    unfold psiC, psi in Hpsi.
    assert (Hcp : (0 <= Z.of_nat (cellsFN F (scN P)))%Z) by (clear; lia).
    unfold RloN in Hlo. unfold k. (clear - Ec Esl HP Hcp Hcw Hhd Hlo Hpsi Hrbig Hu Hused M Yn k sl w; lia). }
  set (w' := u ++ outP b) in *.
  assert (Hn' : NF w') by (apply NF_out; assumption).
  assert (Hlen' : length w' = S P).
  { unfold w'. unfold w in Hlen. rewrite length_app in *. destruct Hb as [->| ->]; cbn [outP length] in *; (clear - E4 HL5 HP Hk21 Hlen Hm4 Hrbig Hu Hused M Yn k sl; lia). }
  set (rho' := valW w').
  destruct (okW_blk w' Hok') as [Hrlt' Hblk']. rewrite Hlen' in Hrlt', Hblk'. fold rho' in Hrlt', Hblk'.
  pose proof (T_rel w') as TR'. fold rho' in TR'.
  pose proof (Tv_out u b Hb) as ETo. pose proof (sD_out u b Hb) as ESo. fold w w' in ETo, ESo.
  assert (Erho' : rho' = rho + T0 + 7) by (clear - E4 ESo ETo ETv HL5 HP Hk21 Hm4 Hrbig Hu Hused M TR TR' Yn k rho rho' sl w w'; lia).
  assert (Hr1' : 1 <= rho') by (clear - ET0' ETv Erho' HP Hk21 Hrbig HsD M TR Yn k rho rho' sl w; lia).
  set (s' := stOf (S P) hb rho').
  destruct (stOf_spec (S P) hb rho' Hrlt' Hr1') as (Hh' & Hrr' & Hoff' & Hsm'). fold s' in Hh', Hrr', Hoff', Hsm'.
  assert (Es' : s' = sl + Yn + 7).
  { unfold s', sl, stOf, offR. cbn [isOdd levF]. rewrite Erho', ET0, LpN_S.
    destruct hb; cbn [regN N.eqb Pos.eqb]; (first [clear - E4 ET0 ET0' HL5 HP HY4 Hk21 Hm4 Hrbig Hu Hused M Yn k rho sl; (first [clear - E4 ET0 ET0' HL5 HP HY4 Hk21 Hm4 Hrbig Hu Hused M Yn k rho sl; (first [clear - E4 M rho; lia | clear - rho; lia | lia]) | clear - rho; lia | lia]) | clear - rho; lia | lia]). }
  assert (ES : exS P r = s') by (unfold exS; fold Yn; rewrite <- Esl0; (clear - E4 Es' HL5 HP HY4 Hk21 Hm4 Hrbig Hu Hused M Yn k s' sl; lia)).
  assert (EN : exN P r = 3 * k + 8) by (unfold exN; rewrite <- Esl0; reflexivity).
  rewrite ES, EN. split; [exact Hsm'|]. split; [(clear - E4 HL5 HP Hk21 Hm4 Hrbig Hu Hused M Yn k sl; lia)|].
  split; [|split].
  -  unfold KU, AP. unfold Y1, AP in EYn. rewrite !N2Z.inj_add, !N2Z.inj_mul. unfold k. (clear - EYn Es' Esl HP Hk21 Hm4 Hrbig Hu Hused Yn k s' sl; lia).
  -
    assert (HF' : famOK F') by (right; reflexivity).
    assert (Hpsi' : psi F' s' = (4 * Z.of_N Yn + 20 + Kc F' 1)%Z).
    { unfold s', rho'. rewrite (stOf_psi (S P) hb w' Hok' Hn' Hlen' Hr1'), ETo, ETv.
      destruct hb; cbn [regN]; (first [clear - EK' ET0 M Yn rho w; lia | clear - ET0 Yn rho w; lia | lia]). }
    pose proof (used_psi F' s' s' HF' ltac:(cbn [maxSN]; exact Hsm') (N.le_refl _)) as Hu'.
    rewrite N.sub_diag in Hu'.
    unfold bOf. rewrite !N2Z.inj_add, Hu', Hpsi', !nat_N_Z. unfold KR.
    unfold Y1 in EYn. (clear - E4 EYn HL5 HP HY4 Hk21 Hm4 Hrbig Hu Hused M Yn k sl; lia).
  -
    intros l G2 rr HG2.
    destruct (phiFN_O P (scN P)) as [Ep1 Ep2].
    assert (Esc : N.to_nat (scN P) = (2 * Lp P - 2)%nat) by (pose proof (LpN_eq P) as EL; clear - EL HL5; unfold scN; lia).
    assert (Hur : usedFN F (scN P) k <= r) by (clear - Hused Hrbig; lia).
    assert (Hone : r - (r - 1) = 1) by (clear - Hrbig; lia).
    assert (H65 : 65 <= 3 * k + 2) by (clear - Hk21; lia).
    rewrite Esc in Ep1.
    destruct (phi_jump_N F (scN P) k r l 2 ([S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) HF Hscm Hk Hur)
      as (t & _ & Rj).
    rewrite Ep1, Ep2, Esl, Hused, Hone in Rj.
    eapply evstep_trans; [apply multistep_evstep_iff; exists t; exact Rj|].
    destruct (phiFN_O P sl) as [Eq1 Eq2]. rewrite Eq2.
    pose proof (stOf_phi P hb rho Hrlt Hr1) as Ed. fold sl in Ed. rewrite Hblk in Ed.
    unfold w in Ed. rewrite (dg_in u b Hb) in Ed.
    set (U := (hdd hb :: dg u ++ [xdig b])%nat).
    assert (EU : fst (phiFN F sl) = [2%nat] ++ U ++ [1%nat; 0%nat]).
    { rewrite Ed. unfold U. cbn [app]. rewrite <- !app_assoc. reflexivity. }
    assert (HU : Forall (fun d => (d <= 1)%nat) U).
    { unfold U. constructor; [destruct hb; cbn; (clear; lia)|]. apply Forall_app. split.
      - apply dg_le1. unfold w in Hn. apply NF_app in Hn. exact (proj1 Hn).
      - constructor; [destruct Hb as [->| ->]; cbn; (clear; lia)|constructor]. }
    rewrite EU.
    replace (3 * N.to_nat k + 2)%nat with (N.to_nat (3 * k + 2)) by (clear; lia).
    pose proof (c110_run l (3 * k + 2) G2 U rr H65 HG2 HU) as Rc.
    change (N.to_nat 1) with 1%nat.
    replace (3 * k + 2 + 6) with (3 * k + 8) in Rc by (clear; lia).
    eapply evstep_trans; [exact Rc|].
    destruct (phiFN_O (S P) s') as [Er1 _].
    pose proof (stOf_phi (S P) hb rho' Hrlt' Hr1') as Ed'. fold s' in Ed'. rewrite Hblk' in Ed'.
    unfold w' in Ed'. rewrite (dg_out u b Hb) in Ed'.
    assert (EO : [2%nat] ++ U ++ [0; 0; 0; 0]%nat = phiO (S P) (N.to_nat s')).
    { rewrite <- Er1, Ed'. unfold U. cbn [app]. rewrite <- !app_assoc. reflexivity. }
    rewrite EO. apply evstep_refl.
Qed.
Theorem e9_unit s n G G2 l0 rr : s <= 2 * LpN (S P) -> bOf (S P) s <= G -> LandP P (G - bOf (S P) s) -> 4096 <= G2 ->
  let r := G - bOf (S P) s in
  exS P r <= 2 * LpN (S P) /\ 65 <= exN P r /\
    (3 * Z.of_N (exS P r) + Z.of_N (exN P r) + 3 * Z.of_N r = KU P)%Z /\
    (Z.of_N (bOf (S P) (exS P r)) = KR P - 4 * Z.of_N r)%Z /\
    cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s)))
         (tc t1 *> [S0]^^(N.to_nat G) *> [S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) -[tm]->*
    cfgR (ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n]%nat) (N.to_nat (exN P r)) (enc (phiO (S P) (N.to_nat (exS P r))))
         (tc t1 *> [S0]^^(N.to_nat (G2 - 4)) *> rr).
Proof.
  intros Hs Hb HL HG2 r.
  destruct (e9_child _ HL) as (Hs' & Hn' & HU & HR & Run).
  split; [exact Hs'|]. split; [exact Hn'|]. split; [exact HU|]. split; [exact HR|].
  pose proof (flevel_bOf (S P) s G ltac:(lia) Hb) as Ef.
  destruct (flevel_spec (S P) t1 s G _ l0 (N.to_nat n) ([S1]^^6 *> [S0]^^(N.to_nat G2) *> rr)
              (or_intror eq_refl) ltac:(lia) Hs Ef) as (_ & R1).
  eapply evstep_trans; [exact R1|].
  replace (S P - 1)%nat with P by lia.
  exact (Run _ G2 rr HG2).
Qed.
End Unit.
