From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3r19_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3s7_cells lin3r13_psi lin3e9_unit lin3e12_cls.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition wIn (u : list ps) : list ps := u ++ [pB; pD; pDp].
Definition wNF (u : list ps) : list ps := u ++ [pB; pD; pD].
Definition wOut (u : list ps) : list ps := u ++ [pC; pB; pB; pDp].
Lemma Tv_wIn u : Tv (wIn u) = Tv (wNF u).
Proof. unfold wIn, wNF. rewrite !Tv_app. reflexivity. Qed.
Lemma Tv_wIn_ge u : 128 <= Tv (wIn u).
Proof. unfold wIn. rewrite Tv_app. cbn [length Tv tdg]. change (4 ^ N.of_nat 3) with 64. lia. Qed.
Lemma Tv_wOut u : Tv (wOut u) + 96 = 4 * Tv (wIn u).
Proof.
  unfold wIn, wOut. rewrite !Tv_app. cbn [length Tv tdg].
  change (4 ^ N.of_nat 4) with 256; change (4 ^ N.of_nat 3) with 64; change (4 ^ N.of_nat 2) with 16;
  change (4 ^ N.of_nat 1) with 4. lia.
Qed.
Lemma sD_wOut u : sD (wOut u) = sD (wIn u) + 3.
Proof. unfold wIn, wOut. rewrite !sD_app. cbn. lia. Qed.
Lemma sD_wIn u : 7 <= sD (wIn u).
Proof. unfold wIn. rewrite sD_app. cbn. lia. Qed.
Lemma NF_wNF u : NF (wNF u) -> NF u.
Proof. unfold wNF. intro H. apply NF_app in H. exact (proj1 H). Qed.
Lemma fzl_fz u v : NF u -> NF v -> fzl (u ++ v ++ [pDp]) = true.
Proof. intros Hu Hv. rewrite app_assoc. apply fzl_Dp. apply NF_app. split; assumption. Qed.
Lemma nfrz_fz u v : NF u -> NF v -> nfrz (u ++ v ++ [pDp]) = 1.
Proof. intros Hu Hv. rewrite app_assoc. apply nfrz_Dp. apply NF_app. split; assumption. Qed.
Lemma fzl_wIn u : NF u -> fzl (wIn u) = true.
Proof. intro H. apply (fzl_fz u [pB; pD] H). repeat constructor. Qed.
Lemma nfrz_wIn u : NF u -> nfrz (wIn u) = 1.
Proof. intro H. apply (nfrz_fz u [pB; pD] H). repeat constructor. Qed.
Lemma fzl_wOut u : NF u -> fzl (wOut u) = true.
Proof. intro H. apply (fzl_fz u [pC; pB; pB] H). repeat constructor. Qed.
Lemma nfrz_wOut u : NF u -> nfrz (wOut u) = 1.
Proof. intro H. apply (nfrz_fz u [pC; pB; pB] H). repeat constructor. Qed.
Lemma dg_wIn u : dg (wIn u) = (dg u ++ [1; 1; 0; 1; 0; 2])%nat.
Proof. unfold wIn. rewrite dg_app. reflexivity. Qed.
Lemma dg_wOut u : dg (wOut u) = (dg u ++ [0; 0; 1; 1; 1; 1; 0; 2])%nat.
Proof. unfold wOut. rewrite dg_app. reflexivity. Qed.
Lemma stOf_psi_fz P hb w : okW w -> fzl w = true -> length w = P -> 1 <= valW w ->
  psi (FO P t1) (stOf P hb (valW w)) = (Z.of_N (Tv w) - 4 * Z.of_N (nfrz w) + Kc (FO P t1) (regN hb))%Z.
Proof.
  intros Hok Hf Hl H1. destruct (okW_blk w Hok) as [Hlt Hb]. rewrite Hl in Hlt, Hb.
  destruct (stOf_spec P hb (valW w) Hlt H1) as (Hh & Hrr & Hoff & Hm).
  pose proof (psi_fam_T (FO P t1) (stOf P hb (valW w)) (or_intror eq_refl)) as E. cbn [maxSN levF] in E.
  rewrite Hrr in E. rewrite Hb in E. specialize (E Hm Hlt Hf).
  rewrite E, Hoff, Hh. unfold Kc. cbn [levF]. lia.
Qed.
Definition RloN2 (P : nat) : N := 9 * N.of_nat P + 111.
Definition LandP2 (P : nat) (r : N) : Prop :=
  r mod 4 = 3 /\ RloN2 P <= r /\ (0 <= Y1 P r + 4)%Z /\ (Y1 P r + 4 < 2 * 4 ^ Z.of_nat (S P))%Z /\ (Y1 P r mod 4 = 0)%Z /\
  exists u, lowW (Z.to_N (Y1 P r + 4)) P = wNF u /\ okW (wIn u) /\ okW (wOut u).
Definition slOf2 (P : nat) (r : N) : N :=
  let Yn := Z.to_N (Y1 P r + 4) in let M := 4 ^ N.of_nat (S P) in
  stOf P (M <=? Yn) ((Yn mod M + sD (lowW Yn P) - 3) / 3).
Definition exS2 (P : nat) (r : N) : N := slOf2 P r + Z.to_N (Y1 P r + 4) - 31.
Definition exN2 (P : nat) (r : N) : N := 3 * (scN P - slOf2 P r) + 104.
Section Unit2.
Variable P : nat.
Hypothesis HP : (1 <= P)%nat.
Local Notation F := (FO P t1).
Local Notation F' := (FO (S P) t1).
Theorem e12_child2 r : LandP2 P r ->
  exS2 P r <= 2 * LpN (S P) /\ 65 <= exN2 P r /\
    (3 * Z.of_N (exS2 P r) + Z.of_N (exN2 P r) + 3 * Z.of_N r = KU P)%Z /\
    (Z.of_N (bOf (S P) (exS2 P r)) + 96 = KR P - 4 * Z.of_N r)%Z /\
    forall l G2 rr, 4096 <= G2 ->
      cfgR l 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(N.to_nat r) *> [S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) -[tm]->*
      cfgR l (N.to_nat (exN2 P r)) (enc (phiO (S P) (N.to_nat (exS2 P r)))) (tc t1 *> [S0]^^(N.to_nat (G2 - 100)) *> rr).
Proof.
  intros (Hm4 & Hlo & HY0 & HY2 & HYm & u & Ew & Hok & Hok').
  pose proof (LpN_ge5 P HP) as HL5. pose proof (pow4_Lp P) as E4.
  set (Yn := Z.to_N (Y1 P r + 4)) in *.
  assert (EYn : Z.of_N Yn = (Y1 P r + 4)%Z) by (unfold Yn; apply Z2N.id; exact HY0).
  set (M := 4 ^ N.of_nat (S P)) in *.
  assert (HM : (Z.of_N M = 4 ^ Z.of_nat (S P))%Z).
  { unfold M. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. }
  assert (HYlt : Yn < 2 * M) by lia.
  set (hb := M <=? Yn).
  set (T0 := Yn mod M).
  assert (ET0 : Yn = T0 + (if hb then M else 0)).
  { unfold hb, T0. destruct (N.leb_spec M Yn).
    - rewrite (N.mod_eq Yn M) by lia. assert (Yn / M = 1) by (symmetry; apply N.div_unique with (r := Yn - M); lia). (clear - E4 H0 HL5 HM HP HY0 HY2 HYlt HYm M T0 Yn; nia).
    - rewrite N.mod_small by lia. lia. }
  assert (Hlen0 : length (wNF u) = P) by (rewrite <- Ew; apply lowW_length).
  assert (Hn0 : NF (wNF u)) by (rewrite <- Ew; apply NF_lowW).
  pose proof (NF_wNF u Hn0) as Hnu.
  set (w := wIn u) in *.
  assert (Hlen : length w = P).
  { unfold w, wIn. unfold wNF in Hlen0. rewrite length_app in *. exact Hlen0. }
  assert (ETv : Tv w = T0).
  { unfold w. rewrite Tv_wIn. pose proof (Tv_lowW Yn P) as E. rewrite Ew in E. fold M in E. unfold T0. lia. }
  assert (EsD : sD (lowW Yn P) = sD w + 3).
  { rewrite Ew. unfold w, wIn, wNF. rewrite !sD_app. cbn. lia. }
  assert (Ehb : hb = (M <=? Yn)) by reflexivity. assert (ET0' : T0 = Yn mod M) by reflexivity.
  clearbody hb T0. pose proof (Kc_reg P) as EK. fold M in EK.
  pose proof (Kc_reg (S P)) as EK'. rewrite (pow4_S (S P)) in EK'. fold M in EK'.
  set (rho := valW w).
  destruct (okW_blk w Hok) as [Hrlt Hblk]. rewrite Hlen in Hrlt, Hblk. fold rho in Hrlt, Hblk.
  pose proof (T_rel w) as TR. fold rho in TR. pose proof (sD_wIn u) as HsD. fold w in HsD.
  pose proof (Tv_wIn_ge u) as HT128. fold w in HT128.
  assert (Hr1 : 1 <= rho) by lia.
  set (sl := stOf P hb rho).
  assert (Esl0 : sl = slOf2 P r).
  { unfold sl, slOf2. cbv zeta. fold Yn M. rewrite EsD. rewrite <- Ehb, <- ET0'.
    replace ((T0 + (sD w + 3) - 3) / 3) with rho; [reflexivity|].
    replace (T0 + (sD w + 3) - 3) with (rho * 3) by (clear - E4 ET0 ET0' ETv HP HT128 Hm4 Hrlt HsD M TR Yn rho w; lia). rewrite N.div_mul by lia. reflexivity. }
  destruct (stOf_spec P hb rho Hrlt Hr1) as (Hh & Hrr & Hoff & Hslm). fold sl in Hh, Hrr, Hoff, Hslm.
  assert (HF : famOK F) by (right; reflexivity).
  assert (Hscm : scN P <= maxSN F) by (unfold scN; cbn [maxSN]; lia).
  assert (Hpsi : psi F sl = (psiC P - 4 * Z.of_N (r / 4))%Z).
  { unfold sl, rho. rewrite (stOf_psi_fz P hb w Hok (fzl_wIn u Hnu) Hlen Hr1), ETv. unfold w. rewrite (nfrz_wIn u Hnu).
    assert (EY : (Z.of_N T0 + Kc F (regN hb) = Z.of_N Yn + Kc F 1)%Z) by (destruct hb; cbn [regN]; (first [clear - E4 EK ET0 ET0' ETv HM HP HT128 HY2 HYm Hm4 Hrlt HsD M TR Yn rho w; lia | clear - EK ET0 ET0' ETv HM HP HT128 HY2 HYm M Yn w; lia | clear - E4 ET0 ET0' ETv HP HT128 Hm4 Hrlt HsD M TR Yn rho w; lia | lia])).
    unfold Y1, AP in EYn. (clear - E4 ET0 ET0' ETv EY EYn HP HT128 Hm4 Hrlt HsD M TR Yn rho w; lia). }
  assert (Hr4 : (4 * Z.of_N (r / 4) = Z.of_N r - 3)%Z).
  { pose proof (N.div_mod r 4 ltac:(lia)) as D. rewrite Hm4 in D. (clear - D E4 ET0 ET0' ETv HP HT128 Hm4 Hrlt HsD M TR Yn rho w; lia). }
  assert (Hrbig : 111 <= r) by (unfold RloN2 in Hlo; (clear - E4 ET0 ET0' ETv HP HT128 Hlo Hm4 Hr4 Hrlt HsD M TR Yn rho w; lia)).
  assert (Hsl : sl <= scN P).
  { destruct (N.le_gt_cases sl (scN P)) as [|Hgt]; [assumption|exfalso].
    pose proof (psi_mono F sl (sl - scN P) HF ltac:(cbn [maxSN]; exact Hslm) ltac:((clear - E4 ET0 ET0' ETv HP HT128 Hgt Hm4 Hr4 Hrbig Hrlt HsD M TR Yn rho sl w; lia))) as Hmono.
    replace (sl - (sl - scN P)) with (scN P) in Hmono by (clear - E4 ET0 ET0' ETv HP HT128 Hgt Hm4 Hr4 Hrbig Hrlt HsD M TR Yn rho sl w; lia). unfold psiC in Hpsi. (clear - ET0 ET0' ETv HP HT128 Hm4 Hmono Hpsi Hr4 Hrbig M Yn sl w; lia). }
  set (k := scN P - sl).
  assert (Hk : k <= scN P) by (unfold k; (clear - E4 ET0 ET0' ETv HP HT128 Hm4 Hr4 Hrbig Hrlt HsD M TR Yn rho sl w; lia)).
  assert (Esl : scN P - k = sl) by (unfold k; (clear - E4 ET0 ET0' ETv HP HT128 Hm4 Hr4 Hrbig Hrlt HsD Hsl M TR Yn rho sl w; lia)).
  pose proof (used_psi F (scN P) k HF Hscm Hk) as Hu. rewrite Esl, Hpsi in Hu. unfold psiC in Hu.
  assert (Hused : usedFN F (scN P) k = r - 3) by (clear - E4 ET0 ET0' ETv HP HT128 Hm4 Hr4 Hrbig Hrlt HsD Hu M TR Yn k rho w; lia).
  assert (Hk21 : 21 <= k).
  { pose proof (cells_fam F sl HF ltac:(cbn [maxSN]; exact Hslm)) as Ec.
    cbn [levF baseF tlen tc length] in Ec. rewrite Hrr in Ec. unfold gB in Ec. rewrite Hblk in Ec.
    pose proof (cellsW_le w) as Hcw. rewrite Hlen in Hcw.
    assert (Hhd : hdF F sl <= 1) by (rewrite Hh; destruct hb; cbn; lia).
    unfold psiC, psi in Hpsi.
    assert (Hcp : (0 <= Z.of_nat (cellsFN F (scN P)))%Z) by lia.
    unfold RloN2 in Hlo. unfold k. (clear - E4 ET0 ET0' ETv Ec Esl HP HT128 Hcp Hcw Hhd Hlo Hpsi Hrbig Hrlt HsD Hu Hused M TR Yn k rho sl w; lia). }
  set (w' := wOut u) in *.
  assert (Hlen' : length w' = S P).
  { unfold w', wOut. unfold w, wIn in Hlen. rewrite length_app in *. cbn [length] in *. (clear - E4 ET0 ET0' ETv HP HT128 Hk21 Hlen Hm4 Hrbig Hrlt HsD Hu Hused M TR Yn k rho sl w; lia). }
  set (rho' := valW w').
  destruct (okW_blk w' Hok') as [Hrlt' Hblk']. rewrite Hlen' in Hrlt', Hblk'. fold rho' in Hrlt', Hblk'.
  pose proof (T_rel w') as TR'. fold rho' in TR'.
  pose proof (Tv_wOut u) as ETo. pose proof (sD_wOut u) as ESo. fold w w' in ETo, ESo.
  assert (Erho' : rho' + 31 = rho + T0) by (clear - E4 ESo ET0 ET0' ETo ETv HP HT128 HYm Hk21 Hm4 Hrbig Hrlt Hrr HsD Hu Hused M TR TR' Yn k rho rho' sl w w'; lia).
  assert (Hr1' : 1 <= rho') by (clear - ET0' ETv Erho' HP HT128 Hrbig HsD M TR Yn rho rho' w; lia).
  set (s' := stOf (S P) hb rho').
  destruct (stOf_spec (S P) hb rho' Hrlt' Hr1') as (Hh' & Hrr' & Hoff' & Hsm'). fold s' in Hh', Hrr', Hoff', Hsm'.
  assert (Es' : s' + 31 = sl + Yn).
  { unfold s', sl, stOf, offR. cbn [isOdd levF]. rewrite ET0, LpN_S.
    destruct hb; cbn [regN N.eqb Pos.eqb]; (first [clear - E4 Erho' M rho rho' w; lia | clear - Erho' rho rho' w; lia | lia]). }
  assert (ES : exS2 P r = s') by (unfold exS2; fold Yn; rewrite <- Esl0; (clear - E4 ET0 Es' M Yn rho s' sl w; lia)).
  assert (EN : exN2 P r = 3 * k + 104) by (unfold exN2; rewrite <- Esl0; reflexivity).
  rewrite ES, EN. split; [exact Hsm'|]. split; [(clear - E4 ET0 ET0' ETv HP HT128 Hk21 Hrbig Hrlt HsD M TR Yn k rho sl w; lia)|].
  split; [|split].
  -  unfold KU, AP. unfold Y1, AP in EYn. rewrite !N2Z.inj_add, !N2Z.inj_mul. unfold k. (clear - EYn Es' Hk21 Hrbig Hu Hused Yn k rho s' sl w; lia).
  -
    assert (HF' : famOK F') by (right; reflexivity).
    assert (Hpsi' : (psi F' s' + 100 = 4 * Z.of_N Yn + Kc F' 1)%Z).
    { unfold s', rho'. rewrite (stOf_psi_fz (S P) hb w' Hok' (fzl_wOut u Hnu) Hlen' Hr1'). unfold w'.
      rewrite (nfrz_wOut u Hnu). fold w'.
      destruct hb; cbn [regN]; (first [clear - EK' ESo ET0 ETv Erho' M TR TR' Yn rho rho' w w'; lia | clear - ESo ET0 ETv Erho' TR TR' Yn rho rho' w w'; lia | lia]). }
    pose proof (used_psi F' s' s' HF' ltac:(cbn [maxSN]; exact Hsm') (N.le_refl _)) as Hu'.
    rewrite N.sub_diag in Hu'.
    unfold bOf. rewrite !N2Z.inj_add, Hu', !nat_N_Z. unfold KR.
    unfold Y1 in EYn. (clear - E4 ET0 ET0' ETv EYn HP HT128 Hk21 Hm4 Hpsi' Hrbig Hrlt HsD Hu Hused M TR Yn k rho s' sl w; lia).
  -
    intros l G2 rr HG2.
    destruct (phiFN_O P (scN P)) as [Ep1 Ep2].
    assert (Esc : N.to_nat (scN P) = (2 * Lp P - 2)%nat) by (pose proof (LpN_eq P) as EL; clear - EL HL5; unfold scN; lia).
    assert (Hur : usedFN F (scN P) k <= r) by (clear - Hused Hrbig; lia).
    assert (Hone : r - (r - 3) = 3) by (clear - Hrbig; lia).
    assert (H65 : 65 <= 3 * k + 2) by (clear - Hk21; lia).
    rewrite Esc in Ep1.
    destruct (phi_jump_N F (scN P) k r l 2 ([S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) HF Hscm Hk Hur)
      as (t & _ & Rj).
    rewrite Ep1, Ep2, Esl, Hused, Hone in Rj.
    eapply evstep_trans; [apply multistep_evstep_iff; exists t; exact Rj|].
    destruct (phiFN_O P sl) as [Eq1 Eq2]. rewrite Eq2.
    pose proof (stOf_phi P hb rho Hrlt Hr1) as Ed. fold sl in Ed. rewrite Hblk in Ed.
    unfold w in Ed. rewrite (dg_wIn u) in Ed.
    set (U := (hdd hb :: dg u)%nat).
    assert (EU : fst (phiFN F sl) = [2%nat] ++ U ++ [1; 1; 0; 1; 0; 2; 0]%nat).
    { rewrite Ed. unfold U. cbn [app]. rewrite <- !app_assoc. reflexivity. }
    assert (HU : Forall (fun d => (d <= 1)%nat) U).
    { unfold U. constructor; [destruct hb; cbn; lia|]. apply dg_le1. exact Hnu. }
    rewrite EU.
    replace (3 * N.to_nat k + 2)%nat with (N.to_nat (3 * k + 2)) by (clear; lia).
    destruct (cfz_run l (3 * k + 2) G2 U rr H65 HG2 HU) as (tc0 & _ & Rc & _).
    change (N.to_nat 3) with 3%nat.
    replace (3 * k + 2 + 102) with (3 * k + 104) in Rc by (clear; lia).
    eapply evstep_trans; [apply multistep_evstep_iff; exists tc0; exact Rc|].
    destruct (phiFN_O (S P) s') as [Er1 _].
    pose proof (stOf_phi (S P) hb rho' Hrlt' Hr1') as Ed'. fold s' in Ed'. rewrite Hblk' in Ed'.
    unfold w' in Ed'. rewrite (dg_wOut u) in Ed'.
    assert (EO : [2%nat] ++ U ++ [0; 0; 1; 1; 1; 1; 0; 2; 0]%nat = phiO (S P) (N.to_nat s')).
    { rewrite <- Er1, Ed'. unfold U. cbn [app]. rewrite <- !app_assoc. reflexivity. }
    rewrite EO. apply evstep_refl.
Qed.
Theorem e12_unit2 s n G G2 l0 rr : s <= 2 * LpN (S P) -> bOf (S P) s <= G -> LandP2 P (G - bOf (S P) s) -> 4096 <= G2 ->
  let r := G - bOf (S P) s in
  exS2 P r <= 2 * LpN (S P) /\ 65 <= exN2 P r /\
    (3 * Z.of_N (exS2 P r) + Z.of_N (exN2 P r) + 3 * Z.of_N r = KU P)%Z /\
    (Z.of_N (bOf (S P) (exS2 P r)) + 96 = KR P - 4 * Z.of_N r)%Z /\
    cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s)))
         (tc t1 *> [S0]^^(N.to_nat G) *> [S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) -[tm]->*
    cfgR (ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n]%nat) (N.to_nat (exN2 P r)) (enc (phiO (S P) (N.to_nat (exS2 P r))))
         (tc t1 *> [S0]^^(N.to_nat (G2 - 100)) *> rr).
Proof.
  intros Hs Hb HL HG2 r.
  destruct (e12_child2 _ HL) as (Hs' & Hn' & HU & HR & Run).
  split; [exact Hs'|]. split; [exact Hn'|]. split; [exact HU|]. split; [exact HR|].
  pose proof (flevel_bOf (S P) s G ltac:(lia) Hb) as Ef.
  destruct (flevel_spec (S P) t1 s G _ l0 (N.to_nat n) ([S1]^^6 *> [S0]^^(N.to_nat G2) *> rr)
              (or_intror eq_refl) ltac:(lia) Hs Ef) as (_ & R1).
  eapply evstep_trans; [exact R1|].
  replace (S P - 1)%nat with P by lia.
  exact (Run _ G2 rr HG2).
Qed.
End Unit2.
