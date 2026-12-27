From L3 Require Import b2_to_r6_sym c0_to_c0_closure d31_to_e16_pi d40_to_r20_jumpc.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e15_psi.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3r19_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3r13_psi
 lin3e9_unit lin3e15_psi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Record ucl := mkU { ub : N; uvi : list ps; uvo : list ps; udc : N; ue : N }.
Definition URun (c : ucl) : Prop := forall l (n x : N) U rr, 65 <= n -> 4096 <= x -> Forall (fun d => (d <= 1)%nat) U ->
  cfgR l (N.to_nat n) (enc ([2%nat] ++ U ++ dg (uvi c) ++ [0%nat]))
       (tc t1 *> [S0]^^(N.to_nat (ub c)) *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->*
  cfgR l (N.to_nat (n + udc c)) (enc ([2%nat] ++ U ++ dg (uvo c) ++ [0%nat])) (tc t1 *> [S0]^^(N.to_nat (x - ue c)) *> rr).
Definition uAl (c : ucl) : Z := (Ev (uvo c) - 4 * Ev (uvi c))%Z.
Definition uKp (c : ucl) : Z := (Z.of_N (cellsW (uvo c)) - Z.of_N (cellsW (uvi c)) + 2)%Z.
Definition uOK (c : ucl) : bool :=
  (ub c <? 4) && Nat.eqb (length (uvo c)) (S (length (uvi c))) && (1 <=? idx (uvi c)) && (1 <=? idx (uvo c)) &&
  (3 * Z.of_N (ub c) + uAl c + uKp c + Z.of_N (udc c) =? 30)%Z &&
  (4 * Z.of_N (ub c) + uAl c + Z.of_N (ue c) =? 28)%Z.
Definition RloG (c : ucl) (P : nat) : N := 9 * N.of_nat P + 108 + ub c.
Definition LandW (c : ucl) (P : nat) (r : N) (u : list ps) (hb : bool) : Prop :=
  r mod 4 = ub c /\ RloG c P <= r /\ NF u /\ length (u ++ uvi c) = P /\ okG (u ++ uvi c) /\ okG (u ++ uvo c) /\
  (Ev (u ++ uvi c) + (if hb then 4 ^ Z.of_nat (S P) else 0) = Y1 P r)%Z.
Definition LandG (c : ucl) (P : nat) (r : N) : Prop := exists u hb, LandW c P r u hb.
Definition slG (c : ucl) (P : nat) (u : list ps) (hb : bool) : N := stOf P hb (idx (u ++ uvi c)).
Definition exSG (c : ucl) (P : nat) (u : list ps) (hb : bool) : N := stOf (S P) hb (idx (u ++ uvo c)).
Definition exNG (c : ucl) (P : nat) (u : list ps) (hb : bool) : N := 3 * (scN P - slG c P u hb) + 2 + udc c.
Lemma cellsW_le' w : cellsW w <= 3 * N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
Lemma dg_le1' w : NF w -> Forall (fun d => (d <= 1)%nat) (dg w).
Proof.
  induction 1 as [|x w Hx Hw IH]; [constructor|]. cbn [dg]. apply Forall_app. split; [|exact IH].
  destruct x; cbn in Hx; try discriminate; repeat constructor; lia.
Qed.
Section UnitG.
Variable c : ucl.
Hypothesis Hok : uOK c = true.
Hypothesis Hrun : URun c.
Variable P : nat.
Hypothesis HP : (1 <= P)%nat.
Local Notation F := (FO P t1).
Local Notation F' := (FO (S P) t1).
Theorem eG_child_w r u hb : LandW c P r u hb ->
  let s' := exSG c P u hb in let n' := exNG c P u hb in
  s' <= 2 * LpN (S P) /\ 65 <= n' /\
    (3 * Z.of_N s' + Z.of_N n' + 3 * Z.of_N r = KU P)%Z /\
    (Z.of_N (bOf (S P) s') + Z.of_N (ue c) - 4 = KR P - 4 * Z.of_N r)%Z /\
    forall l G2 rr, 4096 <= G2 ->
      cfgR l 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(N.to_nat r) *> [S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) -[tm]->*
      cfgR l (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat (G2 - ue c)) *> rr).
Proof.
  intros (Hm4 & Hlo & Hnu & Hlen & Hokw & Hokw' & HY). cbv zeta.
  unfold uOK in Hok.
  apply andb_prop in Hok as [Hk0 HC2]. apply andb_prop in Hk0 as [Hk0 HC1]. apply andb_prop in Hk0 as [Hk0 Hi2].
  apply andb_prop in Hk0 as [Hk0 Hi1]. apply andb_prop in Hk0 as [Hb4 Hl2].
  apply N.ltb_lt in Hb4. apply Nat.eqb_eq in Hl2. apply N.leb_le in Hi1, Hi2. apply Z.eqb_eq in HC1, HC2.
  unfold uAl in HC1, HC2. unfold uKp in HC1.
  pose proof (LpN_ge5 P HP) as HL5. pose proof (pow4_Lp P) as E4.
  set (M := 4 ^ N.of_nat (S P)) in *.
  assert (HM : (Z.of_N M = 4 ^ Z.of_nat (S P))%Z).
  { unfold M. rewrite N2Z.inj_pow, nat_N_Z. reflexivity. }
  rewrite <- HM in HY.
  set (w := u ++ uvi c) in *. set (w' := u ++ uvo c) in *.
  assert (Hlen' : length w' = S P).
  { unfold w', w in *. rewrite length_app in *. lia. }
  pose proof (Kc_reg P) as EK. fold M in EK.
  pose proof (Kc_reg (S P)) as EK'. rewrite (pow4_S (S P)) in EK'. fold M in EK'.
  destruct (okG_blk w Hokw) as (Hfw & Hrlt & Hblk). rewrite Hlen in Hrlt, Hblk.
  destruct (okG_blk w' Hokw') as (Hfw' & Hrlt' & Hblk'). rewrite Hlen' in Hrlt', Hblk'.
  set (rho := idx w) in *. set (rho' := idx w') in *.
  assert (Hr1 : 1 <= rho) by (pose proof (idx_app_ge u (uvi c) Hnu); unfold rho, w; (clear - H HP Hi1;lia)).
  assert (Hr1' : 1 <= rho') by (pose proof (idx_app_ge u (uvo c) Hnu); unfold rho', w'; lia).
  pose proof (idx3 w Hfw) as I3. pose proof (idx3 w' Hfw') as I3'. fold rho in I3. fold rho' in I3'.
  rewrite Hlen in I3. rewrite Hlen' in I3'.
  assert (EEv : (Ev w' = 4 * Ev w + (Ev (uvo c) - 4 * Ev (uvi c)))%Z).
  { unfold w, w'. rewrite !(Ev_app u) by exact Hnu. rewrite Hl2, Nat2Z.inj_succ, Z.pow_succ_r by (clear;lia). (clear; lia). }
  assert (ECw : (Z.of_N (cellsW w') - Z.of_N (cellsW w) = Z.of_N (cellsW (uvo c)) - Z.of_N (cellsW (uvi c)))%Z).
  { unfold w, w'. rewrite !cellsW_app'. clear;lia. }
  set (sl := stOf P hb rho).
  destruct (stOf_spec P hb rho Hrlt Hr1) as (Hh & Hrr & Hoff & Hslm). fold sl in Hh, Hrr, Hoff, Hslm.
  assert (HF : famOK F) by (right; reflexivity).
  assert (Hscm : scN P <= maxSN F) by (unfold scN; cbn [maxSN]; (clear - HL5 HP;lia)).
  assert (Hr4 : (4 * Z.of_N (r / 4) = Z.of_N r - Z.of_N (ub c))%Z).
  { pose proof (N.div_mod r 4 ltac:((clear; lia))) as D. rewrite Hm4 in D. (clear - D HP Hm4; lia). }
  assert (EY1 : (Y1 P r = AP P - Z.of_N r + Z.of_N (ub c))%Z) by (unfold Y1; (clear - HP Hm4 Hr4; lia)).
  assert (Hpsi : psi F sl = (psiC P - 4 * Z.of_N (r / 4))%Z).
  { unfold sl, rho. rewrite (stOf_psi_G P hb w Hokw Hlen Hr1).
    assert (EY : (Ev w + Kc F (regN hb) = Y1 P r + Kc F 1)%Z) by (destruct hb; cbn [regN]; (first [clear - EK HP HY Hm4 Hr4 M w; lia | clear - HP HY Hm4 Hr4 w; lia | lia])).
    rewrite EY. unfold Y1, AP. (clear; lia). }
  assert (Hrbig : 108 + ub c <= r) by (unfold RloG in Hlo; (clear - HP Hlo Hm4 Hr4; lia)).
  assert (Hsl : sl <= scN P).
  { destruct (N.le_gt_cases sl (scN P)) as [|Hgt]; [assumption|exfalso].
    pose proof (psi_mono F sl (sl - scN P) HF ltac:(cbn [maxSN]; exact Hslm) ltac:((clear - HP Hgt Hm4 Hr4 sl; lia))) as Hmono.
    replace (sl - (sl - scN P)) with (scN P) in Hmono by (clear - HP Hgt Hm4 Hr4 sl; lia). unfold psiC in Hpsi. (clear - HP Hm4 Hmono Hpsi Hr4 Hrbig sl; lia). }
  set (k := scN P - sl).
  assert (Hk : k <= scN P) by (unfold k; (clear - HP Hm4 Hr4 sl; lia)).
  assert (Esl : scN P - k = sl) by (unfold k; (clear - HP Hm4 Hr4 Hsl sl; lia)).
  pose proof (used_psi F (scN P) k HF Hscm Hk) as Hu. rewrite Esl, Hpsi in Hu. unfold psiC in Hu.
  assert (Hused : usedFN F (scN P) k = r - ub c) by (clear - HP Hm4 Hr4 Hrbig Hu k; lia).
  assert (Hk21 : 21 <= k).
  { pose proof (cells_fam F sl HF ltac:(cbn [maxSN]; exact Hslm)) as Ec.
    cbn [levF baseF tlen tc length] in Ec. rewrite Hrr in Ec. unfold gB in Ec. rewrite Hblk in Ec.
    pose proof (cellsW_le' w) as Hcw. rewrite Hlen in Hcw.
    assert (Hhd : hdF F sl <= 1) by (rewrite Hh; destruct hb; cbn; (clear; lia)).
    unfold psiC, psi in Hpsi.
    assert (Hcp : (0 <= Z.of_nat (cellsFN F (scN P)))%Z) by (clear; lia).
    unfold RloG in Hlo. unfold k. (clear - Ec Esl HP Hcp Hcw Hhd Hlo Hpsi Hrbig Hu Hused k sl w; lia). }
  set (s' := stOf (S P) hb rho').
  destruct (stOf_spec (S P) hb rho' Hrlt' Hr1') as (Hh' & Hrr' & Hoff' & Hsm'). fold s' in Hh', Hrr', Hoff', Hsm'.
  assert (Es' : (3 * Z.of_N s' = 3 * Z.of_N sl + 3 * Y1 P r + (Ev (uvo c) - 4 * Ev (uvi c))
                                 + (Z.of_N (cellsW (uvo c)) - Z.of_N (cellsW (uvi c)) + 2))%Z).
  { unfold s', sl, stOf, offR. cbn [isOdd levF]. rewrite LpN_S.
    rewrite Nat2Z.inj_succ in I3'.
    destruct hb; cbn [regN N.eqb Pos.eqb]; (first [clear - E4 ECw EEv HP HY Hk21 Hm4 Hrbig Hu Hused I3 I3' M k rho rho' sl w w'; lia | clear - ECw EEv HP HY Hk21 Hm4 Hrbig Hu Hused I3 I3' k rho rho' sl w w'; lia | lia]). }
  change (exSG c P u hb) with s'.
  assert (EN : exNG c P u hb = 3 * k + 2 + udc c) by reflexivity.
  rewrite EN. split; [exact Hsm'|]. split; [(clear - ECw EEv Esl HC1 HP Hk21 Hlen Hrbig Hrr Hrr' Hu Hused I3 I3' k rho rho' s' sl w w'; lia)|].
  split; [|split].
  - unfold KU. rewrite !N2Z.inj_add, !N2Z.inj_mul. unfold k. (clear - ECw EEv EY1 Es' Esl HC1 HP Hk21 Hlen Hm4 Hrbig Hrr Hrr' Hu Hused I3 I3' k rho rho' s' sl w w'; lia).
  - assert (HF' : famOK F') by (right; reflexivity).
    assert (Hpsi' : (psi F' s' = 4 * Y1 P r + (Ev (uvo c) - 4 * Ev (uvi c)) + Kc F' 1)%Z).
    { unfold s', rho'. rewrite (stOf_psi_G (S P) hb w' Hokw' Hlen' Hr1'), EEv.
      destruct hb; cbn [regN]; (first [clear - E4 ECw EEv EK' Es' Esl HP HY Hk21 Hm4 Hrbig Hrr Hrr' Hu Hused I3 I3' M k rho rho' s' sl w w'; lia | clear - HP HY Hk21 Hm4 Hrbig Hu Hused k sl w; lia | lia]). }
    pose proof (used_psi F' s' s' HF' ltac:(cbn [maxSN]; exact Hsm') (N.le_refl _)) as Hu'.
    rewrite N.sub_diag in Hu'.
    unfold bOf. rewrite !N2Z.inj_add, Hu', Hpsi', !nat_N_Z. unfold KR. (clear - EY1 HC2 HP Hk21 Hm4 Hrbig Hu Hused k sl; lia).
  - intros l G2 rr HG2.
    destruct (phiFN_O P (scN P)) as [Ep1 Ep2].
    assert (Esc : N.to_nat (scN P) = (2 * Lp P - 2)%nat) by (pose proof (LpN_eq P) as EL; clear - EL HL5; unfold scN; lia).
    assert (Hur : usedFN F (scN P) k <= r) by (clear - Hused Hrbig; lia).
    assert (Hone : r - (r - ub c) = ub c) by (clear - Hrbig; lia).
    assert (H65 : 65 <= 3 * k + 2) by (clear - Hk21; lia).
    rewrite Esc in Ep1.
    destruct (phi_jump_N F (scN P) k r l 2 ([S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) HF Hscm Hk Hur)
      as (t & _ & Rj).
    rewrite Ep1, Ep2, Esl, Hused, Hone in Rj.
    eapply evstep_trans; [apply multistep_evstep_iff; exists t; exact Rj|].
    destruct (phiFN_O P sl) as [Eq1 Eq2]. rewrite Eq2.
    pose proof (stOf_phi P hb rho Hrlt Hr1) as Ed. fold sl in Ed. rewrite Hblk in Ed.
    unfold w in Ed. rewrite dg_app in Ed.
    set (U := (hdd hb :: dg u)%nat).
    assert (EU : fst (phiFN F sl) = [2%nat] ++ U ++ dg (uvi c) ++ [0%nat]).
    { rewrite Ed. unfold U. cbn [app]. rewrite <- !app_assoc. reflexivity. }
    assert (HU : Forall (fun d => (d <= 1)%nat) U).
    { unfold U. constructor; [destruct hb; cbn; (clear; lia)|]. apply dg_le1'. exact Hnu. }
    rewrite EU.
    replace (3 * N.to_nat k + 2)%nat with (N.to_nat (3 * k + 2)) by (clear; lia).
    pose proof (Hrun l (3 * k + 2) G2 U rr H65 HG2 HU) as Rc.
    eapply evstep_trans; [exact Rc|].
    destruct (phiFN_O (S P) s') as [Er1 _].
    pose proof (stOf_phi (S P) hb rho' Hrlt' Hr1') as Ed'. fold s' in Ed'. rewrite Hblk' in Ed'.
    unfold w' in Ed'. rewrite dg_app in Ed'.
    assert (EO : [2%nat] ++ U ++ dg (uvo c) ++ [0%nat] = phiO (S P) (N.to_nat s')).
    { rewrite <- Er1, Ed'. unfold U. cbn [app]. rewrite <- !app_assoc. reflexivity. }
    rewrite EO. apply evstep_refl.
Qed.
Theorem eG_unit_w s n G G2 l0 rr u hb : s <= 2 * LpN (S P) -> bOf (S P) s <= G ->
  LandW c P (G - bOf (S P) s) u hb -> 4096 <= G2 ->
  let r := G - bOf (S P) s in let s' := exSG c P u hb in let n' := exNG c P u hb in
  s' <= 2 * LpN (S P) /\ 65 <= n' /\
    (3 * Z.of_N s' + Z.of_N n' + 3 * Z.of_N r = KU P)%Z /\
    (Z.of_N (bOf (S P) s') + Z.of_N (ue c) - 4 = KR P - 4 * Z.of_N r)%Z /\
    cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s)))
         (tc t1 *> [S0]^^(N.to_nat G) *> [S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) -[tm]->*
    cfgR (ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n]%nat) (N.to_nat n') (enc (phiO (S P) (N.to_nat s')))
         (tc t1 *> [S0]^^(N.to_nat (G2 - ue c)) *> rr).
Proof.
  intros Hs Hb HL HG2 r s' n'.
  destruct (eG_child_w _ u hb HL) as (Hs' & Hn' & HU & HR & Run).
  split; [exact Hs'|]. split; [exact Hn'|]. split; [exact HU|]. split; [exact HR|].
  pose proof (flevel_bOf (S P) s G ltac:(lia) Hb) as Ef.
  destruct (flevel_spec (S P) t1 s G _ l0 (N.to_nat n) ([S1]^^6 *> [S0]^^(N.to_nat G2) *> rr)
              (or_intror eq_refl) ltac:(lia) Hs Ef) as (_ & R1).
  eapply evstep_trans; [exact R1|].
  replace (S P - 1)%nat with P by lia.
  exact (Run _ G2 rr HG2).
Qed.
End UnitG.
Theorem eG_unit c P : uOK c = true -> URun c -> (1 <= P)%nat ->
  forall s n G G2 l0 rr, s <= 2 * LpN (S P) -> bOf (S P) s <= G -> LandG c P (G - bOf (S P) s) -> 4096 <= G2 ->
  exists s' n', s' <= 2 * LpN (S P) /\ 65 <= n' /\
    (3 * Z.of_N s' + Z.of_N n' + 3 * Z.of_N (G - bOf (S P) s) = KU P)%Z /\
    (Z.of_N (bOf (S P) s') + Z.of_N (ue c) - 4 = KR P - 4 * Z.of_N (G - bOf (S P) s))%Z /\
    cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s)))
         (tc t1 *> [S0]^^(N.to_nat G) *> [S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) -[tm]->*
    cfgR (ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n]%nat) (N.to_nat n') (enc (phiO (S P) (N.to_nat s')))
         (tc t1 *> [S0]^^(N.to_nat (G2 - ue c)) *> rr).
Proof.
  intros Hok Hrun HP s n G G2 l0 rr Hs Hb (u & hb & HL) HG2.
  exists (exSG c P u hb), (exNG c P u hb).
  exact (eG_unit_w c Hok Hrun P HP s n G G2 l0 rr u hb Hs Hb HL HG2).
Qed.
