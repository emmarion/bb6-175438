From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e17_abs lin3e20_asc lin3e9_inv.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3r19_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3r13_psi lin3e9_unit lin3e15_psi lin3e15_ucls lin3e17_word.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition evOK (c : ucl) : bool :=
  (ub c <? 4) && Nat.eqb (length (uvo c)) (S (length (uvi c))) && (1 <=? idx (uvi c)) && ((1 <=? idx (uvo c)) || Nat.leb (length (uvi c)) 1) &&
  (3 * Z.of_N (ub c) + uAl c + uKp c + Z.of_N (udc c) =? 6)%Z &&
  (4 * Z.of_N (ub c) + uAl c + Z.of_N (ue c) =? 4)%Z.
Definition EvRun (c : ucl) : Prop := forall l (n x : N) hb u rr, 65 <= n -> 4096 <= x -> NF u ->
  cfgR l (N.to_nat n) (enc ([2%nat] ++ (hdd hb :: dg u) ++ dg (uvi c) ++ [0%nat]))
       (tc t1 *> [S0]^^(N.to_nat (ub c)) *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->*
  cfgR l (N.to_nat (n + udc c)) (enc ([2%nat] ++ (hdd hb :: dg u) ++ dg (uvo c) ++ [0%nat])) (tc t1 *> [S0]^^(N.to_nat (x - ue c)) *> rr).
Definition evcls (y : ps) : ucl := mkU 2 [y] [pinc y; pB] 3 4.
Definition event : ucl := mkU 2 [pB; pDp] [pC; pB; pB] 6 4.
Lemma reg_split hb u v : reg hb (u ++ v) = enc ([2%nat] ++ (hdd hb :: dg u) ++ dg v ++ [0%nat]).
Proof. unfold reg. rewrite dg_app. cbn [app]. rewrite <- !app_assoc. reflexivity. Qed.
Lemma evcls_ok y : nfz y = true -> evOK (evcls y) = true.
Proof. destruct y; intro H; try discriminate H; reflexivity. Qed.
Lemma event_ok : evOK event = true. Proof. reflexivity. Qed.
Lemma evcls_run y : nfz y = true -> EvRun (evcls y).
Proof.
  intros Hy l n x hb u rr Hn Hx Hu. cbn [ub uvi uvo udc ue evcls]. rewrite <- !reg_split.
  replace (N.to_nat (n + 3)) with (3 + N.to_nat n)%nat by lia.
  exact (progress_evstep _ _ _ (cont_gen hb u y x l (N.to_nat n) rr Hu Hy ltac:(lia))).
Qed.
Lemma event_run : EvRun event.
Proof.
  intros l n x hb u rr Hn Hx Hu. cbn [ub uvi uvo udc ue event]. rewrite <- !reg_split.
  replace (N.to_nat (n + 6)) with (6 + N.to_nat n)%nat by lia.
  exact (progress_evstep _ _ _ (cont_ent hb u x l (N.to_nat n) rr Hu ltac:(lia))).
Qed.
Section UnitEv.
Variable c : ucl.
Hypothesis Hok : evOK c = true.
Hypothesis Hrun : EvRun c.
Variable P : nat.
Hypothesis HP : (2 <= P)%nat.
Local Notation F := (FO P t1).
Local Notation F' := (FO (S P) t1).
Theorem ev_child_w r u hb : LandW c P r u hb ->
  let s' := exSG c P u hb in let n' := exNG c P u hb in
  s' <= 2 * LpN (S P) /\ 65 <= n' /\
    (3 * Z.of_N s' + Z.of_N n' + 3 * Z.of_N r = KU P - 24)%Z /\
    (Z.of_N (bOf (S P) s') + Z.of_N (ue c) - 4 = KR P - 4 * Z.of_N r - 24)%Z /\
    forall l G2 rr, 4096 <= G2 ->
      cfgR l 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(N.to_nat r) *> [S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) -[tm]->*
      cfgR l (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat (G2 - ue c)) *> rr).
Proof.
  intros (Hm4 & Hlo & Hnu & Hlen & Hokw & Hokw' & HY). cbv zeta.
  unfold evOK in Hok.
  apply andb_prop in Hok as [Hk0 HC2]. apply andb_prop in Hk0 as [Hk0 HC1]. apply andb_prop in Hk0 as [Hk0 Hi2].
  apply andb_prop in Hk0 as [Hk0 Hi1]. apply andb_prop in Hk0 as [Hb4 Hl2].
  apply N.ltb_lt in Hb4. apply Nat.eqb_eq in Hl2. apply N.leb_le in Hi1. apply Z.eqb_eq in HC1, HC2.
  unfold uAl in HC1, HC2. unfold uKp in HC1.
  pose proof (LpN_ge5 P ltac:(lia)) as HL5. pose proof (pow4_Lp P) as E4.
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
  assert (Hr1 : 1 <= rho) by (pose proof (idx_app_ge u (uvi c) Hnu); unfold rho, w; lia).
  assert (Hr1' : 1 <= rho').
  { unfold rho', w'. destruct u as [|x0 u0].
    - cbn [app] in *. apply orb_prop in Hi2 as [Hi2|Hi2]; [apply N.leb_le in Hi2; exact Hi2|].
      apply Nat.leb_le in Hi2. unfold w in Hlen. cbn [app] in Hlen. lia.
    - inversion Hnu as [|? ? Hx0 Hu0]; subst. exact (lin3e17_abs.idx_ge1_cons x0 _ Hx0 Hokw'). }
  pose proof (idx3 w Hfw) as I3. pose proof (idx3 w' Hfw') as I3'. fold rho in I3. fold rho' in I3'.
  rewrite Hlen in I3. rewrite Hlen' in I3'.
  assert (EEv : (Ev w' = 4 * Ev w + (Ev (uvo c) - 4 * Ev (uvi c)))%Z).
  { unfold w, w'. rewrite !(Ev_app u) by exact Hnu. rewrite Hl2, Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. }
  assert (ECw : (Z.of_N (cellsW w') - Z.of_N (cellsW w) = Z.of_N (cellsW (uvo c)) - Z.of_N (cellsW (uvi c)))%Z).
  { unfold w, w'. rewrite !cellsW_app'. lia. }
  set (sl := stOf P hb rho).
  destruct (stOf_spec P hb rho Hrlt Hr1) as (Hh & Hrr & Hoff & Hslm). fold sl in Hh, Hrr, Hoff, Hslm.
  assert (HF : famOK F) by (right; reflexivity).
  assert (Hscm : scN P <= maxSN F) by (unfold scN; cbn [maxSN]; lia).
  assert (Hr4 : (4 * Z.of_N (r / 4) = Z.of_N r - Z.of_N (ub c))%Z).
  { pose proof (N.div_mod r 4 ltac:(lia)) as D. rewrite Hm4 in D. lia. }
  assert (EY1 : (Y1 P r = AP P - Z.of_N r + Z.of_N (ub c))%Z) by (unfold Y1; lia).
  assert (Hpsi : psi F sl = (psiC P - 4 * Z.of_N (r / 4))%Z).
  { unfold sl, rho. rewrite (stOf_psi_G P hb w Hokw Hlen Hr1).
    assert (EY : (Ev w + Kc F (regN hb) = Y1 P r + Kc F 1)%Z) by (destruct hb; cbn [regN]; lia).
    rewrite EY. unfold Y1, AP. lia. }
  assert (Hrbig : 108 + ub c <= r) by (unfold RloG in Hlo; lia).
  assert (Hsl : sl <= scN P).
  { destruct (N.le_gt_cases sl (scN P)) as [|Hgt]; [assumption|exfalso].
    pose proof (psi_mono F sl (sl - scN P) HF ltac:(cbn [maxSN]; exact Hslm) ltac:(lia)) as Hmono.
    replace (sl - (sl - scN P)) with (scN P) in Hmono by lia. unfold psiC in Hpsi. lia. }
  set (k := scN P - sl).
  assert (Hk : k <= scN P) by (unfold k; lia).
  assert (Esl : scN P - k = sl) by (unfold k; lia).
  pose proof (used_psi F (scN P) k HF Hscm Hk) as Hu. rewrite Esl, Hpsi in Hu. unfold psiC in Hu.
  assert (Hused : usedFN F (scN P) k = r - ub c) by lia.
  assert (Hk21 : 21 <= k).
  { pose proof (cells_fam F sl HF ltac:(cbn [maxSN]; exact Hslm)) as Ec.
    cbn [levF baseF tlen tc length] in Ec. rewrite Hrr in Ec. unfold gB in Ec. rewrite Hblk in Ec.
    pose proof (cellsW_le' w) as Hcw. rewrite Hlen in Hcw.
    assert (Hhd : hdF F sl <= 1) by (rewrite Hh; destruct hb; cbn; lia).
    unfold psiC, psi in Hpsi.
    assert (Hcp : (0 <= Z.of_nat (cellsFN F (scN P)))%Z) by lia.
    unfold RloG in Hlo. unfold k. lia. }
  set (s' := stOf (S P) hb rho').
  destruct (stOf_spec (S P) hb rho' Hrlt' Hr1') as (Hh' & Hrr' & Hoff' & Hsm'). fold s' in Hh', Hrr', Hoff', Hsm'.
  assert (Es' : (3 * Z.of_N s' = 3 * Z.of_N sl + 3 * Y1 P r + (Ev (uvo c) - 4 * Ev (uvi c))
                                 + (Z.of_N (cellsW (uvo c)) - Z.of_N (cellsW (uvi c)) + 2))%Z).
  { unfold s', sl, stOf, offR. cbn [isOdd levF]. rewrite LpN_S.
    rewrite Nat2Z.inj_succ in I3'.
    destruct hb; cbn [regN N.eqb Pos.eqb]; lia. }
  change (exSG c P u hb) with s'.
  assert (EN : exNG c P u hb = 3 * k + 2 + udc c) by reflexivity.
  rewrite EN. split; [exact Hsm'|]. split; [lia|].
  split; [|split].
  - unfold KU. rewrite !N2Z.inj_add, !N2Z.inj_mul. unfold k. lia.
  - assert (HF' : famOK F') by (right; reflexivity).
    assert (Hpsi' : (psi F' s' = 4 * Y1 P r + (Ev (uvo c) - 4 * Ev (uvi c)) + Kc F' 1)%Z).
    { unfold s', rho'. rewrite (stOf_psi_G (S P) hb w' Hokw' Hlen' Hr1'), EEv.
      destruct hb; cbn [regN]; lia. }
    pose proof (used_psi F' s' s' HF' ltac:(cbn [maxSN]; exact Hsm') (N.le_refl _)) as Hu'.
    rewrite N.sub_diag in Hu'.
    unfold bOf. rewrite !N2Z.inj_add, Hu', Hpsi', !nat_N_Z. unfold KR. lia.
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
    { unfold U. constructor; [destruct hb; cbn; lia|]. apply dg_le1'. exact Hnu. }
    rewrite EU.
    replace (3 * N.to_nat k + 2)%nat with (N.to_nat (3 * k + 2)) by (clear; lia).
    pose proof (Hrun l (3 * k + 2) G2 hb u rr H65 HG2 Hnu) as Rc. fold U in Rc.
    eapply evstep_trans; [exact Rc|].
    destruct (phiFN_O (S P) s') as [Er1 _].
    pose proof (stOf_phi (S P) hb rho' Hrlt' Hr1') as Ed'. fold s' in Ed'. rewrite Hblk' in Ed'.
    unfold w' in Ed'. rewrite dg_app in Ed'.
    assert (EO : [2%nat] ++ U ++ dg (uvo c) ++ [0%nat] = phiO (S P) (N.to_nat s')).
    { rewrite <- Er1, Ed'. unfold U. cbn [app]. rewrite <- !app_assoc. reflexivity. }
    rewrite EO. apply evstep_refl.
Qed.
End UnitEv.
Definition EvLand (P : nat) (r : N) : Prop :=
  (exists y, nfz y = true /\ LandG (evcls y) P r) \/ LandG event P r.
Definition inReg (q : nat) (s : N) : Prop :=
  let hb := LpN q <? s in let rho := if hb then s - LpN q - 1 else s - 1 in 1 <= rho < LpN q.
Lemma ex_inReg c P u hb r : (2 <= P)%nat -> evOK c = true -> LandW c P r u hb -> inReg (S P) (exSG c P u hb).
Proof.
  intros HP Hok (_ & _ & Hnu & Hlen & _ & Hokw' & _).
  unfold evOK in Hok. apply andb_prop in Hok as [Hk0 _]. apply andb_prop in Hk0 as [Hk0 _]. apply andb_prop in Hk0 as [Hk0 Hi2].
  apply andb_prop in Hk0 as [Hk0 _]. apply andb_prop in Hk0 as [_ Hl2]. apply Nat.eqb_eq in Hl2.
  destruct (okG_blk _ Hokw') as (_ & Hlt & _).
  assert (Hlen' : length (u ++ uvo c) = S P) by (rewrite length_app in *; lia). rewrite Hlen' in Hlt.
  assert (H1 : 1 <= idx (u ++ uvo c)).
  { destruct u as [|x0 u0].
    - cbn [app] in *. apply orb_prop in Hi2 as [Hi2|Hi2]; [apply N.leb_le in Hi2; exact Hi2|].
      apply Nat.leb_le in Hi2. lia.
    - inversion Hnu as [|? ? Hx0 Hu0]; subst. exact (lin3e17_abs.idx_ge1_cons x0 _ Hx0 Hokw'). }
  unfold inReg, exSG, stOf, offR. cbn [isOdd levF]. revert Hlt H1. generalize (idx (u ++ uvo c)), (LpN (S P)). intros a L Hlt H1.
  destruct hb; cbn [regN N.eqb Pos.eqb]; [destruct (N.ltb_spec L (a + (L + 1)))|destruct (N.ltb_spec L (a + 1))]; lia.
Qed.
Definition EvenOut (P : nat) (r s' n' : N) : Prop :=
  s' <= 2 * LpN (S P) /\ inReg (S P) s' /\ 65 <= n' /\
  (3 * Z.of_N s' + Z.of_N n' = KU P - 3 * (Z.of_N r + 6) - 6)%Z /\
  (Z.of_N (bOf (S P) s') = KR P - 4 * (Z.of_N r + 6))%Z /\
  forall l G2 rr, 4096 <= G2 ->
    cfgR l 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^(N.to_nat r) *> [S1]^^6 *> [S0]^^(N.to_nat G2) *> rr) -[tm]->*
    cfgR l (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat (G2 - 4)) *> rr).
Theorem even_child P r : (2 <= P)%nat -> EvLand P r -> exists s' n', EvenOut P r s' n'.
Proof.
  intros HP [(y & Hy & u & hb & L)|(u & hb & L)].
  - destruct (ev_child_w (evcls y) (evcls_ok y Hy) (evcls_run y Hy) P HP r u hb L) as (A & B & C & D & E). cbv zeta in *.
    exists (exSG (evcls y) P u hb), (exNG (evcls y) P u hb). change (ue (evcls y)) with 4 in *.
    split; [exact A|]. split; [exact (ex_inReg _ P u hb r HP (evcls_ok y Hy) L)|]. split; [exact B|].
    split; [clear - C; lia|]. split; [clear - D; lia|exact E].
  - destruct (ev_child_w event event_ok event_run P HP r u hb L) as (A & B & C & D & E). cbv zeta in *.
    exists (exSG event P u hb), (exNG event P u hb). change (ue event) with 4 in *.
    split; [exact A|]. split; [exact (ex_inReg _ P u hb r HP event_ok L)|]. split; [exact B|].
    split; [clear - C; lia|]. split; [clear - D; lia|exact E].
Qed.
Theorem even_cross P s n G H s' n' : (1 <= P)%nat -> s <= 2 * LpN (S P) -> bOf (S P) s <= G ->
  EvenOut P (G - bOf (S P) s) s' n' -> 4096 <= H -> lin3e20_asc.Crosses P s n G [H] [6 + 3 * s + n] s' n' (H - 4).
Proof.
  intros HP Hs Hb (A & _ & B & C & D & Run) HH.
  split; [constructor; [lia|constructor]|]. split; [exact A|]. intros l0 rr.
  pose proof (flevel_bOf (S P) s G ltac:(lia) Hb) as Ef.
  destruct (flevel_spec (S P) t1 s G _ l0 (N.to_nat n) ([S1]^^6 *> [S0]^^(N.to_nat H) *> rr)
              (or_intror eq_refl) ltac:(lia) Hs Ef) as (_ & R1).
  cbn [lin3e9_inv.trailR lin3e9_inv.btoks flat_map app].
  eapply evstep_trans; [exact R1|].
  replace (S P - 1)%nat with P by lia.
  replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
  exact (Run _ H rr HH).
Qed.
