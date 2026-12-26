From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3m3_ovf.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d38_level0 lin3s7_blk lin3r20_round lin3e17_law lin3m2_ahalf lin3e22_aend lin3e22_fam lin3e22_chk lin3e23_body lin3e23_seq lin3e23_end lin3e25_body lin3e25_stop lin3e29_first lin3e29_chain lin3e29_memo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  apply W; try assumption; lia.
Qed.
End Step.
