(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c4_to_e30_gen b2_to_s3_walk d18_to_d26_hand d27_to_s14_ffast c3_to_d16_seeds d25_to_s5_absorb d27_to_d36_late e15_to_e17_bval e22_to_e57_ev e25_to_e67_next e31_cert_to_cert e35_to_e702_origin
 e63_to_e72_lev e68_to_e71_cert.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e63_inst.
Import lin3e23_seq lin3e56_memo lin3e63_step.
Definition tp2 : N := 0x1777777777777744c4cccca501111aa%N.
Definition gA2 : Z := (cUA (cstF 58) - 804)%Z.
Definition gB2 : Z := 2216%Z.
Definition NA2 : Z := (WB 58 - 2)%Z.
Definition gSB2 : N := Z.to_N (WA 58 - cCA (cstF 58) - 3 * zA 58 (cstF 58) gA2 gB2 0).
Definition TkB2 : list N := [2%N; Z.to_N (Z.of_N gSB2 - gB2 - 50); 2%N; Z.to_N (Z.of_N tp2 - 183)].
Definition lv2 : Lv := mkLv 58 (cstF 58) gA2 gB2 NA2 [2%N; tp2] TkB2 gSB2 (Z.to_N NA2).
(* Counts of move6 from one return at the left end to the next
   register, starting at the stated minimum gap. *)
Lemma st2 : lvSt lv2.
Proof.
  apply (seed_runs 58 (cstF 58) gA2 gB2 NA2 [2%N;tp2] TkB2 gSB2 (Z.to_N NA2) 33395 32789);
    try match goal with
    | |- (_ <= _)%nat => apply Nat.leb_le
    | |- (_ <= _)%Z => apply Z.leb_le
    end; vm_compute; reflexivity.
Qed.
End lin3e63_inst.

Module lin3e56_k3.
Import lin3e56_memo lin3e63_inst lin3e67_step.
Local Open Scope nat_scope.
Definition lv3 : Lv := nextL 1 lv2 (tailO lv2) (tAz lv2).
End lin3e56_k3.

Module lin3e69_step.
Import lin3b1_jump lin3e16_child lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e29_first lin3e29_chain lin3e29_m3 lin3e31_cert lin3e56_memo
 lin3e63_step lin3e65_const lin3e65_child lin3e65_tp lin3e65_lock lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e69_stop
 lin3e69_size lin3e35_kap lin3e35_cst.
Local Open Scope Z_scope.
Lemma FF_P4 p : FF (2 * p + 4) = 4096 * (4 ^ Z.of_nat p * 4 ^ Z.of_nat p).
Proof.
  unfold FF. replace (2 * p + 4 + 2)%nat with (2 * p + 6)%nat by lia.
  rewrite double_power. reflexivity.
Qed.
(* The child price is quadratic in F. The register contributes the
   linear correction R, bounded using the final pass in each parity. *)
Definition price_range F t :=
  F * F + 6 <= t /\ 4 * F ^ 2 + 100 * F <= 3 * t <= 5 * F ^ 2 - 100 * F.
Lemma table_price p a R : let F := FF (2 * p + 4) in
  Z.of_nat p = 46 * a + 12 -> 1 <= a -> 1000000 * (a + 1) <= F -> 0 <= R <= 64 * F ->
  price_range F ((UcR (2 * p + 4) (80 * a + 28 - 8 * Z.of_nat p - 30) 4 + 5 * R) / 15 + 6).
Proof.
  intros F Pa A F0 RR. unfold price_range, UcR. fold F. rewrite !Z.pow_2_r.
  assert (U : 0 <= 120 * (Z.of_nat (2 * p + 4) + 3) * (F + 1) <= F * (F + 1)).
  { split; [apply Z.mul_nonneg_nonneg|apply Z.mul_le_mono_nonneg_r]; lia. }
  assert (V : -(F * F) <= 30 * F * (80 * a + 28 - 8 * Z.of_nat p - 30) <= 0).
  { replace (30 * F * (80 * a + 28 - 8 * Z.of_nat p - 30)) with (F * (30 * (80 * a + 28 - 8 * Z.of_nat p - 30))) by ring.
    rewrite <- Z.mul_opp_r. split; [apply Z.mul_le_mono_nonneg_l|apply Z.mul_nonneg_nonpos]; lia. }
  assert (1000000 * F <= F * F) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation K := (KfL (lp l)).
Local Notation G := (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))).
Local Notation T := (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l)))).
Local Notation Sv := (EvES (lp l) (TsZ (lp l) (KfL (lp l)) (GsL (lp l) (lc l) (lgA l) (lgB l) (Nat.pred (kOf l))) + 2)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation F := (FF (2 * lp l + 4)).
Lemma F_Q : F = 4096 * Q /\ 3 * LN_ (2 * p + 4) + 1 = 1024 * Q.
Proof.
  rewrite FF_P4, pow4_sq. split; [reflexivity|].
  pose proof (lin3e17_law.LpN_Z (2 * p + 4)) as E. unfold LN_.
  replace (S (2 * p + 4)) with (2 * p + 5)%nat in E by lia.
  rewrite double_power in E. lia.
Qed.
Lemma price_odd : price_range F (tAz l).
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  destruct (Q_bd m0 l Hm HN HL) as (QL & QA & _). destruct F_Q as (EF & _).
  unfold tAz, N15f. rewrite (Yg_val m0 l Hm HN HL). apply table_price; [exact Pa|lia|lia|].
  destruct (Fb2_val m0 l Hm HN HL) as [EFb HFb]. destruct (Sv_bd m0 l Hm HN HL) as [_ S1].
  destruct (G_val m0 l Hm HN HL) as [G0 EG]. destruct (z_closed m0 l Hm HN HL (kOf l)) as [Z0 _].
  pose proof (qKv_k p ltac:(clear - Pa Am; lia)) as Qk.
  rewrite (absQ_k p ltac:(clear - Pa Am; lia)), (proj2 (EvF_lv m0 l Hm HN HL)), EFb, EG. lia.
Qed.
Lemma tA_lb : F * F + 6 <= tAz l.
Proof. exact (proj1 price_odd). Qed.
Lemma life_bd : 0 <= lifeSZ p K G /\ lifeSZ p K G <= Sv + 10 * Z.of_nat p + 26.
Proof.
  destruct (Sv_bd m0 l Hm HN HL) as [S0 _]. destruct (Q_bd m0 l Hm HN HL) as (_ & Q1 & _). pose proof (lev_am m0 l Hm HN HL) as Am.
  unfold lifeSZ. replace (2 * p + 5)%nat with (S (2 * p + 4)) by lia. rewrite cells0_k.
  pose proof (kapG_le 1 (2 * p + 4)) as H1. unfold k1.
  set (x := kapG 1 (2 * p + 4)) in *. set (ss := Sv) in *. set (qq := Q) in *. clearbody x ss qq. lia.
Qed.
Lemma Fb1_val t : F * F + 6 <= t ->
  Z.of_N (FbE p c gA gB kk (t - 2)) = t + T - 32 * L - 80 * a - 38 /\
  lifeSZ p K G + 8 * LN_ (2 * p + 4) + 4200 <= t + T - 32 * L - 80 * a - 38.
Proof.
  intro Ht. destruct (levC m0 l Hm HN HL) as (_ & _ & _ & _ & _ & _ & EKd & _).
  destruct F_Q as [EF EL2]. destruct (Q_bd m0 l Hm HN HL) as (Q0 & Q1 & _). pose proof (lev_pa m0 l Hm HN HL) as Pa.
  destruct (T_bd m0 l Hm HN HL) as [T0 _]. destruct (Sv_bd m0 l Hm HN HL) as [_ S1].
  destruct life_bd as [_ LB]. pose proof (sq_lb F Q EF ltac:(lia)) as HF2.
  unfold FbE. rewrite (eEnd_val m0 l Hm HN HL), EKd.
  set (FF2 := F * F) in *. set (ss := Sv) in *. set (qq := Q) in *. set (tt := T) in *. set (lf := lifeSZ p K G) in *. set (L2 := LN_ (2 * p + 4)) in *.
  clearbody FF2 ss qq tt lf L2. split; lia.
Qed.
Section Odd.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HNA : lNA l <= WB p.
Lemma pref_ok t : F * F + 6 <= t ->
  prefB p c K gA gB (lNA l) 0 kk (m0 + 5) (m0 + 5) (Z.to_N t) = true /\ roomZ l t = true.
Proof.
  intro Ht. destruct (Fb1_val t Ht) as [EFb HFb].
  destruct (levC m0 l Hm HN HL) as (EUA & EUB & ECA & ECB & _ & _ & EKd & EWA & EWB).
  destruct F_Q as [EF EL2]. destruct (Q_bd m0 l Hm HN HL) as (Q0 & Q1 & _). pose proof (lev_pa m0 l Hm HN HL) as Pa.
  pose proof (lev_am m0 l Hm HN HL) as Am. destruct (T_bd m0 l Hm HN HL) as [T0 T1]. destruct (Sv_bd m0 l Hm HN HL) as [S0 S1].
  destruct life_bd as [LB0 LB]. pose proof (lev_Lp m0 l Hm HN HL) as Lp16.
  destruct (z_closed m0 l Hm HN HL 0) as [A0 B0]. destruct (z_closed m0 l Hm HN HL 1) as [A1 _].
  change (16 ^ Z.of_nat 0) with 1 in A0. change (16 ^ Z.of_nat 1) with 16 in A1.
  assert (Et : Z.of_N (Z.to_N t) = t) by (set (FF2 := F * F) in *; clearbody FF2; lia).
  pose proof (lin3m2_ahalf.cOv_spec (2 * p + 5)) as [HO _]. rewrite <- lin3m3_ovf.cOvN_eq in HO.
  destruct (stats m0 p (lev_p m0 l Hm HN HL)) as (_ & _ & _ & _ & _ & Edb).
  pose proof (U16c_k (2 * p + 4) ltac:(lia)) as EU. pose proof (N2Z.is_nonneg (kapG 3 (2 * p + 4))) as K3. unfold k3 in EU.
  assert (HS : lin3e29_chain.stopB p (m0 + 5) (m0 + 5) K G (FbE p c gA gB kk (Z.of_N (Z.to_N t) - 2)) = true).
  { apply (stopB_odd m0 l Hm HN HL _ Ho). rewrite Et. apply N2Z.inj_le. rewrite EFb. change (Z.of_N 4100) with 4100.
    set (lf := lifeSZ p K G) in *. set (L2 := LN_ (2 * p + 4)) in *. unfold LN_ in *. clearbody lf. lia. }
  split.
  - unfold prefB. cbv zeta. fold G. rewrite HS. unfold roomB, endB. rewrite Et, !(eEnd_val m0 l Hm HN HL), (aSZ_val m0 l Hm HN HL), EFb, EUB, EKd, EWA, EWB, ECA, ECB.
    set (FF2 := F * F) in *. set (ss := Sv) in *. set (qq := Q) in *. set (tt := T) in *. set (lf := lifeSZ p K G) in *. set (L2 := LN_ (2 * p + 4)) in *.
    set (za0 := zA p c gA gB 0) in *. set (zb0 := zB p c gA gB 0) in *. set (za1 := zA p c gA gB 1) in *.
    set (ov := lin3m3_ovf.cOvN (2 * p + 5)) in *. set (na := lNA l) in *.
    clearbody FF2 ss qq tt lf L2 za0 zb0 za1 ov na. clear HS.
    rewrite andb_true_r. repeat (apply andb_true_intro; split); first [apply N.leb_le | apply Z.leb_le]; (clear - EFb Pa T0 T1 HFb EL2 Q1 LB0 S0 A1 HNA EWB Lp16 A0 B0 HO;lia).
  - unfold roomZ, gSZ. rewrite EFb, Edb, EU.
    set (FF2 := F * F) in *. set (ss := Sv) in *. set (qq := Q) in *. set (tt := T) in *. set (lf := lifeSZ p K G) in *.
    set (x3 := Z.of_N (kapG 3 (2 * p + 4))) in *. set (ov := lin3m3_ovf.cOvN (2 * p + 5)) in *. unfold LN_ in *. set (L2 := Z.of_N (LpN (2 * p + 4))) in *.
    clearbody FF2 ss qq tt lf L2 x3 ov. clear HS.
    apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.
End Odd.
End Real.
#[local] Unset Default Proof Using.
End lin3e69_step.

Module lin3e71_step.
Import lin3b1_jump lin3d16_seeds lin3e23_seq lin3e31_cert lin3e56_memo lin3e56_k3 lin3e63_inst lin3e65_const lin3e67_step lin3e67_lock lin3e69_step
 lin3e71_cert.
Local Open Scope Z_scope.
Lemma Pn_lv m0 p : S p = pk (S m0) -> (2 * p + 4)%nat = PnW m0.
Proof. cbn [pk]. unfold PnW. lia. Qed.
Lemma Yg_lv m0 : Z.to_N (80 * aL m0 + 28) = YgW m0.
Proof. unfold YgW, aL. rewrite LpN_eq. lia. Qed.
Theorem certW_lv m0 p Yz : S p = pk (S m0) -> Yz = 80 * aL m0 + 28 ->
  child_at (2 * p + 4) (Z.to_N Yz).
Proof. intros E ->. rewrite (Pn_lv m0 p E), Yg_lv. apply certW_m. Qed.
Theorem certW_real m0 l : LockedL m0 l ->
  child_at (2 * lp l + 4) (Z.to_N (80 * aL m0 + 28)).
Proof. intros (E & _). exact (certW_lv m0 (lp l) _ E eq_refl). Qed.
Definition RealL (m0 : nat) (l : Lv) : Prop := lvSt l /\ NumL l /\ LockedL m0 l /\ lNA l <= WB (lp l).
Import lin3d25_comp lin3d26_debris lin3e16_child lin3e19_cert lin3e23_body lin3e29_m3
 lin3e57_fun lin3e65_tail lin3e63_step lin3e65_use lin3e65_tp lin3e65_lock lin3e67_pre lin3e67_next
 lin3e69_lci lin3e69_easy lin3e69_seq lin3e69_size.
(* A run at input x has the same register total as at t. Only its
   outgoing gap changes, by x-t. *)
Definition prefixAt (m : nat) (K : list N) (t x : Z) :=
  PreI (map N.to_nat K) (pk (S m)) (Z.to_N t) (Z.to_N x) (x - t + eAz m).
Lemma paid_total n s h : 15 * (Z.of_nat n + 3 * Z.of_N s) = h ->
  Z.of_nat n + 3 * Z.of_N s + 6 = h / 15 + 6.
Proof. intros <-. rewrite (Z.mul_comm 15), Z.div_mul by lia. reflexivity. Qed.
Lemma paired m t : 6 <= t ->
  (3 <= Z.to_N t)%N /\ (3 <= Z.to_N (shifted m t))%N /\
  eAk (S m) = eAz m /\ eBk (S m) = eBz m /\
  Z.of_N (Z.to_N (shifted m t)) - Z.of_N (Z.to_N t) = eBk (S m) - eAk (S m).
Proof.
  intro H. destruct (level_closed m) as (_ & _ & _ & A & B & _). cbv zeta in A, B.
  unfold shifted, eAz, eBz, aL. repeat split; lia.
Qed.
(* Two runs on the same tail certify both columns of the next table.
   This includes the initial step, where the low digit windows differ. *)
Lemma next_real m0 l K t :
  S (lp l) = pk (S m0) -> Forall (le 2%nat) (map N.to_nat K) -> 6 <= t ->
  prefixAt (S m0) K t (shifted (S m0) t) -> prefixAt (S m0) K t t ->
  RealL (S m0) (nextL (S m0) l K t).
Proof.
  intros E HK T B A. set (m := S m0) in *. set (p := lp l) in *.
  pose proof (Qn_pk m0 p E) as Q. fold m in Q.
  pose proof (lvU m0 p E) as U. pose proof (lvK m0 p E) as KT. pose proof (lvG m0 p E) as G.
  fold m in U, G. rewrite Q in U, KT, G. rewrite Uo_eq in U. apply Z.leb_le in U, G.
  pose proof (gapB_val m KT) as EqB. fold (aL m) in EqB. fold (gBk m) in EqB.
  rewrite lin3s2_train.pw2_eq, <- EqB in G.
  destruct (paired m t T) as (TA & TB & EA & EB & D).
  unfold prefixAt in A, B. replace (t - t + eAz m) with (eAk (S m)) in A by lia.
  replace (shifted m t - t + eAz m) with (eBk (S m)) in B by (unfold shifted; lia).
  destruct (memo_nextG m _ _ _ HK TB TA B A D U G) as (KA & KB & MA & MB & MB0 & H).
  assert (P : (4 * p + 10 = pk (S m) - 1)%nat) by lia.
  unfold RealL, lvSt, MemoSt, NumL, LockedL, nextL.
  cbn [lp lc lgA lgB lNA lTkA lTkB lgSB map]. fold p.
  split.
  - pose proof (tokB1_val m) as Tok.
    replace (N.to_nat (Z.to_N (tokB1Z m))) with (tokB1 m) by lia.
    rewrite P, Q, Uo_eq. replace (Z.to_nat (gBk m)) with (gBn' m) by (unfold gBn'; rewrite EqB; reflexivity).
    split; [exact KA|]. split; [exact KB|]. split; [apply MA|]. split; [intro; apply MB|].
    intros NB HN. apply MB0. rewrite lin3s2_train.pw2_eq in HN. unfold aL in HN. lia.
  - cbn [cstF cUA]. replace (S (4 * p + 10)) with (4 * p + 11)%nat by lia.
    rewrite Q, Uo_eq. unfold gBk, aL. repeat split; try apply cstF_ok; lia.
Qed.
Import lin3e69_step lin3e69_stop lin3e29_m3 lin3e29_chain lin3e29_first lin3e65_child.
Section Tail.
Variables (m0 : nat) (l : Lv).
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation K := (KfL (lp l)).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (Nat.pred (kOf l)).
Local Notation Gs := (GsL p c gA gB k).
Local Notation Y := (YgL p c K gA gB k).
Local Notation Fb := (Fb2L p c K gA gB k).
Local Notation F := (FF (2 * lp l + 4)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Hypothesis Haffine : affineTo p c gA gB (kOf l).
Lemma tail_shape :
  map N.to_nat (tailO l) =
  dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 (kOf l))) ++ KAc.
Proof.
  destruct HR as (_ & (Hp & HA & HB & HC) & _).
  unfold tailO. rewrite map_app, (deb_dstk _ _ _ _ Hp HA HB HC (kOf l) Haffine).
  reflexivity.
Qed.
Lemma tail_ok : Forall (le 2%nat) (map N.to_nat (tailO l)).
Proof.
  rewrite tail_shape. destruct HR as ((HA & _) & _).
  apply Forall_app. split; [apply dstk_ge2|exact HA].
Qed.
(* The prefix at x gives both the offset identity and the run. *)
Lemma odd_prefix x k0 jw1 :
  (2 <= kOf l)%nat -> 6 <= tAz l -> 0 <= x ->
  prefB p c K gA gB (lNA l) 0 k k0 jw1 (Z.to_N x) = true -> roomZ l x = true ->
  lin3e29_chain.stopB p k0 jw1 K Gs Fb = true -> Y = 80 * aL m0 + 28 -> (7 <= Fb)%N ->
  child_at (2 * p + 4) (Z.to_N Y) ->
  prefixAt (S m0) (tailO l) (tAz l) x.
Proof.
  intros H2 T X0 Pref Room Stop EY Fb7 Cert.
  pose proof HR as ((HKA & HKB & MA & MB & _) & (Hp & HgA & HgB & HC) & (Ep & _) & _).
  pose proof (kOK_KfL p Hp) as HK.
  assert (E : S k = kOf l) by lia.
  pose proof Haffine as Haff. rewrite <- E in Haff.
  pose proof (table_offset m0 p Y Ep EY) as Cost.
  assert (Y0 : 0 <= Y) by (rewrite EY;unfold aL;lia).
  unfold roomZ in Room. apply andb_prop in Room as [R R0]. apply Z.leb_le in R, R0.
  rewrite lin3e16_chk.U16c_eq in R. change (Z.of_nat 4) with 4 in R.
  assert (Ex : Z.of_N (Z.to_N x) = x) by lia. rewrite <- Ex in R, R0.
  intros G X HX.
  destruct (pre_child p c K gA gB (lNA l) 0 k KAc KBc k0 jw1 (Z.to_N x) (eAz (S m0)) G X
    Hp HgA HgB HC HK Haff ltac:(lia) HKA HKB MA (MB O) Pref HX Stop (debB_lv p) Y0 Fb7 Cert Cost
    ltac:(clear - R; lia) R0) as (sf & nf & gf & Hs & Eg & En & Run).
  rewrite (N15_f _ _ _ _ _ _ Hp HK) in En.
  apply paid_total in En. fold (tAz l) in En.
  rewrite (Qn_pk m0 p Ep) in Hs, Eg, Run.
  exists (N.to_nat sf), nf, gf. split; [exact Hs|]. split; [clear - Eg Ex En; lia|].
  split; [clear - En T; lia|]. rewrite tail_shape. rewrite E in Run. rewrite <- app_assoc. exact Run.
Qed.
Lemma odd_long : (1 <= m0)%nat -> Nat.odd m0 = true ->
  F * F + 6 <= tAz l /\ forall x, F * F + 6 <= x -> prefixAt (S m0) (tailO l) (tAz l) x.
Proof.
  intros Hm Ho. pose proof HR as (_ & HN & HL & HNA).
  pose proof (tA_lb m0 l Hm HN HL) as T. split; [exact T|]. intros x X.
  destruct (pref_ok m0 l Hm HN HL Ho HNA _ X) as [P R].
  destruct (Fb2_val m0 l Hm HN HL) as [EFb HFb].
  pose proof (stopB_odd m0 l Hm HN HL Fb Ho ltac:(lia)) as Stop.
  pose proof (Yg_val m0 l Hm HN HL) as EY. pose proof (certW_real m0 l HL) as Cert.
  rewrite <- EY in Cert.
  exact (odd_prefix x _ _ (kOf_ge2 m0 l Hm HN HL) ltac:(nia) ltac:(nia)
    P R Stop EY ltac:(lia) Cert).
Qed.
End Tail.
Lemma real2 : RealL 0 lv2.
Proof.
  split; [exact st2|]. split.
  - unfold NumL. split; [simpl; lia|]. vm_compute. repeat split; discriminate.
  - split; [unfold LockedL; vm_compute; repeat split|apply Z.leb_le; vm_compute; reflexivity].
Qed.
(* The leading digit is shorter at the first step. Only the two
   concrete inputs are used, with the low windows at six and seven. *)
Theorem real3 : RealL 1 lv3.
Proof.
  pose proof real2 as (_ & _ & (P & _) & _).
  assert (A : affineTo (lp lv2) (lc lv2) (lgA lv2) (lgB lv2) (kOf lv2)).
  { assert (T : forallb (affOK (lp lv2) (lc lv2) (lgA lv2) (lgB lv2)) (seq 0 (kOf lv2)) = true)
      by (vm_compute; reflexivity).
    intros i Hi. apply (proj1 (forallb_forall _ _) T). apply in_seq. lia. }
  refine (next_real 0 lv2 (tailO lv2) (tAz lv2) P (tail_ok 0 lv2 real2 A) _ _ _).
  1: apply Z.leb_le; vm_compute; reflexivity.
  all: apply (odd_prefix 0 lv2 real2 A _ 5 6);
    try exact (certW_m 0);
    try match goal with
    | |- (_ <= _)%nat => apply Nat.leb_le
    | |- (_ <= _)%Z => apply Z.leb_le
    | |- (_ <= _)%N => apply N.leb_le
    end; vm_compute; reflexivity.
Qed.
End lin3e71_step.
