(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e12_to_e12_place
 e15_to_e17_bval e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e56_to_e71_step e63_to_e72_lev e68_to_e71_cert e70_to_e84_gen e72_to_e76_num
 e74_to_e76_ev e74_to_e91_irr r_to_t_count.
From L3 Require lin3e23_val2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e72_ind.
Import lin3d16_seeds lin3e23_seq lin3e56_memo lin3e56_k3 lin3e67_step lin3e70_step lin3e70_real lin3e71_step lin3e72_run.
Local Open Scope Z_scope.
Definition LCIE_prem : Prop := forall m l, S (lp l) = pk (S m) -> cstOK (lp l) (lc l) = true -> LCIE l = true.
Theorem stepE_one m0 l : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> LCIE l = true -> RealL (S m0) (nextE (S m0) l).
Proof.
  intros Hm He HR HI. pose proof HR as (HS & HN & HL & HNA).
  exact (stepE_realR m0 (WE m0) l HR (runE_all m0 l Hm He HN HL HNA) HI).
Qed.
Theorem stepE_all : LCIE_prem -> forall m0 l, (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> RealL (S m0) (nextE (S m0) l).
Proof.
  intros HP m0 l Hm He HR. pose proof HR as (HS & HN & HL & HNA).
  apply (stepE_one m0 l Hm He HR). destruct HN as (_ & _ & _ & HC). destruct HL as (Ep & _). exact (HP m0 l Ep HC).
Qed.
Fixpoint seqL (n : nat) : Lv :=
  match n with
  | O => lv3
  | S n' => if Nat.even n' then nextO (S (S n')) (seqL n') else nextE (S (S n')) (seqL n')
  end.
Theorem memo_seq : LCIE_prem -> forall n, RealL (S n) (seqL n).
Proof.
  intros HP n. induction n as [|n IH]; [exact real3|].
  cbn [seqL]. destruct (Nat.even n) eqn:Ev.
  - apply stepO_inv; [lia | rewrite Nat.odd_succ; exact Ev | exact IH].
  - assert (Hn : (1 <= n)%nat) by (destruct n; [discriminate | lia]).
    apply (stepE_all HP); [lia | | exact IH]. rewrite Nat.even_succ. unfold Nat.odd. rewrite Ev. reflexivity.
Qed.
End lin3e72_ind.

Module lin3e72_join.
Import lin3e70_step lin3e71_step lin3e72_ind.
Theorem prem_holds : LCIE_prem.
Proof. exact lin3e73_lke.LCIE_all. Qed.
Theorem stepE_closed m0 l : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> RealL (S m0) (nextE (S m0) l).
Proof. exact (stepE_all prem_holds m0 l). Qed.
Theorem memo_seq_closed n : RealL (S n) (seqL n).
Proof. exact (memo_seq prem_holds n). Qed.
End lin3e72_join.

Module lin3e74_run.
Import lin3e23_seq lin3e65_const lin3e65_lock lin3e69_lci lin3e69_seq lin3e56_memo lin3e56_k3 lin3e67_step lin3e70_step lin3e72_ind lin3e72_join
 lin3e74_cyc lin3e74_c0.
Local Open Scope Z_scope.
Lemma na0 : (lNA lv3 <=? WB (lp lv3) - 2) && (Z.of_N (lgSB lv3) <=? 16 ^ Z.of_nat (lp lv3)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma na_seq n : lNA (seqL n) <= WB (lp (seqL n)) - 2.
Proof.
  destruct n as [|n].
  - pose proof na0 as H. apply andb_prop in H as [H _]. apply Z.leb_le in H. exact H.
  - cbn [seqL]. destruct (Nat.even n); [unfold nextO | unfold nextE]; cbn [lNA lp]; lia.
Qed.
Lemma pw2_L q : lin3s2_train.pw2 q = 6 * LN_ q + 2.
Proof.
  unfold lin3s2_train.pw2. rewrite Z.shiftl_1_l. pose proof (lin3e17_law.LpN_Z q) as E. fold (LN_ q) in E.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in E by lia.
  replace (Z.of_nat (2 * q + 3)) with (2 * Z.of_nat q + 3) by lia.
  rewrite Z.pow_add_r, Z.pow_mul_r by lia. change (2 ^ 2) with 4. change (2 ^ 3) with 8. lia.
Qed.
Lemma gsb_seq n : Z.of_N (lgSB (seqL n)) <= 16 ^ Z.of_nat (lp (seqL n)).
Proof.
  destruct n as [|n].
  - pose proof na0 as H. apply andb_prop in H as [_ H]. apply Z.leb_le in H. exact H.
  - destruct (memo_seq_closed (S n)) as (_ & HN & HL & _).
    assert (E : Z.of_N (lgSB (seqL (S n))) = Z.of_N (Z.to_N (lin3s2_train.pw2 (S (lp (seqL (S n)))) + 1200 * aL (S (S n)) + 676))).
    { cbn [seqL]. destruct (Nat.even n); [unfold nextO | unfold nextE]; cbn [lgSB lp];
        replace (S (4 * lp (seqL n) + 10)) with (4 * lp (seqL n) + 11)%nat by lia; reflexivity. }
    rewrite E, pw2_L.
    pose proof (lev_L4 (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as L4.
    pose proof (P4_L (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as PL.
    pose proof (Q_big (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as QG.
    pose proof (lev_am (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as Am.
    pose proof (lev_a4 (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as A4.
    pose proof (lev_pa (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as Pa.
    assert (AP : 3 * aL (S (S n)) + 1 <= 4 ^ Z.of_nat (lp (seqL (S n)))) by (rewrite A4; apply Z.pow_le_mono_r; lia).
    pose proof (lin3e17_law.LpN_Z (S (lp (seqL (S n))))) as E2. fold (LN_ (S (lp (seqL (S n))))) in E2.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in E2 by lia.
    set (qq := 16 ^ Z.of_nat (lp (seqL (S n)))) in *. set (pp := 4 ^ Z.of_nat (lp (seqL (S n)))) in *.
    set (l1 := LN_ (S (lp (seqL (S n))))) in *. set (l0 := LN_ (lp (seqL (S n)))) in *. set (aa := aL (S (S n))) in *.
    set (p4s := 4 ^ Z.of_nat (S (lp (seqL (S n))))) in *. clearbody qq pp l1 l0 aa p4s. lia.
Qed.
Section Run.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Local Notation K := (KfL (lp (seqL n))).
Theorem G0_seq : lin3e23_end.G0Z p K (S n + 2) = 6 * LN_ p - 298 * aL (S n) - 122.
Proof. exact (G0_val (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n)). Qed.
End Run.
End lin3e74_run.

Module lin3e56_k4.
Import lin3e56_memo lin3e72_ind.
Local Open Scope nat_scope.
Definition lv4 : Lv := seqL 1.
End lin3e56_k4.

Module lin3e74_rec.
Import lin3e56_k3 lin3e56_k4 lin3e63_step lin3e69_seq lin3e71_step lin3e72_ind lin3e72_join.
Local Open Scope nat_scope.
Theorem seq0_eq : seqL 0 = lv3.
Proof. reflexivity. Qed.

Theorem real4r : RealL 2 lv4.
Proof. exact (memo_seq_closed 1). Qed.
Lemma kOf4 : kOf lv4 = 486%nat.
Proof.
  destruct real4r as (_ & HN & HL & _).
  rewrite (kOf_val 2 lv4 (le_S _ _ (le_n 1)) HN HL). reflexivity.
Qed.
End lin3e74_rec.

Module lin3e79_room.
Import lin3t_round lin3k_phi lin3b1_jump lin3d18_frame lin3d25_comp lin3d27_death lin3e22_chk lin3e65_lock lin3e35_kap lin3e35_cst lin3e56_memo lin3e72_ind
 lin3e74_c0 lin3e23_end.
Local Open Scope Z_scope.
Lemma UO_le P s : (s <= 2 * Lp P)%nat -> lin3d18_frame.UO P t1 s <= 4 * Z.of_nat s.
Proof.
  induction s as [|s IH]; intro Hs; [rewrite lin3d18_frame.UO_zero; lia|].
  destruct (lin3d18_frame.UO_step P t1 (S s) (or_intror eq_refl) ltac:(lia)) as (c & E & Hc & _).
  replace (S s - 1)%nat with s in E by lia. specialize (IH ltac:(lia)). lia.
Qed.
Lemma KdU_bnd q : (1 <= q)%nat -> lin3d27_death.Kd q + lin3d25_comp.Uout q + 4 <= 10 * Z.of_N (LpN q).
Proof.
  intro Hq. rewrite <- lin3m2_rcfg.KdF_eq, <- lin3s6_kd.KdC_eq, (lin3e35_cst.KdC_gen q Hq).
  pose proof (UO_le q (2 * Lp q - 2) ltac:(lia)) as U. fold (lin3d25_comp.Uout q) in U.
  pose proof (LpN_eq q) as EL. pose proof (Lp_pos q). lia.
Qed.
Definition roomNeed (n : nat) : Z :=
  let p := lp (seqL n) in let K := KfL p in
  10 * Z.of_N (LpN (P0K (S n + 2))) + 4 + (EvEK p (lin3e23_end.x0N (S n + 2)) + 2 * Z.of_nat (2 * p + 4) + Z.of_N (gBv K)) + Z.of_N (cOvv K).
Theorem room_all n Fb0 : roomNeed n <= Z.of_N Fb0 ->
  lin3d27_death.Kd (P0K (S n + 2)) + lin3d25_comp.Uout (P0K (S n + 2)) + 4 <=
  gK (lp (seqL n)) (KfL (lp (seqL n))) (lin3e23_end.x0N (S n + 2)) Fb0.
Proof.
  unfold roomNeed, gK. cbv zeta. intro H.
  pose proof (KdU_bnd (P0K (S n + 2)) ltac:(unfold P0K; lia)). lia.
Qed.
Definition roomB (n : nat) (Fb0 : N) : bool := (roomNeed n <=? Z.of_N Fb0) && (4100 <=? Fb0)%N &&
  (EvEK (lp (seqL n)) (lin3e23_end.x0N (S n + 2)) + 6 * Z.of_nat (lp (seqL n)) + 20 <=? Z.of_N Fb0).
Lemma roomB_ok n Fb0 : roomB n Fb0 = true -> roomNeed n <= Z.of_N Fb0 /\ Good0 (S n) (seqL n) Fb0.
Proof.
  unfold roomB. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1, H3. apply N.leb_le in H2. split; [exact H1|]. split; [exact H2 | exact H3].
Qed.
Lemma room3 : roomB 0 lin3e23_val2.Fb00_e2 = true.
Proof. vm_compute. reflexivity. Qed.
End lin3e79_room.

Module lin3e84_odd.
Import lin3r_rules lin3k_phi lin3b1_jump lin3c3_marker lin3d16_seeds lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d38_level0
 lin3e16_child lin3e23_body lin3e23_seq lin3e25_body lin3e56_memo lin3e57_fun lin3e63_step lin3e65_tail lin3e65_use lin3e65_const lin3e65_tp
 lin3e65_lock lin3e67_pre lin3e67_next lin3e67_step lin3e67_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e69_stop lin3e69_size lin3e69_step
 lin3e71_cert lin3e71_step lin3e70_next lin3e84_gen.
Local Open Scope Z_scope.
Lemma LN_S q : LN_ (S q) = 4 * LN_ q + 1.
Proof.
  pose proof (lin3e17_law.LpN_Z q) as E1. pose proof (lin3e17_law.LpN_Z (S q)) as E2. fold (LN_ q) in E1. fold (LN_ (S q)) in E2.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in E2 by lia. lia.
Qed.
Lemma Lp_LN q : Z.of_nat (Lp q) = LN_ q.
Proof. unfold LN_. rewrite (LpN_eq q). lia. Qed.
Section Lev.
Variables (m : nat) (l : Lv).
Hypothesis Hm : (1 <= m)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m l.
Local Notation p := (lp l).
Local Notation L := (LN_ (lp l)).
Lemma lev_Q : pk (S m) = S p. Proof. destruct HL as (E & _). lia. Qed.
Lemma lev_U : Uout (S p) = 24 * L /\ Uout p = 6 * L - 2 /\ Kd p = 2 * L - 3 * Z.of_nat p.
Proof.
  destruct HN as (Hp & _ & _ & HC). destruct (cstOK_ok p (lc l) Hp HC) as (EUA & EUB & _ & _ & _ & _ & EKd).
  destruct (levC m l Hm HN HL) as (A & B & _ & _ & _ & _ & D & _). lia.
Qed.
Lemma lev_gA : Z.of_nat (gAn' m) = 24 * L - 266 - 538 * aL m.
Proof.
  destruct lev_U as (EU & _). pose proof (lev_Lp m l Hm HN HL) as HLp. pose proof (lev_pa m l Hm HN HL) as Pa.
  unfold gAn'. rewrite lev_Q, EU. unfold zAk. lia.
Qed.
Lemma lev_Gs : Z.of_nat (tokB1 m - 2) <= Z.of_nat (gAn' m) + Z.of_nat (6 * Lp (pk (S m) - 1)) /\
  Z.of_nat (GsP m) = 6 * L - 298 * aL m - 122.
Proof.
  pose proof lev_gA as EG. pose proof (tokB1_val m) as ET. unfold tokB1Z in ET.
  rewrite <- lin3s2_train.pw2_eq, lev_Q, lin3e74_run.pw2_L, LN_S in ET. fold (aL m) in ET.
  pose proof (lev_Lp m l Hm HN HL) as HLp. pose proof (lev_pa m l Hm HN HL) as Pa.
  assert (E6 : Z.of_nat (6 * Lp (pk (S m) - 1)) = 6 * L).
  { rewrite lev_Q. replace (S p - 1)%nat with p by lia. rewrite Nat2Z.inj_mul, Lp_LN. reflexivity. }
  unfold GsP. split; lia.
Qed.
End Lev.
#[local] Set Default Proof Using "All".
Section Odd.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation K := (KfL (lp l)).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation kk := (Nat.pred (kOf l)).
Local Notation F := (FF (2 * lp l + 4)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation K1 := (K1n (lp l) (lgA l) (lgB l) (Nat.pred (kOf l)) (map N.to_nat (lTkA l))).
Local Notation l' := (nextO (S m0) l).
Local Notation p' := (4 * lp l + 10)%nat.
Lemma HNl : NumL l. Proof. destruct HR as (_ & H & _). exact H. Qed.
Lemma HLl : LockedL m0 l. Proof. destruct HR as (_ & _ & H & _). exact H. Qed.
Lemma real_next : RealL (S m0) l'. Proof. exact (stepO_inv m0 l Hm Ho HR). Qed.
Lemma Ekk : S kk = kOf l. Proof. pose proof (kOf_ge2 m0 l Hm HNl HLl). lia. Qed.
Lemma lock_odd : 15 * tAz l - tpF15 p c K gA gB kk 0 = 15 * eAz (S m0).
Proof.
  destruct HR as (HS & HN & HL & HNA).
  pose proof (tA_lb m0 l Hm HN HL) as HtA.
  assert (Htp : F * F + 6 <= tpz (S m0) l).
  { unfold tpz, eBz, eAz, aL. set (x := F * F) in *. clearbody x. lia. }
  destruct (pref_ok m0 l Hm HN HL Ho HNA _ Htp) as [P1 R1]. destruct (pref_ok m0 l Hm HN HL Ho HNA _ HtA) as [P2 R2].
  destruct (Fb2_val m0 l Hm HN HL) as [EFb HFb].
  assert (H4100 : (4100 <= Fb2L (lp l) (lc l) (KfL (lp l)) (lgA l) (lgB l) (Nat.pred (kOf l)))%N) by lia.
  pose proof (stopB_odd m0 l Hm HN HL _ Ho H4100) as S2.
  pose proof (Yg_val m0 l Hm HN HL) as EY.
  pose proof (lev_p m0 l Hm HN HL) as Ep.
  pose proof (certF2_real m0 l HL) as HC.
  assert (HB : oddC (S m0) (mkW (m0 + 5) (m0 + 5) (m0 + 6) (m0 + 5) (m0 + 5) (m0 + 6)
                      (lin3e68_cert.krw (Z.to_N (80 * aL m0 + 28)) (qW m0) (qW m0) (sW m0)) (jW m0) (jW m0) 0
                      (lin3e68_cert.r1W (2 * lp l + 4) (a1W m0)) (lin3e68_cert.k2w (a1W m0) 1)) l = true).
  { unfold oddC. cbn [wk0 wjw1 wjw wj0 wj1 wj2 wkr wk0c wj wh1 wr1 wk2].
    apply and16.
    - apply Nat.eqb_eq. exact (Qn_pk m0 (lp l) Ep).
    - apply Nat.leb_le. exact (kOf_ge2 m0 l Hm HN HL).
    - apply kOK_KfL. destruct HN as (Hp & _). exact Hp.
    - exact P1.
    - exact P2.
    - exact S2.
    - apply debB_lv.
    - apply Z.leb_le. rewrite EY. unfold aL. lia.
    - apply N.leb_le. lia.
    - rewrite EY. exact HC.
    - exact R1.
    - exact R2.
    - apply LN_all.
    - exact (lvU m0 (lp l) Ep).
    - exact (lvK m0 (lp l) Ep).
    - exact (lvG m0 (lp l) Ep). }
  destruct HN as (Hp & HgA & HgB & HCs). destruct HL as (E & HL2).
  pose proof (lock_from_LCI m0 _ l (conj Hp (conj HgA (conj HgB HCs))) (conj E HL2) HB (LCI_all m0 l E HCs)) as HLk.
  unfold lockB in HLk. apply Z.eqb_eq in HLk. rewrite <- tpF15_f in HLk. exact HLk.
Qed.
Theorem preI_odd (t : Z) : F * F + 6 <= t ->
  PreI K1 (pk (S (S m0))) (Z.to_N (tAz l)) (Z.to_N t) (t - tAz l + eAz (S m0)).
Proof.
  intro Ht. destruct HR as (HS & HN & HL & HNA). destruct HS as (HKA & HKB & MA & MB & _).
  destruct (pref_ok m0 l Hm HN HL Ho HNA _ Ht) as [P1 R1].
  destruct (Fb2_val m0 l Hm HN HL) as [EFb HFb].
  assert (H4100 : (4100 <= Fb2L (lp l) (lc l) (KfL (lp l)) (lgA l) (lgB l) (Nat.pred (kOf l)))%N) by lia.
  pose proof (stopB_odd m0 l Hm HN HL _ Ho H4100) as S2.
  pose proof (Yg_val m0 l Hm HN HL) as EY.
  pose proof (lev_p m0 l Hm HN HL) as Ep.
  pose proof (certF2_real m0 l HL) as HC. rewrite <- EY in HC.
  pose proof (tA_lb m0 l Hm HN HL) as HtA.
  pose proof lock_odd as HLk.
  destruct HN as (Hp & HgA & HgB & HCs).
  pose proof (kOK_KfL p Hp) as HK.
  assert (Haff : affL p c (S kk) (gA - cUA c) (gB - cUB c) = true) by (rewrite Ekk; apply kStop_affL).
  assert (LN : 15 * (Z.of_N (Z.to_N (tAz l)) - 6) = N15 p c K gA gB kk).
  { rewrite (N15_f p c K gA gB kk Hp HK). pose proof (LN_all p c K gA gB kk) as H. apply Z.eqb_eq in H. unfold tAz.
    assert (0 <= N15f p c K gA gB kk / 15 + 6) by (pose proof HtA as H0; unfold tAz in H0; assert (0 <= F * F) by nia; lia).
    rewrite Z2N.id by assumption. exact H. }
  assert (Et : Z.of_N (Z.to_N t) = t) by (assert (0 <= F * F) by nia; lia).
  unfold roomZ in R1. apply andb_prop in R1 as [RB1 RB2]. apply Z.leb_le in RB1, RB2.
  rewrite lin3e16_chk.U16c_eq in RB1. change (Z.of_nat 4) with 4 in RB1.
  rewrite <- Et in RB1, RB2.
  intros G X HX.
  exact (child_t p c K gA gB (lNA l) 0 kk KAc KBc (S m0) Hp HgA HgB HCs HK Haff
           ltac:(pose proof (kOf_ge2 m0 l Hm (conj Hp (conj HgA (conj HgB HCs))) HL); lia)
           HKA HKB MA (MB O) (Qn_pk m0 p Ep) (m0 + 5)%nat (m0 + 5)%nat (m0 + 6)%nat (m0 + 5)%nat (m0 + 5)%nat (m0 + 6)%nat _ _ _ _ _ _
           0%N (Z.to_N (tAz l)) S2 (debB_lv p) ltac:(rewrite EY; unfold aL; lia) ltac:(lia) HC LN
           (Z.to_N t) (t - tAz l + eAz (S m0)) G X P1 ltac:(lia) RB2 ltac:(rewrite Et; lia) HX).
Qed.
Definition cFz : Z := tAz l + 8 * LN_ p' - 3 * Z.of_nat p' + 178 * aL (S m0) + 53.
Theorem pinch_odd (a : N) (G : nat) X : cFz <= Z.of_N a -> Fin X ->
  Barr0 (retS (map N.to_nat (skipn 2 (lTkA l'))) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  lin3e23_end.Start (lp l') (map N.to_nat (lTkA l')) (Z.to_N (6 * LN_ p' - 298 * aL (S m0) - 122)) (Z.to_N (Z.of_N a - cFz))
    (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha HX. destruct real_next as (HS' & HN' & HL' & HNA').
  pose proof HR as (HS & HN & HL & HNA). pose proof HS as (HKA & HKB & MA & MB & _).
  pose proof (tA_lb m0 l Hm HN HL) as HtA.
  assert (HF0 : 0 <= F * F) by nia.
  assert (Hm' : (1 <= S m0)%nat) by lia.
  pose proof (lev_Q (S m0) l' ltac:(first [exact Hm' | exact HN' | exact HL']) ltac:(first [exact HL' | exact HN'])) as EQ. cbn [lp nextO] in EQ.
  destruct (lev_U (S m0) l' Hm' HN' HL') as (EU1 & EU0 & EKd). cbn [lp nextO] in EU1, EU0, EKd.
  destruct (lev_Gs (S m0) l' Hm' HN' HL') as (HGs & EGs). cbn [lp nextO] in HGs, EGs.
  pose proof (lev_Lp (S m0) l' Hm' HN' HL') as HLp. cbn [lp nextO] in HLp.
  pose proof (lev_pa (S m0) l' Hm' HN' HL') as Pa. cbn [lp nextO] in Pa.
  pose proof (lev_p m0 l Hm HN HL) as Ep.
  pose proof (lvK m0 p Ep) as EK. apply Z.eqb_eq in EK. rewrite Uo_eq, Kt_eq in EK.
  replace (4 * p + 11 - 1)%nat with p' in EK by lia.
  pose proof (lvU m0 p Ep) as HzA. apply Z.leb_le in HzA. rewrite Uo_eq in HzA.
  replace (4 * p + 11)%nat with (pk (S (S m0))) in HzA by lia.
  destruct (level_closed (S m0)) as (_ & _ & _ & HAe & HBe & _). cbv zeta in HAe, HBe.
  assert (EP : (pk (S (S m0)) - 1 = p')%nat) by lia.
  set (e := Z.of_N (a + 2) - tAz l + eAz (S m0)).
  assert (Htp3 : (3 <= Z.to_N (tpz (S m0) l))%N) by (unfold tpz, eBz, eAz, aL; lia).
  assert (HtA3 : (3 <= Z.to_N (tAz l))%N) by lia.
  assert (HK1 : Forall (le 2%nat) K1) by (apply K1_ge2; exact HKA).
  assert (PA : PreI K1 (pk (S (S m0))) (Z.to_N (tAz l)) (Z.to_N (tAz l)) (eAk (S (S m0)))).
  { pose proof (preI_odd (tAz l) HtA) as H. replace (tAz l - tAz l + eAz (S m0)) with (eAk (S (S m0))) in H by (rewrite HAe; unfold eAz, aL; lia).
    exact H. }
  assert (LBA : Z.of_N (Z.to_N (tpz (S m0) l)) - Z.of_N (Z.to_N (tAz l)) = eBk (S (S m0)) - eAk (S (S m0))).
  { rewrite HAe, HBe. unfold tpz, eBz, eAz, aL in *. lia. }
  assert (PT : PreI K1 (pk (S (S m0))) (Z.to_N (tAz l)) (a + 2) e).
  { pose proof (preI_odd (Z.of_N (a + 2)) ltac:(unfold cFz, eAz in *; (clear - EGs Ha HtA HtA3 Htp3 Pa;lia))) as H. rewrite N2Z.id in H. exact H. }
  pose proof (pinch_gap (S m0) K1 (Z.to_N (tpz (S m0) l)) (Z.to_N (tAz l)) HK1 Htp3 HtA3 PA LBA HzA HGs a e G X PT) as R.
  rewrite EP in R.
  specialize (R ltac:(unfold e, cFz, eAz in *; lia) ltac:(unfold e, cFz, eAz in *; lia) HX).
  assert (ED : map N.to_nat (deb p c gA gB (kOf l)) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 (S kk)))).
  { rewrite Ekk. destruct HN as (Hp & HgA & HgB & HCs). apply (deb_dstk p c gA gB Hp HgA HgB HCs). apply kStop_affL. }
  assert (EK1 : map N.to_nat (skipn 2 (lTkA l')) = K1).
  { cbn [lTkA nextO]. unfold nTkAo. cbn [app skipn]. unfold K1n. rewrite map_app, ED. reflexivity. }
  assert (EKA : map N.to_nat (lTkA l') = [2%nat; N.to_nat (Z.to_N (tpz (S m0) l))] ++ K1).
  { cbn [lTkA nextO]. unfold nTkAo. cbn [app map]. unfold K1n. rewrite map_app, ED. reflexivity. }
  rewrite EK1, EKA. cbn [lp nextO].
  replace (Z.to_N (6 * LN_ p' - 298 * aL (S m0) - 122)) with (N.of_nat (GsP (S m0))) by (rewrite <- EGs, <- nat_N_Z, N2Z.id; reflexivity).
  replace (Z.to_N (Z.of_N a - cFz)) with (Z.to_N (e - Kturn p' - Kd p')) by (unfold e, cFz, eAz; (clear - EK EKd EQ EU0 Ep HtA3 Htp3;lia)).
  exact R.
Qed.
End Odd.
End lin3e84_odd.
