(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 d20_to_d32_climb d25_to_s5_absorb d27_to_d36_late e22_to_e57_ev e25_to_e67_next e63_to_e72_lev e74_to_e76_ev
 r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e74_c0.
Import lin3r_rules lin3r_round lin3d24_leftend lin3e22_fam lin3e23_body lin3e23_seq lin3e25_body lin3e56_memo lin3e65_const lin3e69_lci lin3e69_seq
 lin3e69_stop lin3e67_lock lin3e67_step lin3e74_cyc.
#[local] Set Default Proof Using "All".
Section C0.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (4 ^ Z.of_nat (lp l)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation x0 := (lin3e23_end.x0N (m0 + 2)).
Lemma x0_val : Z.of_N x0 = 76 + 160 * a.
Proof. pose proof (xs15 m0 l Hm HL 0) as E. change (16 ^ Z.of_nat 0) with 1 in E. unfold lin3e23_end.x0N. lia. Qed.
Lemma EV0_15 : 15 * EvEOf p x0 = 4096 * Q - 480 * (P4 * (76 + 160 * a)) - 76.
Proof. rewrite <- x0_val. exact (visit_price m0 l Hm HL 0). Qed.
Lemma G0_val : lin3e23_end.G0Z p kap = 6 * L - 298 * a - 122.
Proof.
  destruct (EvF_lv m0 l Hm HL) as [EE _]. pose proof (lev_L4 m0 l Hm HL) as L4.
  unfold lin3e23_end.G0Z. rewrite EE, N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z, x0_val.
  change (Z.of_N 2) with 2. change (Z.of_N 4) with 4. lia.
Qed.
Lemma EV0_bd : 240 * Q <= EvEOf p x0 /\ EvEOf p x0 - EvEOf p (xqN kap 0) = 32 * (P4 * (828 + 1440 * a)).
Proof.
  split.
  - pose proof EV0_15. destruct (base_room m0 l Hm HL). pose proof (P4_L m0 l Hm HL).
    pose proof (Q_big m0 l Hm HL). pose proof (Q_P4 m0 l Hm HL).
    assert (P4 * (76 + 160 * a) <= P4 * P4) by (apply Z.mul_le_mono_nonneg_l; lia). lia.
  - pose proof (visit_drop m0 l Hm HL 0) as D.
    change (16 ^ Z.of_nat 0) with 1 in D. rewrite Z.mul_1_r, (Z.add_comm _ 828) in D. exact D.
Qed.
Local Notation G0 := (Z.to_N (lin3e23_end.G0Z (lp l) (m0 + 2))).
Lemma G0_eq : G0 = visitG m0 l 0.
Proof. rewrite G0_val. unfold visitG. change (visitX m0 0) with x0. pose proof x0_val. f_equal. lia. Qed.
Hypothesis St : lvSt l.
(* The row that the start leaves turns like the row of every visit. If it has e blanks more, they go into the gap. *)
Theorem start_extra Fb R X e : Fin X ->
  lin3e23_end.Start p KAc G0 Fb R -[tm]->+ lin3t_round.CHr 0inf (KAc ++ KA) (repeat Tp (S (Z.to_nat (visitN m0 l 0) + e))) X ->
  lin3e23_end.Start p KAc G0 Fb R -[tm]->+ SA p KAc gAn gBn 0 (Z.to_N (visitFb m0 l 0)) ([S0]^^e *> X).
Proof.
  intros HX W. destruct (visit_room m0 l Hm HL 0 ltac:(lia)) as (_ & N & F).
  destruct (levC m0 l Hm HL) as (_ & _ & ECA & _ & _ & EWA & EWB).
  destruct (z_closed m0 l Hm HL 0) as [A0 _]. change (16 ^ Z.of_nat 0) with 1 in A0.
  destruct (level_lock _ _ HL) as (_ & EgB & _). unfold gBk in EgB. pose proof (lev_pa m0 l Hm HL).
  pose proof (lev_L4 m0 l Hm HL). destruct (base_room m0 l Hm HL). pose proof x0_val as X0.
  destruct St as (HKA & HKB & MA & MB). destruct (level_num _ _ HL) as (Hp & HgA & HgB). pose proof (level_na _ _ HL) as NA.
  destruct (consts p ltac:(lia)) as (EUB & _ & EKd). pose proof (levC m0 l Hm HL) as (_ & EUB' & _ & _ & EKd' & _).
  pose proof (mA0_eq p gA gB Hp HgA HgB ltac:(lia)) as M.
  pose proof (lin3d32_climb.six_Lp p) as E6. fold (gd p) in E6.
  pose proof (Q_big m0 l Hm HL). pose proof (P4_L m0 l Hm HL).
  assert (EF : visitFb m0 l 0 = visitN m0 l 0 - 32 * L + 4 * Z.of_N x0 - 320 * a - 116) by (unfold visitFb, visitN; change (visitX m0 0) with x0; lia).
  set (r := (Z.to_nat (visitN m0 l 0) + e)%nat) in *. assert (Er : Z.of_nat r = visitN m0 l 0 + Z.of_nat e) by (unfold r; lia).
  assert (E : eT p gAn gBn 0 r = KdC p + (visitFb m0 l 0 + Z.of_nat e)).
  { unfold eT. change (eB p gAn gBn 0) with (eB0 p gBn). unfold eB0. rewrite EUB. lia. }
  pose proof (visit_turn p Hp KAc (map N.to_nat (lTkB l)) gAn gBn (Z.to_nat (lNA l)) HKB MA MB 0 r ltac:(lia) ltac:(lia)) as T.
  rewrite E, EKd in T. rewrite <- SA_split.
  replace (Z.to_N (visitFb m0 l 0) + N.of_nat e)%N with (Z.to_N (KdC p + (visitFb m0 l 0 + Z.of_nat e) - KdC p)) by lia.
  eapply progress_trans; [exact W|]. eapply progress_evstep_trans; [exact (back KAc r X HKA)|].
  refine (T _ _ _ X HX); [intros _; lia|lia|].
  change (Z.to_nat (lNA l) <= gd p)%nat. lia.
Qed.
(* The start reads visitU 0 blanks. Behind its overflow, g more stay on the tape. *)
Theorem start_SA g R : Fin R ->
  lin3e23_end.Start p KAc G0 (visitU m0 l 0 + N.of_nat g) R -[tm]->+
  SA p KAc gAn gBn 0 (Z.to_N (visitFb m0 l 0)) (lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^g *> R).
Proof.
  intro HF. pose proof (Q_big m0 l Hm HL). pose proof (P4_big m0 l Hm HL). destruct EV0_bd as [V0 _].
  assert (Eg : gOf p x0 (visitU m0 l 0 + N.of_nat g) = Z.of_nat g).
  { rewrite (gOf_val m0 l Hm HL). unfold visitU, visitV. change (visitX m0 0) with x0. lia. }
  assert (Fr : FreshRun p x0 G0 (visitU m0 l 0 + N.of_nat g)).
  { rewrite G0_eq. exact (visit_fresh m0 l Hm HL 0 _ ltac:(lia) (eq_ind_r (Z.le 0) (Zle_0_nat g) Eg)). }
  refine (start_extra _ R (lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^g *> R) 0 _ _); [apply Fin_app, Fin_pow, HF|].
  destruct (Fr 0inf (KAc ++ KA) R) as (rho & nE & A & W). pose proof (visit_row m0 l Hm HL 0 ltac:(lia)) as R0. change (visitX m0 0) with x0 in R0. rewrite <- G0_eq in R0. rewrite R0 in A. rewrite Eg, Nat2Z.id in W.
  replace (S (Z.to_nat (visitN m0 l 0) + 0)) with (S (3 + (3 * rho + nE))) by lia. exact W.
Qed.
End C0.
End lin3e74_c0.
