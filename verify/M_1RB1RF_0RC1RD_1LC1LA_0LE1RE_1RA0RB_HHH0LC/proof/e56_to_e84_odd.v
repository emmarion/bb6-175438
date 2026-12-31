(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late d27_to_s14_ffast e22_to_e57_ev e25_to_e67_next
 e35_to_e702_origin e56_to_e71_step e63_to_e72_lev e68_to_e70_alg e70_to_e84_gen e72_climb_to_climb e72_to_e76_num e74_to_e91_irr.
From L3 Require lin3e23_val2 lin3e55_off.
Unset Lia Cache. Unset Nia Cache.

Module lin3e84_level.
Local Open Scope Z_scope.
Import lin3e16_child lin3e67_pre lin3e70_step lin3e67_lock lin3e69_stop lin3e69_size lin3e25_body lin3e72_climb lin3e72_run lin3e16_child
 lin3e23_seq lin3e65_const lin3e69_lci lin3e69_seq lin3e55_off lin3e56_memo lin3e63_step lin3e67_step lin3e70_chk lin3e70_step lin3e71_step
 lin3e72_run lin3e72_num lin3e72_climb.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation z := (zA (lp l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation F := (FF (2 * lp l + 4)).
Lemma even_shape : map N.to_nat (stepTail true l) = K1Z p k gA gB ++ map N.to_nat (lTkA l).
Proof.
  destruct (evC_all m0 l Hm He HL) as (_ & _ & _ & _ & Aff & MR0 & _).
  cbn [stepTail map]. rewrite (tail_shape m0 l HL Aff).
  replace (N.to_nat (reTokE l)) with (3 + Z.to_nat (mRE p k gA gB))%nat by (unfold reTokE; lia). reflexivity.
Qed.
(* The register that leaves the two tokens has run; the one behind it turns to the stop. *)
Theorem even_turns : lvSt l -> turnsAt (stopM true l) (stopQ true l) (map N.to_nat (stepTail true l)) (stopG true l) (landY m0).
Proof.
  intros (HKA & HKB & MA & MB) h H2 H0. cbv zeta in *.
  change (lin3e55_off.aF (stopM true l) (stopQ true l) (stopG true l)) with (stopA true l) in *.
  rewrite (aE_val m0 l Hm He HL) in *. cbn [stopM stopQ stopG] in *. unfold landY in *.
  pose proof (evC_all m0 l Hm He HL) as EC. destruct (level_num _ _ HL) as (Hp & HgA & HgB).
  assert (H4 : 0 <= - 64 * z - 416 * Lm - 9152 * a - 2804 + Z.of_N (Z.to_N (h - 2))) by lia.
  pose proof (turn_col p k gA gB (lNA l) _ _ HKB MA MB _ EC (bevE m0 l Hm He HL _ H4)) as T.
  pose proof (FbT_val m0 l Hm He HL _ H4) as EF.
  rewrite even_shape. match goal with |- Turn _ _ _ _ ?u ?v => replace u with (N.to_nat (Z.to_N (h - 2))) by lia;
    replace v with (FbT p k gA gB (Z.to_N (h - 2))) by lia end. exact T.
Qed.
End Real.
#[local] Set Default Proof Using "Type".
(* THE LEVEL. The parity of its number chooses the register of the stop (stopM, stopQ, stopG), and at an even level it puts
   two tokens in front of the list. Nothing else about the step depends on it. *)
Section Level.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Local Notation b := (Nat.even m0).
Local Notation F := (FF (2 * lp l + 4)).
Lemma even_ge2 : b = true -> (2 <= m0)%nat.
Proof using Hm. clear HL. destruct m0 as [|[|m]]; [lia|discriminate|lia]. Qed.
Theorem level_stop : lin3e22_fam.crosses (stopQ b l) (stopM b l) (stopG b l) /\ 20000 * (aL m0 + 1) <= F /\
  landY m0 + 48 * Z.of_nat (lp l) + 120 <= EvEF (stopM b l) (stopQ b l) (stopG b l) /\ landY m0 <= stopA b l <= 2 * F /\ (b = true -> 4 * stopA b l <= F).
Proof using Hm HL.
  destruct (lin3e69_step.F_Q m0 l Hm HL) as [FQ _]. destruct (Q_bd m0 l Hm HL) as (QL & QA & _).
  destruct b eqn:E.
  - pose proof (even_ge2 E) as H2. destruct (factsE m0 l H2 E HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & E0 & E1 & Q0 & _).
    split; [exact (even_crosses m0 l H2 E HL)|]. rewrite (aE_val m0 l H2 E HL). unfold landY. cbn [stopM stopQ stopG].
    pose proof (lev_pa m0 l Hm HL) as Pl. set (V := EvEF _ _ _) in *. set (x := zA _ _ _ _) in *. clearbody V x. lia.
  - assert (Ho : Nat.odd m0 = true) by (unfold Nat.odd; rewrite E; reflexivity).
    pose proof (aS_val m0 l Hm HL) as EA. destruct (Sv_bd m0 l Hm HL) as [S0 S1]. destruct (T_bd m0 l Hm HL) as [T0 T1].
    pose proof (lev_am m0 l Hm HL) as Am. pose proof (lev_pa m0 l Hm HL) as Pl.
    unfold stopA. cbn [stopM stopQ stopG]. rewrite EA. split; [exact (stop_crosses m0 l Hm HL Ho)|]. unfold landY.
    set (V := EvEF _ _ _) in *. set (T := lin3e22_fam.freshPrice _ _) in *. clearbody V T. lia.
Qed.
Theorem level_time : lin3e69_step.price_range F (levelTime m0 l).
Proof using Hm HL.
  destruct level_stop as (_ & _ & _ & A & _). pose proof (lev_pa m0 l Hm HL) as Pa. pose proof (lev_am m0 l Hm HL) as Am.
  destruct (lin3e69_step.F_Q m0 l Hm HL) as [FQ _]. destruct (Q_bd m0 l Hm HL) as (_ & QA & _).
  unfold stepTime, lin3e67_pre.price15, landY in *. apply lin3e69_step.table_price; lia.
Qed.
Hypothesis St : lvSt l.
Theorem level_turns : turnsAt (stopM b l) (stopQ b l) (map N.to_nat (stepTail b l)) (stopG b l) (landY m0).
Proof using Hm HL St.
  destruct b eqn:E; [exact (even_turns m0 l (even_ge2 E) E HL St)|].
  pose proof (level_na _ _ HL) as HNA. destruct (levC m0 l Hm HL) as (_ & EUB & _ & ECB & EKd & _ & EWB).
  destruct (z_closed m0 l Hm HL 0) as [A0 B0]. pose proof (lev_pa m0 l Hm HL) as Pa. pose proof (lev_Lp m0 l Hm HL) as Lp16.
  apply (odd_turns m0 l HL (lin3e69_seq.kOf_aff m0 l Hm HL) St (kOf_ge2 m0 l Hm HL)).
  - rewrite ECB, B0. rewrite EWB in HNA |- *. lia.
  - intro h. rewrite (odd_gap m0 l Hm HL h). reflexivity.
Qed.
Lemma level_tail : Forall (le 2%nat) (map N.to_nat (levelTail m0 l)).
Proof using Hm HL St.
  pose proof (tail_ok m0 l HL (lin3e69_seq.kOf_aff m0 l Hm HL) St) as T.
  unfold stepTail. destruct b eqn:E; [|exact T].
  assert (MR0 : 0 <= mRE (lp l) (kOf l) (lgA l) (lgB l)) by apply (evC_all m0 l (even_ge2 E) E HL). cbn [map]. constructor; [apply le_n|]. constructor; [unfold reTokE; lia|exact T].
Qed.
(* A table column of the level. The input has to pay for the row of the overflow and for three quarters of F. *)
Theorem level_prefix x : 4 * stopA b l + 3 * F <= 4 * x -> prefixAt (S m0) (levelTail m0 l) (levelTime m0 l) x.
Proof using Hm HL St.
  destruct level_stop as (C & Big & V & A & _). pose proof (lev_am m0 l Hm HL) as Am.
  apply (step_prefix m0 l HL b x level_tail C level_turns); [unfold landY in A; lia|exact V|exact Big].
Qed.
Lemma level_long x : F * F <= x -> prefixAt (S m0) (levelTail m0 l) (levelTime m0 l) x.
Proof using Hm HL St.
  intro X. destruct level_stop as (_ & Big & _ & A & _). pose proof (lev_am m0 l Hm HL) as Am.
  assert (20000 * F <= F * F) by (apply Z.mul_le_mono_nonneg_r; lia). apply level_prefix. lia.
Qed.
End Level.
End lin3e84_level.

Module lin3e72_ind.
Import lin3e56_memo lin3e56_k3 lin3e67_step lin3e70_step.
Local Open Scope Z_scope.
Fixpoint seqL (n : nat) : Lv :=
  match n with
  | O => lv3
  | S j => let l := seqL j in levelOf (S (S j)) (levelTail (S j) l) (levelTime (S j) l)
  end.
Lemma n_ev n : Nat.odd n = true -> (2 <= S n)%nat /\ Nat.even (S n) = true.
Proof. intro H. split; [destruct n; [discriminate | lia]|]. rewrite Nat.even_succ. exact H. Qed.
Lemma even_S n : Nat.even n = false -> Nat.even (S n) = true /\ (2 <= S n)%nat.
Proof.
  intro H. destruct (n_ev n (proj2 (negb_true_iff _) H)) as [A B]. exact (conj B A).
Qed.
End lin3e72_ind.

Module lin3e72_join.
Import lin3e16_child lin3e70_step lin3e84_level lin3e56_memo lin3e65_const lin3e67_step lin3e71_step lin3e72_ind.
Local Open Scope Z_scope.
(* The numbers of a level need no induction. *)
Lemma seq_level n : Level (S n) (seqL n).
Proof. destruct n; apply is_level. Qed.
Theorem seq_runs n : lvSt (seqL n).
Proof.
  induction n as [|n R]; [exact st3|].
  pose proof (seq_level n) as HL. assert (Hm : (1 <= S n)%nat) by lia.
  destruct (level_time (S n) _ Hm HL) as [T _].
  assert (Sq : 0 <= FF (2 * lp (seqL n) + 4) * FF (2 * lp (seqL n) + 4)) by apply Z.square_nonneg.
  refine (level_runs (S n) _ (levelTime (S n) (seqL n)) (level_tail (S n) _ Hm HL R) ltac:(lia) (level_long (S n) _ Hm HL R _ _) (level_long (S n) _ Hm HL R _ _)); [|lia].
  unfold shifted, eAz, eBz, aL. lia.
Qed.
(* From here on only seq_level and lp_S say what the numbers are. *)
#[global] Opaque seqL.
End lin3e72_join.

Module lin3e74_run.
Import lin3e65_const lin3e69_lci lin3e56_memo lin3e72_ind lin3e72_join lin3e74_c0.
Local Open Scope Z_scope.
Section Run.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Theorem G0_seq : lin3e23_end.G0Z p (S n + 2) = 6 * LN_ p - 298 * aL (S n) - 122.
Proof. exact (G0_val (S n) l ltac:(lia) (seq_level n)). Qed.
End Run.
End lin3e74_run.

Module lin3e79_room.
Import lin3b1_jump lin3d18_frame lin3e35_cst.
Local Open Scope Z_scope.
Lemma KdU_bnd q : (1 <= q)%nat -> lin3d27_death.tollL q + 4 <= 10 * Z.of_N (LpN q).
Proof.
  intro Hq. pose proof (toll_gen q Hq). lia.
Qed.
End lin3e79_room.

Module lin3e84_odd.
Import lin3k_phi lin3b1_jump lin3d16_seeds lin3d25_comp lin3d27_death lin3e23_seq lin3e56_memo lin3e65_tail lin3e65_use lin3e65_const lin3e67_next
 lin3e67_step lin3e67_lock lin3e69_lci lin3e69_seq lin3e84_gen.
Local Open Scope Z_scope.
Lemma Lp_LN q : Z.of_nat (Lp q) = LN_ q.
Proof. unfold LN_. rewrite (LpN_eq q). lia. Qed.
Section Lev.
Variables (m : nat) (l : Lv).
Hypothesis Hm : (1 <= m)%nat.
Hypothesis HL : Level m l.
Local Notation p := (lp l).
Local Notation L := (LN_ (lp l)).
Lemma lev_Q : pk (S m) = S p. Proof. destruct (level_lock _ _ HL) as (E & _). lia. Qed.
Lemma lev_U : Uout (S p) = 24 * L /\ Uout p = 6 * L - 2 /\ Kd p = 2 * L - 3 * Z.of_nat p.
Proof.
  destruct (level_num _ _ HL) as (Hp & _). destruct (consts (S p) ltac:(lia)) as (EUA & _). destruct (consts p ltac:(lia)) as (EUB & _ & EKd).
  destruct (levC m l Hm HL) as (A & B & _ & _ & D & _). lia.
Qed.
Lemma lev_gA : Z.of_nat (gAn' m) = 24 * L - 266 - 538 * aL m.
Proof.
  destruct lev_U as (EU & _). pose proof (lev_Lp m l Hm HL) as HLp. pose proof (lev_pa m l Hm HL) as Pa.
  unfold gAn'. rewrite lev_Q, EU. unfold zAk. lia.
Qed.
Lemma lev_Gs : Z.of_nat (tokB1 m - 2) <= Z.of_nat (gAn' m) + Z.of_nat (6 * Lp (pk (S m) - 1)) /\
  Z.of_nat (GsP m) = 6 * L - 298 * aL m - 122.
Proof.
  pose proof lev_gA as EG. pose proof (tokB1_val m) as ET. unfold tokB1Z in ET.
  rewrite <- lin3s2_train.pw2_eq, lev_Q, lin3e72_lev.pw2_k, lin3e69_lci.LN_S in ET. fold (aL m) in ET.
  pose proof (lev_Lp m l Hm HL) as HLp. pose proof (lev_pa m l Hm HL) as Pa.
  assert (E6 : Z.of_nat (6 * Lp (pk (S m) - 1)) = 6 * L).
  { rewrite lev_Q. replace (S p - 1)%nat with p by lia. rewrite Nat2Z.inj_mul, Lp_LN. reflexivity. }
  unfold GsP. split; lia.
Qed.
End Lev.
End lin3e84_odd.

Module lin3e25_far2.
(* The start of level three, as the run from the blank tape reaches it, and the
   word that lies on its far side. *)
Import lin3b2_rle lin3e56_memo lin3e72_ind.
Local Open Scope N_scope.
Definition Xfar : list run :=
  (S1, 7) :: [(S0, 1); (S1, 6)]^^3829 ++
  [(S0, 1); (S1, 15); (S0, 1); (S1, 3); (S0, 1); (S1, 9); (S0, 1); (S1, 6);
   (S0, 1); (S1, 3); (S0, 1); (S1, 3); (S0, 1); (S1, 7)].
Definition start3 := lin3e23_end.Start (lp (seqL 0)) (map N.to_nat (lTkA (seqL 0))) (Z.to_N (lin3e23_end.G0Z (lp (seqL 0)) (0+1+2)))
  lin3e23_val2.Fb00_e2 (den Xfar 0inf).
End lin3e25_far2.
