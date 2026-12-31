(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand d27_to_s14_ffast c3_to_d16_seeds d27_to_d36_late e15_to_e17_bval e22_to_e57_ev e25_to_e67_next e63_to_e72_lev
 e70_to_e84_gen.
From L3 Require lin3e16_lives.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e63_inst.
Import lin3e23_seq lin3e56_memo lin3e67_step.
Definition tp2 : N := 0x1777777777777744c4cccca501111aa%N.
(* The first level has no tail. *)
Definition lv2 : Lv := levelOf 0 [] (Z.of_N tp2 - 183).
(* Counts of the step from one return at the left end to the next
   register, starting at the stated minimum gap. *)
Lemma st2 : lvSt lv2.
Proof.
  apply (seed_runs (lp lv2) (lgA lv2) (lgB lv2) (lNA lv2) (lTkA lv2) (lTkB lv2)
    (Z.to_N (WA (lp lv2) - cAC (S (lp lv2)) - 3 * zA (lp lv2) (lgA lv2) (lgB lv2) 0)) (Z.to_N (lNA lv2)) 39037 37360);
    try match goal with
    | |- (_ <= _)%nat => apply Nat.leb_le
    | |- (_ <= _)%Z => apply Z.leb_le
    end; vm_compute; reflexivity.
Qed.
End lin3e63_inst.

Module lin3e56_k3.
Import lin3e56_memo lin3e63_inst lin3e67_step lin3e70_step.
Local Open Scope nat_scope.
Definition lv3 : Lv := levelOf 1 (stepTail false lv2) (stepTime false 0 lv2).
End lin3e56_k3.

Module lin3e69_step.
Import lin3e16_child lin3e56_memo lin3e65_child lin3e67_step lin3e69_lci lin3e69_seq lin3e69_size.
Local Open Scope Z_scope.
Lemma FF_P4 p : FF (2 * p + 4) = 4096 * (4 ^ Z.of_nat p * 4 ^ Z.of_nat p).
Proof.
  unfold FF. replace (2 * p + 4 + 2)%nat with (2 * p + 6)%nat by lia.
  rewrite double_power. reflexivity.
Qed.
(* The child price is quadratic in F. The register contributes the
   linear correction R, which depends only on the row that the stop leaves. *)
Definition price_range F t :=
  F * F + 6 <= t /\ 4 * F ^ 2 + 100 * F <= 3 * t <= 5 * F ^ 2 - 100 * F.
Lemma table_price p a R : let F := FF (2 * p + 4) in
  Z.of_nat p = 46 * a + 12 -> 1 <= a -> 1000000 * (a + 1) <= F -> 0 <= R <= 64 * F ->
  price_range F ((UcR (2 * p + 4) (80 * a + 28 - 8 * Z.of_nat p - 30) + 5 * R) / 15 + 6).
Proof.
  intros F Pa A F0 RR. unfold price_range, UcR. fold F. rewrite !Z.pow_2_r.
  assert (U : 0 <= 120 * (Z.of_nat (2 * p + 4) + 3) * (F + 1) <= F * (F + 1)).
  { split; [apply Z.mul_nonneg_nonneg|apply Z.mul_le_mono_nonneg_r]; lia. }
  assert (1000000 * F <= F * F) by (apply Z.mul_le_mono_nonneg_r; lia). lia.
Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation F := (FF (2 * lp l + 4)).
Lemma F_Q : F = 4096 * Q /\ 3 * LN_ (2 * p + 4) + 1 = 1024 * Q.
Proof.
  rewrite FF_P4, pow4_sq. split; [reflexivity|].
  pose proof (lin3e17_law.LpN_Z (2 * p + 4)) as E. unfold LN_.
  replace (S (2 * p + 4)) with (2 * p + 5)%nat in E by lia.
  rewrite double_power in E. lia.
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e69_step.

Module lin3e71_step.
Import lin3d16_seeds lin3e23_seq lin3e16_lives lin3e56_memo lin3e56_k3 lin3e63_inst lin3e65_const lin3e67_step lin3e67_lock.
Local Open Scope Z_scope.
Theorem certW_lv m0 p Yz : S p = pk (S m0) -> Yz = 80 * aL m0 + 28 ->
  child_at (2 * p + 4) (Z.to_N Yz).
Proof.
  cbn [pk]. intros E ->. pose proof (lin3k_phi.Lp_pos m0). pose proof (lin3e16_lives.q4_lin (2 * p + 4) ltac:(lia)) as Q.
  apply child_at_lives; unfold aL; lia.
Qed.
Import lin3d26_debris lin3e16_child lin3e23_body lin3e29_m3 lin3e65_tail lin3e63_step lin3e65_use lin3e67_pre lin3e67_next lin3e69_lci lin3e69_easy.
(* A run at input x has the same register total as at t. Only its
   outgoing gap changes, by x-t. *)
Definition prefixAt (m : nat) (K : list N) (t x : Z) :=
  PreI (map N.to_nat K) (pk (S m)) (Z.to_N t) (Z.to_N x) (x - t + eAz m).
Lemma paired m t : 6 <= t ->
  (3 <= Z.to_N t)%N /\ (3 <= Z.to_N (shifted m t))%N /\
  eAk (S m) = eAz m /\ eBk (S m) = eBz m /\
  Z.of_N (Z.to_N (shifted m t)) - Z.of_N (Z.to_N t) = eBk (S m) - eAk (S m).
Proof.
  intro H. destruct (level_closed m) as (_ & _ & _ & A & B & _). cbv zeta in A, B.
  unfold shifted, eAz, eBz, aL. repeat split; lia.
Qed.
(* Two runs on the same tail certify both columns of the table. *)
Lemma level_runs m0 K t : let m := S m0 in
  Forall (le 2%nat) (map N.to_nat K) -> 6 <= t ->
  prefixAt m K t (shifted m t) -> prefixAt m K t t -> lvSt (levelOf m K t).
Proof.
  intros m HK T B A. set (p := (46 * lin3k_phi.Lp m0 + 12)%nat).
  assert (E : S p = pk (S m0)) by (unfold p; cbn [pk]; lia).
  pose proof (Qn_pk m0 p E) as Q. fold m in Q.
  pose proof (lvU m0 p E) as U. pose proof (lvK m0 p E) as KT.
  fold m in U. rewrite Q in U, KT.
  pose proof (gapB_val m KT) as EqB. fold (aL m) in EqB. fold (gBk m) in EqB.
  destruct (paired m t T) as (TA & TB & EA & EB & D).
  unfold prefixAt in A, B. replace (t - t + eAz m) with (eAk (S m)) in A by lia.
  replace (shifted m t - t + eAz m) with (eBk (S m)) in B by (unfold shifted; lia).
  destruct (memo_nextG m _ _ _ HK TB TA B A D U) as (KA & KB & MA & MB).
  assert (P : (46 * lin3k_phi.Lp m + 12 = pk (S m) - 1)%nat) by (cbn [pk]; lia).
  assert (P1 : S (pk (S m) - 1) = pk (S m)) by lia.
  pose proof (tokB1_val m) as Tok.
  unfold lvSt, MemoSt, levelOf. cbn [lp lgA lgB lNA lTkA lTkB map].
  replace (N.to_nat (Z.to_N (tokB1Z m))) with (tokB1 m) by lia.
  rewrite P, P1, <- (proj1 (consts (pk (S m)) ltac:(lia))). replace (Z.to_nat (gBk m)) with (gBn' m) by (unfold gBn'; rewrite EqB; reflexivity).
  split; [exact KA|]. split; [exact KB|]. split; [apply MA|exact MB].
Qed.
Import lin3e29_m3 lin3e70_step lin3e22_fam.
Section Tail.
Variables (m0 : nat) (l : Lv).
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (Nat.pred (kOf l)).
Local Notation Gs := (GsF p (kOf l) gA gB).
Local Notation F := (FF (2 * lp l + 4)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Hypothesis Haffine : affineTo p gA gB (kOf l).
Lemma tail_shape :
  map N.to_nat (tailO l) =
  dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 (kOf l))) ++ KAc.
Proof.
  destruct (level_num _ _ HL) as (Hp & HA & HB).
  unfold tailO. rewrite map_app, (deb_dstk _ _ _ Hp HA HB (kOf l) Haffine).
  reflexivity.
Qed.
Hypothesis St : lvSt l.
Lemma tail_ok : Forall (le 2%nat) (map N.to_nat (tailO l)).
Proof.
  rewrite tail_shape. destruct St as (HA & _).
  apply Forall_app. split; [apply dstk_ge2|exact HA].
Qed.
(* One step of the levels. The first one has b = false though its number is even:
   15 times the price of its register is still above 8 * 4 ^ (p + 1), so it falls through the whole train. *)
Theorem step_prefix b x : let a := stopA b l in
  Forall (le 2%nat) (map N.to_nat (stepTail b l)) -> crosses (stopQ b l) (stopM b l) (stopG b l) ->
  turnsAt (stopM b l) (stopQ b l) (map N.to_nat (stepTail b l)) (stopG b l) (landY m0) ->
  2 <= a -> landY m0 + 48 * Z.of_nat p + 120 <= lin3e55_off.EvEF (stopM b l) (stopQ b l) (stopG b l) -> 20000 * (aL m0 + 1) <= F -> 4 * a + 3 * F <= 4 * x ->
  prefixAt (S m0) (stepTail b l) (stepTime b m0 l) x.
Proof.
  intros a HK CX T A2 YV Big Low. destruct (level_lock _ _ HL) as (Ep & _).
  assert (Y0 : 0 <= landY m0) by (unfold landY, aL; lia).
  pose proof (prefix_law p _ _ _ _ (landY m0) x (eAz (S m0)) HK (stop_width b l) CX T A2 Y0 YV
    (certW_lv m0 p _ Ep eq_refl) (table_offset m0 p _ Ep eq_refl)) as H.
  unfold prefixAt. rewrite <- (Qn_pk m0 p Ep). apply H.
  change (lin3e55_off.aF (stopM b l) (stopQ b l) (stopG b l)) with a.
  assert (Pa : Z.of_nat p = 46 * aL m0 + 12) by (cbn [pk] in Ep; unfold aL; clear - Ep; lia).
  unfold eAz. rewrite (aL_S m0). clearbody a. clear - Low Big Pa. lia.
Qed.
Lemma odd_turns : (2 <= kOf l)%nat -> lNA l <= WB p - cAC p - 3 * zB p gA gB 0 ->
  (forall h, eEnd p gA gB k (h - 2) - KdC p = lin3e55_off.EvEF (S p) (S p) Gs - landY m0 + 6 + (h - lin3e55_off.aF (S p) (S p) Gs)) ->
  turnsAt (S p) (S p) (map N.to_nat (tailO l)) (stopG false l) (landY m0).
Proof.
  intros H2 HNA Gap. pose proof St as (HKA & HKB & MA & MB).
  destruct (level_num _ _ HL) as (Hp & HgA & HgB).
  assert (E : S k = kOf l) by lia. pose proof Haffine as Haff. rewrite <- E in Haff.
  change (stopG false l) with Gs. rewrite tail_shape. intros h H0 H1. cbv zeta in H1 |- *. rewrite <- Gap in H1 |- *.
  replace (S p - 1)%nat with p by lia.
  pose proof (turn_odd p gA gB (lNA l) k Hp HgA HgB Haff KAc KBc HKB MA MB (h - 2) ltac:(lia) ltac:(lia) HNA) as R. rewrite E in R. exact R.
Qed.
End Tail.
(* The leading digit is shorter at the first step. Only the two concrete inputs are used. *)
Theorem st3 : lvSt lv3.
Proof.
  pose proof (is_level 0 _ _ : Level 0 lv2) as V. pose proof (proj1 (level_lock _ _ V)) as P.
  assert (A : affineTo (lp lv2) (lgA lv2) (lgB lv2) (kOf lv2)).
  { intros i Hi. change (i < 27)%nat in Hi. do 27 (destruct i as [|i]; [vm_compute; repeat split; discriminate|]). lia. }
  assert (T : turnsAt (stopM false lv2) (stopQ false lv2) (map N.to_nat (stepTail false lv2)) (stopG false lv2) (landY 0)).
  { apply (odd_turns 0 lv2 V A st2).
    - apply Nat.leb_le. vm_compute. reflexivity.
    - apply Z.leb_le. vm_compute. reflexivity.
    - intro h. unfold eEnd.
      match goal with |- 4 * ?z + (h - 2 - ?W) + ?C - ?K = ?V - ?Y + 6 + (h - ?A) =>
        assert (E : 4 * z - 2 - W + C - K = V - Y + 6 - A) by (vm_compute; reflexivity); clear - E; lia end. }
  assert (X : crosses (stopQ false lv2) (stopM false lv2) (stopG false lv2)).
  { unfold crosses. repeat apply conj;
    try match goal with
    | |- (_ <= _)%nat => apply Nat.leb_le
    | |- (_ <= _)%Z => apply Z.leb_le
    | |- (_ <= _)%N => apply N.leb_le
    end; vm_compute; reflexivity. }
  assert (Low : forall x, 4 * stopA false lv2 + 3 * FF (2 * lp lv2 + 4) <= 4 * x -> prefixAt 1 (stepTail false lv2) (stepTime false 0 lv2) x).
  { intro x. apply (step_prefix 0 lv2 V false x (tail_ok 0 lv2 V A st2) X T).
    all: first [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity. }
  refine (level_runs 0 _ _ (tail_ok 0 lv2 V A st2) _ (Low _ _) (Low _ _)); apply Z.leb_le; vm_compute; reflexivity.
Qed.
End lin3e71_step.
