(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e12_to_e17_bval e51_to_e93_frz.
From L3 Require lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e116_abs.
Import lin3e51_sweepv lin3e93_sweep lin3e12_place lin3e17_val.
Fixpoint trv (p : nat) (I : Z) : Z := match p with O => I | S p' => trv p' (4 * I + 6 - 2 * 4 ^ Z.of_nat (S p')) end.
Lemma trv_closed p : forall I, 15 * trv p I = 15 * 4 ^ Z.of_nat p * I + 30 * 4 ^ Z.of_nat p - 8 * 16 ^ Z.of_nat p - 22.
Proof.
  induction p as [|p IH]; intro I; [cbn; lia|]. cbn [trv]. rewrite IH.
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia.
  assert (E : 16 ^ Z.of_nat p = 4 ^ Z.of_nat p * 4 ^ Z.of_nat p).
  { change 16 with (4 * 4). rewrite Z.pow_mul_l. reflexivity. }
  rewrite E. generalize (4 ^ Z.of_nat p). intro a. ring.
Qed.
Lemma dtsN_S p : dtsN (S p) = (6 * lin3e0_fastphi.LpF p)%N :: dtsN p.
Proof. reflexivity. Qed.
Lemma sixLz p : Z.of_N (6 * lin3e0_fastphi.LpF p) = 2 * 4 ^ Z.of_nat (S p) - 2.
Proof.
  rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e12_place.sixL p) as E. apply (f_equal Z.of_N) in E.
  rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, nat_N_Z in E. change (Z.of_N 2) with 2 in E. change (Z.of_N 4) with 4 in E. lia.
Qed.
Lemma six_ge4 p : (4 <= 6 * lin3e0_fastphi.LpF p)%N.
Proof.
  apply N2Z.inj_le. rewrite sixLz, Nat2Z.inj_succ, Z.pow_succ_r by lia.
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat p) ltac:(lia) ltac:(lia)). change (Z.of_N 4) with 4. lia.
Qed.
Lemma bres2 (Iv : Z) : (- Iv) mod 4 = 2 -> bres Iv = 2%nat.
Proof. intro H. unfold bres. rewrite H. reflexivity. Qed.
Lemma bres_step (Iv : Z) p : (- (4 * Iv + 4 - (2 * 4 ^ Z.of_nat (S p) - 2))) mod 4 = 2.
Proof.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  replace (- (4 * Iv + 4 - (2 * (4 * 4 ^ Z.of_nat p) - 2))) with (2 + (2 * 4 ^ Z.of_nat p - Iv - 2) * 4) by ring.
  rewrite Z_mod_plus_full. reflexivity.
Qed.
Lemma lval_step Hd q Iv p : bres Iv = 2%nat ->
  lval Hd (S q) (4 * Iv + 4 - (2 * 4 ^ Z.of_nat (S p) - 2)) = 4 * lval Hd q Iv - 2 * 4 ^ Z.of_nat (S p).
Proof.
  intro Hb. unfold lval. rewrite Hb, (bres2 _ (bres_step Iv p)), !p4_eq.
  rewrite (Nat2Z.inj_succ (S q)), Z.pow_succ_r by lia. change (Z.of_nat 2) with 2. ring.
Qed.
Definition thr (p : nat) (L : Z) : bool := 8 * 4 ^ Z.of_nat (S p) * (16 ^ Z.of_nat p - 1) <=? 15 * L * 16 ^ Z.of_nat p.
Lemma thr_step p L : thr (S p) L = ((0 <=? L) && thr p (4 * L - 2 * 4 ^ Z.of_nat (S (S p))))%bool.
Proof.
  unfold thr. rewrite !(Nat2Z.inj_succ (S p)), !(Nat2Z.inj_succ p), !Z.pow_succ_r by lia.
  assert (Ha : 0 < 4 ^ Z.of_nat p) by (apply Z.pow_pos_nonneg; lia).
  assert (Hb : 0 < 16 ^ Z.of_nat p) by (apply Z.pow_pos_nonneg; lia).
  set (a := 4 ^ Z.of_nat p) in *. set (b := 16 ^ Z.of_nat p) in *.
  destruct (Z.leb_spec 0 L) as [H0|H0]; cbn [andb].
  - destruct (Z.leb_spec (8 * (4 * (4 * a)) * (16 * b - 1)) (15 * L * (16 * b))) as [H1|H1];
    destruct (Z.leb_spec (8 * (4 * a) * (b - 1)) (15 * (4 * L - 2 * (4 * (4 * a))) * b)) as [H2|H2]; try reflexivity; exfalso;
    revert H1 H2; generalize (a * b), (L * b); clear -Ha Hb H0; intros; nia.
  - destruct (Z.leb_spec (8 * (4 * (4 * a)) * (16 * b - 1)) (15 * L * (16 * b))) as [H1|H1]; [exfalso|reflexivity].
    assert (L * b <= - b) by nia. nia.
Qed.
Lemma thr0 L : thr 0 L = (0 <=? L).
Proof.
  unfold thr. change (4 ^ Z.of_nat 1) with 4. change (16 ^ Z.of_nat 0) with 1.
  destruct (Z.leb_spec 0 L), (Z.leb_spec (8 * 4 * (1 - 1)) (15 * L * 1)); try reflexivity; lia.
Qed.
Section Train.
Variable k : kd.
Hypothesis Hk : k = K1 \/ k = KE.
Variable Hd : list nat.
Lemma vmk_res2 q Iv (h : N) : bres Iv = 2%nat -> (4 <= h)%N ->
  vmk (k, Hd, q, Iv) h = if 0 <=? lval Hd q Iv then Some (k, Hd, S q, 4 * Iv + 4 - Z.of_N h) else None.
Proof.
  intros Hb Hh. unfold vmk. rewrite Hb. destruct Hk as [-> | ->].
  - assert (E : (4 <=? Z.of_N h) = true) by (apply Z.leb_le; lia). rewrite E, andb_true_r. reflexivity.
  - reflexivity.
Qed.
Theorem vtrain_dts p : forall q Iv, bres Iv = 2%nat ->
  vtrain (k, Hd, q, Iv) (dtsN (S p)) = if thr p (lval Hd q Iv) then Some (k, Hd, (S p + q)%nat, trv (S p) Iv) else None.
Proof.
  induction p as [|p IH]; intros q Iv Hb.
  - rewrite dtsN_S. cbn [dtsN vtrain]. pose proof (sixLz 0) as Eh6. change (2 * 4 ^ Z.of_nat 1 - 2) with 6 in Eh6.
    rewrite (vmk_res2 q Iv _ Hb) by apply six_ge4.
    rewrite thr0. destruct (0 <=? lval Hd q Iv); [|reflexivity]. rewrite Eh6. f_equal. cbn [trv]. change (4 ^ Z.of_nat 1) with 4. f_equal. ring.
  - rewrite dtsN_S. cbn [vtrain]. pose proof (sixLz (S p)) as Eh6.
    rewrite (vmk_res2 q Iv _ Hb) by apply six_ge4.
    rewrite thr_step. destruct (0 <=? lval Hd q Iv); cbn [andb]; [|reflexivity].
    rewrite Eh6. rewrite IH by (apply bres2, bres_step). rewrite (lval_step Hd q Iv (S p) Hb).
    destruct (thr p _); [|reflexivity]. f_equal. f_equal; [f_equal; lia|].
    cbn [trv]. f_equal. ring.
Qed.
End Train.
Lemma bres_trv p I : bres (trv (S p) I) = 2%nat.
Proof.
  revert I. induction p as [|p IH]; intro I.
  - cbn [trv]. apply bres2. change (4 ^ Z.of_nat 1) with 4.
    replace (- (4 * I + 6 - 2 * 4)) with (2 + (- I) * 4) by ring. rewrite Z_mod_plus_full. reflexivity.
  - change (trv (S (S p)) I) with (trv (S p) (4 * I + 6 - 2 * 4 ^ Z.of_nat (S (S p)))). apply IH.
Qed.
Lemma lval_trv Hd p : forall q Iv, bres Iv = 2%nat ->
  15 * lval Hd (S p + q) (trv (S p) Iv) = 15 * 4 ^ Z.of_nat (S p) * lval Hd q Iv - 8 * 16 ^ Z.of_nat (S p) + 8.
Proof.
  induction p as [|p IH]; intros q Iv Hb.
  - cbn [trv]. change (4 ^ Z.of_nat 1) with 4. change (16 ^ Z.of_nat 1) with 16.
    replace (4 * Iv + 6 - 2 * 4) with (4 * Iv + 4 - (2 * 4 ^ Z.of_nat 1 - 2)) by (change (4 ^ Z.of_nat 1) with 4; ring).
    change (1 + q)%nat with (S q). rewrite (lval_step Hd q Iv 0 Hb). change (4 ^ Z.of_nat 1) with 4. ring.
  - change (trv (S (S p)) Iv) with (trv (S p) (4 * Iv + 6 - 2 * 4 ^ Z.of_nat (S (S p)))).
    replace (4 * Iv + 6 - 2 * 4 ^ Z.of_nat (S (S p))) with (4 * Iv + 4 - (2 * 4 ^ Z.of_nat (S (S p)) - 2)) by ring.
    replace (S (S p) + q)%nat with (S p + S q)%nat by lia.
    rewrite IH by (apply bres2, bres_step). rewrite (lval_step Hd q Iv (S p) Hb).
    rewrite !(Nat2Z.inj_succ (S p)), !Z.pow_succ_r by lia.
    assert (E : 16 ^ Z.of_nat (S p) = 4 ^ Z.of_nat (S p) * 4 ^ Z.of_nat (S p)).
    { change 16 with (4 * 4). rewrite Z.pow_mul_l. reflexivity. }
    rewrite E. generalize (4 ^ Z.of_nat (S p)), (lval Hd q Iv). intros a L. ring.
Qed.
Lemma thr_suff p L : 8 * 4 ^ Z.of_nat (S p) <= 15 * L -> thr p L = true.
Proof.
  intro H. unfold thr. apply Z.leb_le.
  assert (Hb : 0 < 16 ^ Z.of_nat p) by (apply Z.pow_pos_nonneg; lia).
  assert (Ha : 0 < 4 ^ Z.of_nat (S p)) by (apply Z.pow_pos_nonneg; lia).
  assert (H4 : 8 * 4 ^ Z.of_nat (S p) * 16 ^ Z.of_nat p <= 15 * L * 16 ^ Z.of_nat p) by (apply Z.mul_le_mono_nonneg_r; lia).
  nia.
Qed.
Definition I1of (Iv : Z) (p : nat) : Z := 4 * Iv + 4 - (2 * 4 ^ Z.of_nat (S (S p)) - 2).
Lemma vmk_first Hd q Iv p : Nat.even (bres Iv) = true -> 0 <= lval Hd q Iv ->
  vmk (K1, Hd, q, Iv) (6 * lin3e0_fastphi.LpF (S p)) = Some (K1, Hd, S q, I1of Iv p).
Proof.
  intros Hev HL. unfold vmk, I1of. rewrite sixLz. pose proof (six_ge4 (S p)) as H4. apply N2Z.inj_le in H4. rewrite sixLz in H4.
  assert (E0 : (0 <=? lval Hd q Iv) = true) by (apply Z.leb_le; exact HL).
  assert (E4 : (4 <=? 2 * 4 ^ Z.of_nat (S (S p)) - 2) = true) by (apply Z.leb_le; exact H4).
  destruct (bres_spec Iv) as (d & _ & Hlt).
  destruct (bres Iv) as [|[|[|[|b]]]]; try discriminate; try lia; rewrite E0, ?E4; reflexivity.
Qed.
Theorem absorb_T Hd q Iv p (g : N) : Nat.even (bres Iv) = true -> 0 <= lval Hd q Iv ->
  8 * 4 ^ Z.of_nat (S p) + 15 * (Z.of_nat (S p + S q) + 8) <= 15 * lval Hd (S q) (I1of Iv p) ->
  32 * Z.of_nat (S p + S q) + 72 <= Z.of_N g ->
  vobj (K1, Hd, q, Iv) (OT (dtsN (S (S p))) g) = Some (KV, Hd, (3 + (S p + S q))%nat, 64 * trv (S p) (I1of Iv p) + 152 - Z.of_N g).
Proof.
  intros Hev HL HT Hg. cbn [vobj]. rewrite dtsN_S. cbn [vtrain]. rewrite (vmk_first Hd q Iv p Hev HL).
  assert (Hb1 : bres (I1of Iv p) = 2%nat) by (apply bres2, bres_step).
  rewrite (vtrain_dts K1 (or_introl eq_refl) Hd p (S q) _ Hb1).
  assert (Hp : 0 <= Z.of_nat (S p + S q)) by lia.
  rewrite (thr_suff p (lval Hd (S q) (I1of Iv p)) ltac:(lia)).
  pose proof (lval_trv Hd p (S q) _ Hb1) as EL.
  assert (Ha : 1 <= 4 ^ Z.of_nat (S p)) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S p)) ltac:(lia) ltac:(lia)); lia).
  assert (E16 : 16 ^ Z.of_nat (S p) = 4 ^ Z.of_nat (S p) * 4 ^ Z.of_nat (S p)).
  { change 16 with (4 * 4). rewrite Z.pow_mul_l. reflexivity. }
  assert (HLe : Z.of_nat (S p + S q) + 8 <= lval Hd (S p + S q) (trv (S p) (I1of Iv p))).
  { rewrite E16 in EL. revert EL HT Ha Hp. generalize (4 ^ Z.of_nat (S p)), (lval Hd (S q) (I1of Iv p)),
      (lval Hd (S p + S q) (trv (S p) (I1of Iv p))), (Z.of_nat (S p + S q)). clear. intros a L1 L2 n EL HT Ha Hp. nia. }
  unfold vend. rewrite (bres_trv p (I1of Iv p)). cbn [Nat.even].
  assert (E1 : (Z.of_nat (S p + S q) + 4 * Z.of_nat 2 <=? lval Hd (S p + S q) (trv (S p) (I1of Iv p))) = true)
    by (apply Z.leb_le; change (Z.of_nat 2) with 2; lia).
  assert (E2 : (32 * Z.of_nat (S p + S q) + 72 <=? Z.of_N g) = true) by (apply Z.leb_le; exact Hg).
  rewrite E1, E2. reflexivity.
Qed.
Theorem absorb_KE Hd q Iv p (o : bool) (g : N) : (bres Iv < 3)%nat -> 0 <= lval Hd q Iv ->
  8 * 4 ^ Z.of_nat (S p) <= 15 * lval Hd (S q) (I1of Iv p) ->
  vobj (KE, Hd, q, Iv) (if o then OA (dtsN (S (S p))) g else OT (dtsN (S (S p))) g) =
  Some (if o then (KV, Hd, (3 + (S p + S q))%nat, 64 * trv (S p) (I1of Iv p) + 80 - Z.of_N g)
        else (K1, Hd, (2 + (S p + S q))%nat, 16 * trv (S p) (I1of Iv p) + 16 - Z.of_N g)).
Proof.
  intros Hb3 HL HT.
  assert (E1 : vmk (KE, Hd, q, Iv) (6 * lin3e0_fastphi.LpF (S p)) = Some (KE, Hd, S q, I1of Iv p)).
  { unfold vmk, I1of. rewrite sixLz. assert (E0 : (0 <=? lval Hd q Iv) = true) by (apply Z.leb_le; exact HL).
    destruct (bres Iv) as [|[|[|b]]]; try lia; rewrite E0; reflexivity. }
  assert (Hb1 : bres (I1of Iv p) = 2%nat) by (apply bres2, bres_step).
  assert (E2 : vtrain (KE, Hd, q, Iv) (dtsN (S (S p))) = Some (KE, Hd, (S p + S q)%nat, trv (S p) (I1of Iv p))).
  { rewrite dtsN_S. cbn [vtrain]. rewrite E1. rewrite (vtrain_dts KE (or_intror eq_refl) Hd p (S q) _ Hb1).
    rewrite (thr_suff p (lval Hd (S q) (I1of Iv p)) HT). reflexivity. }
  pose proof (lval_trv Hd p (S q) _ Hb1) as EL.
  assert (E16 : 16 ^ Z.of_nat (S p) = 4 ^ Z.of_nat (S p) * 4 ^ Z.of_nat (S p)).
  { change 16 with (4 * 4). rewrite Z.pow_mul_l. reflexivity. }
  assert (Ha : 1 <= 4 ^ Z.of_nat (S p)) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S p)) ltac:(lia) ltac:(lia)); lia).
  assert (HLe : 0 <= lval Hd (S p + S q) (trv (S p) (I1of Iv p))).
  { rewrite E16 in EL. revert EL HT Ha. generalize (4 ^ Z.of_nat (S p)), (lval Hd (S q) (I1of Iv p)),
      (lval Hd (S p + S q) (trv (S p) (I1of Iv p))). clear. intros a L1 L2 EL HT Ha. nia. }
  assert (E3 : (0 <=? lval Hd (S p + S q) (trv (S p) (I1of Iv p))) = true) by (apply Z.leb_le; exact HLe).
  destruct o; cbn [vobj]; rewrite E2; unfold vend; rewrite (bres_trv p (I1of Iv p)), E3; reflexivity.
Qed.
End lin3e116_abs.

Module lin3e208_marker.
Import lin3e82_word lin3e51_sweepv lin3e93_sweep lin3e17_val lin3e116_abs.
Definition shift0 (I:Z) := I + (if Nat.even (bres I) then 0 else 6).
Lemma all_first q I p :
  12 * Z.of_nat q + 6 <= I -> I + 11 <= p4 (S q) ->
  48 * Z.of_nat q + 40 <= 2 * 4 ^ Z.of_nat (S (S p)) - 2 ->
  vmk (K1,[0%nat],q,I) (6 * lin3e0_fastphi.LpF (S p)) =
   Some (K1,[0%nat],S q,I1of (shift0 I) p).
Proof.
 intros A B C. unfold vmk,lval,shift0,I1of. cbn [hv]. rewrite sixLz.
 destruct (bres_spec I) as (d & D & H).
 destruct (bres I) as [|[|[|[|t]]]]; [| | | |lia];
 cbn [Nat.even];
 repeat match goal with |- context[(?a <=? ?b)%Z] => rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end;
 cbn [andb]; f_equal; f_equal; lia.
Qed.
Theorem all_train q Iv p (g:N) :
  12 * Z.of_nat q + 6 <= Iv -> Iv + 11 <= p4 (S q) ->
  48 * Z.of_nat q + 40 <= 2 * 4 ^ Z.of_nat (S (S p)) - 2 ->
  8 * 4 ^ Z.of_nat (S p) + 15 * (Z.of_nat (S p + S q) + 8) <= 15 * lval [0%nat] (S q) (I1of (shift0 Iv) p) ->
  32 * Z.of_nat (S p + S q) + 72 <= Z.of_N g ->
  vobj (K1,[0%nat],q,Iv) (OT (dtsN (S (S p))) g) =
   Some (KV,[0%nat],(3 + (S p + S q))%nat,64 * trv (S p) (I1of (shift0 Iv) p) + 152 - Z.of_N g).
Proof.
  intros A B C HT Hg. cbn [vobj]. rewrite dtsN_S. cbn [vtrain]. rewrite (all_first q Iv p A B C).
  set (Hd := [0%nat]) in *. set (I := shift0 Iv) in *.
  assert (Hb1 : bres (I1of I p) = 2%nat) by (apply bres2, bres_step).
  rewrite (vtrain_dts K1 (or_introl eq_refl) Hd p (S q) _ Hb1).
  assert (Hp : 0 <= Z.of_nat (S p + S q)) by lia.
  rewrite (thr_suff p (lval Hd (S q) (I1of I p)) ltac:(lia)).
  pose proof (lval_trv Hd p (S q) _ Hb1) as EL.
  assert (Ha : 1 <= 4 ^ Z.of_nat (S p)) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S p)) ltac:(lia) ltac:(lia)); lia).
  assert (E16 : 16 ^ Z.of_nat (S p) = 4 ^ Z.of_nat (S p) * 4 ^ Z.of_nat (S p)).
  { change 16 with (4 * 4). rewrite Z.pow_mul_l. reflexivity. }
  assert (HLe : Z.of_nat (S p + S q) + 8 <= lval Hd (S p + S q) (trv (S p) (I1of I p))).
  { rewrite E16 in EL. revert EL HT Ha Hp. generalize (4 ^ Z.of_nat (S p)), (lval Hd (S q) (I1of I p)),
      (lval Hd (S p + S q) (trv (S p) (I1of I p))), (Z.of_nat (S p + S q)). clear. intros a L1 L2 n EL HT Ha Hp. nia. }
  unfold vend. rewrite (bres_trv p (I1of I p)). cbn [Nat.even].
  assert (E1 : (Z.of_nat (S p + S q) + 4 * Z.of_nat 2 <=? lval Hd (S p + S q) (trv (S p) (I1of I p))) = true)
    by (apply Z.leb_le; change (Z.of_nat 2) with 2; lia).
  assert (E2 : (32 * Z.of_nat (S p + S q) + 72 <=? Z.of_N g) = true) by (apply Z.leb_le; exact Hg).
  rewrite E1, E2. reflexivity.
Qed.
End lin3e208_marker.
