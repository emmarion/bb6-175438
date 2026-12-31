(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds r_to_t_count s_frame_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3d23_casc.
Import lin3k_phi lin3b1_jump.
Local Open Scope nat_scope.
Definition s0N (P : nat) : N := (2 * LpN P - 2)%N.
Lemma s0N_eq P : s0N P = N.of_nat (2 * Lp P - 2).
Proof. unfold s0N. rewrite LpN_eq. pose proof (Lp_pos P). lia. Qed.

End lin3d23_casc.

Module lin3d18_lock.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d18_frame lin3d18_comp lin3d18_late.
Local Open Scope nat_scope.
Lemma Vreg_jump P n s0 s : s <= s0 -> s0 <= 2 * Lp P -> Vreg P (3 * (s0 - s) + n) s = Vreg P n s0.
Proof.
  intros H1 H2. unfold Vreg. pose proof (odd_cells P t1 s0 H2). pose proof (odd_cells P t1 s ltac:(lia)). lia.
Qed.
Lemma jump_UO P s s' g l n rr : s' <= s -> s <= 2 * Lp P ->
  exists D, Z.of_nat D = (UO P t1 s - UO P t1 s')%Z /\
    cfgR l n (enc (phiO P s)) (tc t1 *> [S0]^^(D + g) *> rr) -[tm]->*
    cfgR l (3 * (s - s') + n) (enc (phiO P s')) (tc t1 *> [S0]^^g *> rr).
Proof.
  intros H1 H2. set (F := FO P t1). assert (HF : famOK F) by (right; reflexivity).
  exists (usedF F s (s - s')). split.
  - pose proof (usedF_eq F s (s - s') HF ltac:(cbn [maxS F]; lia) ltac:(lia)) as E.
    replace (s - (s - s')) with s' in E by lia. unfold F in E. rewrite !cellsF_FO_dsum in E.
    rewrite (UO_formula P t1 s H2), (UO_formula P t1 s' ltac:(lia)). unfold F. lia.
  - pose proof (phi_jump F s (s - s') g l n rr HF ltac:(cbn [maxS F]; lia) ltac:(lia)) as R.
    replace (s - (s - s')) with s' in R by lia. cbn [F phiF fst snd] in R.
    exact R.
Qed.
End lin3d18_lock.

Module lin3d25_comp.
Import lin3t_round lin3k_phi lin3d14_kappa lin3d18_frame lin3d18_comp.
Local Open Scope nat_scope.
Definition Uout (P : nat) : Z := UO P t1 (2 * Lp P - 2).
Lemma Uout_nonneg P : (0 <= Uout P)%Z.
Proof. exact (UO_nonneg P t1 (2 * Lp P - 2) (or_intror eq_refl) ltac:(lia)). Qed.
Definition muZ (P : nat) : Z := Z.of_nat (2 * P + 3).
Definition cA (P : nat) : Z := (delta P - beta P)%Z.
Definition Hblank (P : nat) (e : Z) (g h : nat) : Z :=
  (-4 * e + beta P + gterm g + (2 ^ muZ P - delta P - Uout P) + Z.of_nat h)%Z.
Definition nextm (P : nat) (e : Z) (g : nat) (H : Z) : Z := (4 * e + (H - 2 ^ muZ P) + cA P - gterm g)%Z.
Lemma nextm_Hblank P e g h : nextm P e g (Hblank P e g h) = (Z.of_nat h - Uout P)%Z.
Proof. unfold nextm, Hblank, cA. lia. Qed.
End lin3d25_comp.

(* The four words that stand in a row: a marker between two gaps, and the
   three ends of a train. A dying register leaves Long or Short, which tells
   its tail, and a vertical one leaves Wide. *)
Module lin3d28_dd.
Definition Dd : list Sym := [S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S0;S1;S1].
Definition Db : list Sym := [S1;S1;S1;S1;S1;S1;S0;S1;S1;S1;S1;S1;S1;S1].
Definition Dv : list Sym := [S1;S1;S1;S0;S1;S1;S1;S1;S1;S1].
Inductive word := Mark | Long | Short | Wide.
Definition cells w := match w with Mark => lin3c3_marker.mk6 | Long => Dd | Short => Db | Wide => Dv end.
End lin3d28_dd.

Module lin3d25_train.
Import lin3k_phi lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_comp lin3d25_comp lin3d28_dd.
Local Open Scope nat_scope.
Fixpoint trainR (Hs : list nat) (r : side) : side :=
  match Hs with [] => r | H :: Hs' => mk6 *> [S0]^^H *> trainR Hs' r end.
(* The gaps of the train that a register of size q leaves. *)
Fixpoint dts (q : nat) : list nat := match q with O => [] | S q' => 6 * Lp q' :: dts q' end.
(* What a register of size q leaves when it dies: a marker in front of every
   gap, then the end w and g blanks. The head stops at a tape that has one
   marker less, the first: that is the open train. *)
Definition train (w : word) (q g : nat) (r : side) : side := trainR (dts q) (cells w *> [S0]^^g *> r).
Definition openTrain (w : word) (q g : nat) (r : side) : side := [S0]^^(6 * Lp q) *> train w q g r.
Lemma train_S w q g r : train w (S q) g r = lin3c3_marker.mk6 *> openTrain w q g r.
Proof. reflexivity. Qed.
Lemma open_train w q g r : 1 <= q -> lin3c3_marker.mk6 *> openTrain w (q - 1) g r = train w q g r.
Proof. destruct q as [|q]; [lia|]. intros _. rewrite train_S. replace (S q - 1) with q by lia. reflexivity. Qed.
Lemma train_zeros w q a b r : train w q (a + b) r = train w q a ([S0]^^b *> r).
Proof. unfold train. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
Definition stepm (P : nat) (e : Z) (H : nat) : Z := nextm P e 0 (Z.of_nat H).
Lemma stepm_eq P e H : stepm P e H = (4 * e + (Z.of_nat H - 2 ^ muZ P) + cA P)%Z.
Proof. unfold stepm, nextm. change (gterm 0) with 0%Z. lia. Qed.
Definition TrainOK (P : nat) (e : Z) (H : nat) : Prop :=
  (e <= - Tthr P - Z.of_nat P - 4)%Z /\ Z.even e = true /\ (0 <= stepm P e H + Uout P)%Z.
Definition Kturn (P : nat) : Z := (2 ^ muZ P - delta P)%Z.
End lin3d25_train.

Module lin3e17_val.
Import lin3b1_jump lin3d25_train.
Local Open Scope N_scope.
Fixpoint dtsN (p : nat) : list N := match p with O => [] | S p' => 6 * lin3b1_jump.LpN p' :: dtsN p' end.
Lemma dtsN_length p : length (dtsN p) = p.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [dtsN length]. rewrite IH. reflexivity. Qed.
Lemma dtsN_S q : dtsN (S q) = (6 * LpN q)%N :: dtsN q.
Proof. cbn [dtsN]. reflexivity. Qed.
Lemma dts_dtsN p : map N.to_nat (dtsN p) = dts p.
Proof.
  induction p as [|p IH]; [reflexivity|]. rewrite dtsN_S. cbn [dts map]. rewrite IH, LpN_eq. f_equal. lia.
Qed.
Lemma trainR_S p r : trainR (dts (S p)) r = lin3c3_marker.mk6 *> [S0]^^(N.to_nat (6 * LpN p)) *> trainR (dts p) r.
Proof. rewrite <- !dts_dtsN, dtsN_S. reflexivity. Qed.
End lin3e17_val.

Module lin3d26_debris.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d25_comp.
Local Open Scope nat_scope.
Lemma UO_top p : (UO p t1 (2 * Lp p - 1) = 2 ^ muZ p - delta p)%Z.
Proof. exact (shed_top p t1). Qed.
Theorem shed_len p : 1 <= p ->
  (2 ^ muZ p - delta p - Uout p + Z.of_nat (cellsF (FO (S p) t1) 0) = 12 + Z.of_nat (cellsF (FO p t1) (2 * Lp p - 2)))%Z.
Proof.
  intro Hp. pose proof (Lp_pos p).
  pose proof (odd_balance p t1 (2 * Lp p - 2) ltac:(lia)) as B.
  unfold Uout, muZ. lia.
Qed.
Theorem kap_eq P : 1 <= P -> (Vreg P 2 (2 * Lp P - 2) + Fc P - 3 - 2 ^ muZ P = - cA P)%Z.
Proof.
  intro HP. pose proof (shed_len P HP) as E. unfold Vreg, Fc, cA. fold (Uout P). unfold Uout in *. lia.
Qed.
Lemma shed_base_ls l m : lin3s_shed.shed_base l m = ls l [2; 3 + m].
Proof. unfold lin3s_shed.shed_base. cbn [ls]. cbn [lpow]. reflexivity. Qed.
Fixpoint dstk (Ms : list nat) : list nat := match Ms with [] => [] | m :: Ms' => dstk Ms' ++ [2; 3 + m] end.
Lemma dstk_ge2 Ms : Forall (le 2) (dstk Ms).
Proof.
  induction Ms as [|m Ms IH]; cbn [dstk]; [constructor|].
  apply Forall_app. split; [exact IH|]. constructor; [lia|constructor; [lia|constructor]].
Qed.
End lin3d26_debris.

Module lin3d26_walk.
Import lin3c3_marker lin3d25_train lin3d26_debris lin3s3_ret.
(* Each pair [2; 3+m] returns two triples of ones and a gap of size S m. *)
Lemma returned_train Ms v :
  mk6 *> returned (dstk Ms) v = trainR (map S Ms) (mk6 *> v).
Proof.
  induction Ms as [|m Ms IH]; [reflexivity|].
  cbn [dstk map trainR]. rewrite returned_app, <- IH. reflexivity.
Qed.
Lemma returned_dstk m Ms v :
  returned (dstk (m :: Ms)) v = [S0]^^(S m) *> trainR (map S Ms) (mk6 *> v).
Proof. cbn [dstk]. rewrite returned_app, <- returned_train. reflexivity. Qed.
End lin3d26_walk.

Module lin3d27_death.
Import lin3r_round lin3t_round lin3k_phi lin3d18_frame lin3d25_comp lin3d25_train.
Local Open Scope nat_scope.
Fixpoint Kd (q : nat) : Z := match q with O => 4%Z | S q' => (Kturn q' + Kd q')%Z end.
(* The toll of a size: what a register pays to fall through all its levels. *)
Definition tollL (P : nat) : Z := (Uout P + Kd P)%Z.
Lemma CHr_ls l A K W R : lin3t_round.CHr (ls l A) K W R = lin3t_round.CHr l (K ++ A) W R.
Proof. unfold lin3t_round.CHr. rewrite lin3w_wipe.ls_append. reflexivity. Qed.
Lemma Kturn_nonneg p : (0 <= Kturn p)%Z.
Proof.
  destruct p as [|p]; [vm_compute; discriminate|]. pose proof (lin3d26_debris.UO_top (S p)) as U.
  pose proof (UO_nonneg (S p) t1 (2 * Lp (S p) - 1) (or_intror eq_refl) ltac:(lia)) as N.
  unfold Kturn. rewrite <- U. exact N.
Qed.
Lemma Kd_nonneg q : (0 <= Kd q)%Z.
Proof. induction q as [|q IH]; [cbn; lia|]. cbn [Kd]. pose proof (Kturn_nonneg q). lia. Qed.
Lemma toll_nonneg P : (0 <= tollL P)%Z.
Proof. pose proof (Uout_nonneg P). pose proof (Kd_nonneg P). unfold tollL. lia. Qed.
End lin3d27_death.

Module lin3d31_child.
Import lin3r_round lin3t_round lin3c2_coll lin3d25_train lin3d26_debris lin3d26_walk lin3s3_ret.
Local Open Scope nat_scope.
Definition keyE (g : nat) : c7 := match g with 0 => c7_e0 | 1 => c7_e1 | 2 => c7_e2 | _ => c7_e3 end.
Lemma keyE_g g : g <= 3 -> c7g (keyE g) = g.
Proof. intro H. destruct g as [|[|[|[|g]]]]; try reflexivity. lia. Qed.
Lemma keyE_T g : c7T (keyE g) = tE.
Proof. destruct g as [|[|[|[|g]]]]; reflexivity. Qed.
Lemma frozen_ls' k l0 m s K : parentL l0 m s K <* rev (c7P k) = ls l0 (lin3c9_glue.c7toks k s ++ K ++ [O; 3 + m]).
Proof.
  unfold parentL. rewrite lin3c9_glue.c7P_ls.
  rewrite lin3c9_glue.base_ls, <- !lin3w_wipe.ls_append, app_assoc. reflexivity.
Qed.
Lemma trainR_app A B r : trainR (A ++ B) r = trainR A (trainR B r).
Proof. induction A as [|H A IH]; [reflexivity|]. cbn [app trainR]. rewrite IH. reflexivity. Qed.
Lemma returned_gap m Ms g v :
  returned (dstk (m :: Ms)) ([S0]^^g *> v) = [S0]^^(S m) *> trainR (map S Ms ++ [g]) v.
Proof. rewrite returned_dstk, trainR_app. reflexivity. Qed.
End lin3d31_child.

Module lin3d26_hand.
Import lin3k_phi lin3d14_kappa lin3d16_seeds lin3d25_comp.
Local Open Scope Z_scope.
Definition wk (n : nat) : nat := 50 + 80 * Lp n.
Lemma six_Lp P : 6 * Z.of_nat (Lp P) = 2 ^ muZ P - 2.
Proof. exact (six_Lp_power P). Qed.
Lemma Lp_ge4 p : (4 * p + 1 <= Lp (S p))%nat.
Proof. pose proof (lin3d18_late.Lp_ge p). cbn [Lp]. lia. Qed.
Lemma cA_closed n : cA (pk (S n)) = 414 * Z.of_nat (Lp n) + 122.
Proof.
  pose proof (e_pkn (S n)) as E. cbn [Nat.eqb] in E.
  destruct (pk (S n)) as [|p] eqn:Ep; [unfold pk in Ep; lia|].
  pose proof (cA_eq_cB p) as E2. unfold cA. rewrite E in E2.
  unfold pk in Ep. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul in E2. lia.
Qed.
End lin3d26_hand.
