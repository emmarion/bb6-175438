From L3 Require Import lin3e8_arith lin3e18_geo.
From Coq Require Import List ZArith Lia.
Import ListNotations.
Local Open Scope Z_scope.
Definition vL (lam kap r : Z) : Z := (lam - 1) * r + kap.
Definition muL (lam : Z) : Z := 4 * lam - 3.
Fixpoint GeoL (lam kap : Z) (rs : list Z) : Prop :=
  match rs with
  | r :: tl => match tl with r2 :: _ => lam * vL lam kap r2 = muL lam * vL lam kap r | [] => True end /\ GeoL lam kap tl
  | [] => True
  end.
Lemma vL_lin lam kap a b : vL lam kap (4 * a - 3 * b) = 4 * vL lam kap a - 3 * vL lam kap b.
Proof. unfold vL. ring. Qed.
Lemma GeoL_firstn lam kap rs : forall k, GeoL lam kap rs -> GeoL lam kap (firstn k rs).
Proof.
  induction rs as [|r rs IH]; intros k H; [destruct k; exact I|]. destruct k as [|k]; [exact I|].
  cbn [firstn]. cbn [GeoL] in H. destruct H as [H1 H2]. specialize (IH k H2).
  destruct rs as [|r2 rs]; [destruct k; cbn; auto|]. destruct k as [|k]; [cbn; auto|].
  cbn [firstn] in *. cbn [GeoL]. split; [exact H1|exact IH].
Qed.
Lemma GeoL_removelast lam kap rs : GeoL lam kap rs -> GeoL lam kap (removelast rs).
Proof.
  induction rs as [|r rs IH]; intro H; [exact I|]. destruct rs as [|r2 rs]; [exact I|].
  change (removelast (r :: r2 :: rs)) with (r :: removelast (r2 :: rs)).
  destruct H as [H1 H2]. specialize (IH H2). destruct rs as [|r3 rs]; [cbn; auto|].
  change (removelast (r2 :: r3 :: rs)) with (r2 :: removelast (r3 :: rs)) in *.
  split; [exact H1|exact IH].
Qed.
Theorem geoL_next lam kap K rs : forall r', GeoL lam kap rs ->
  match rs with [] => True | r :: _ => vL lam kap r' = lam * vL lam kap r end ->
  GeoL lam kap (trR K r' (map (gOut K) rs)) /\
  Forall2 (fun a b => vL lam kap b = lam * vL lam kap a) rs (removelast (trR K r' (map (gOut K) rs))) /\
  match rev rs with [] => True | rl :: _ => vL lam kap (rAt K r' (map (gOut K) rs)) = muL lam * vL lam kap rl end.
Proof.
  induction rs as [|r rs IH]; intros r' HG H0.
  - cbn. repeat split. constructor.
  - cbn [map trR rAt]. set (r2 := gOut K r + 4 * r' - K).
    assert (E2 : vL lam kap r2 = muL lam * vL lam kap r).
    { replace r2 with (4 * r' - 3 * r) by (unfold r2, gOut; ring). rewrite vL_lin, H0. unfold muL. ring. }
    cbn [GeoL] in HG. destruct HG as [HG1 HG2].
    assert (H0' : match rs with [] => True | x :: _ => vL lam kap r2 = lam * vL lam kap x end).
    { destruct rs as [|x rs]; [exact I|]. rewrite E2, HG1. reflexivity. }
    destruct (IH r2 HG2 H0') as (I1 & I2 & I3).
    destruct (trR_hd K (map (gOut K) rs) r2) as [tl Etl].
    split; [|split].
    + rewrite Etl. change (lam * vL lam kap r2 = muL lam * vL lam kap r' /\ GeoL lam kap (r2 :: tl)).
      split; [rewrite E2, H0; ring|]. rewrite <- Etl. exact I1.
    + rewrite Etl. change (removelast (r' :: r2 :: tl)) with (r' :: removelast (r2 :: tl)). rewrite <- Etl.
      constructor; [exact H0|exact I2].
    + cbn [rev]. destruct (rev rs) as [|rl l] eqn:Er.
      * assert (rs = []) by (apply (f_equal (@rev Z)) in Er; rewrite rev_involutive in Er; exact Er). subst rs.
        cbn. exact E2.
      * cbn [app]. exact I3.
Qed.
Section Lam.
Variable lam : Z.
Hypothesis Hlam : 2 <= lam.
Let mu := muL lam.
Lemma mu_ge : lam <= mu. Proof. unfold mu, muL. lia. Qed.
Lemma vL_mono kap a b : vL lam kap a <= vL lam kap b -> a <= b.
Proof. unfold vL. intro H. assert ((lam - 1) * a <= (lam - 1) * b) by lia. apply Z.mul_le_mono_pos_l in H0; lia. Qed.
Lemma vL_mono' kap a b : a <= b -> vL lam kap a <= vL lam kap b.
Proof. unfold vL. intro H. assert ((lam - 1) * a <= (lam - 1) * b) by (apply Z.mul_le_mono_nonneg_l; lia). lia. Qed.
Lemma vL_aff kap r r' : r' = lam * r + kap <-> vL lam kap r' = lam * vL lam kap r.
Proof.
  unfold vL. split; intro H; [subst r'; ring|].
  assert (E : (lam - 1) * r' = (lam - 1) * (lam * r + kap)) by (rewrite Z.mul_add_distr_l; lia).
  apply Z.mul_reg_l in E; lia.
Qed.
Lemma geo_stepL kap x y : lam * vL lam kap y = mu * vL lam kap x -> 0 <= vL lam kap x -> vL lam kap x <= vL lam kap y.
Proof.
  intros E H0. pose proof mu_ge as Hm.
  assert (lam * vL lam kap x <= lam * vL lam kap y) by (rewrite E; apply Z.mul_le_mono_nonneg_r; lia).
  apply Z.mul_le_mono_pos_l in H; lia.
Qed.
Lemma geoL_lo kap rs : forall r, GeoL lam kap (r :: rs) -> 0 <= vL lam kap r -> Forall (fun x => r <= x) (r :: rs).
Proof.
  induction rs as [|r2 rs IH]; intros r HG H0; [constructor; [lia|constructor]|].
  cbn [GeoL] in HG. destruct HG as [H1 H2].
  pose proof (geo_stepL kap r r2 H1 H0) as H3.
  constructor; [lia|]. specialize (IH r2 H2 ltac:(lia)).
  pose proof (vL_mono kap r r2 H3) as H4.
  eapply Forall_impl; [|exact IH]. intros x Hx. cbv beta in Hx. lia.
Qed.
Lemma geoL_cap kap rs : forall r M, GeoL lam kap (r :: rs) -> 0 <= vL lam kap r ->
  mu ^ Z.of_nat (length rs) * vL lam kap r <= lam ^ Z.of_nat (length rs) * M ->
  Forall (fun x => vL lam kap x <= M) (r :: rs).
Proof.
  induction rs as [|r2 rs IH]; intros r M HG H0 Hc.
  - cbn [length] in Hc. change (Z.of_nat 0) with 0 in Hc. rewrite !Z.pow_0_r in Hc. constructor; [lia|constructor].
  - cbn [GeoL] in HG. destruct HG as [H1 H2].
    cbn [length] in Hc. rewrite Nat2Z.inj_succ, !Z.pow_succ_r in Hc by lia.
    assert (Hp : 0 < lam ^ Z.of_nat (length rs)) by (apply Z.pow_pos_nonneg; lia).
    pose proof (geo_stepL kap r r2 H1 H0) as H3.
    set (a := mu ^ Z.of_nat (length rs)) in *. set (b := lam ^ Z.of_nat (length rs)) in *.
    assert (Hc2 : a * vL lam kap r2 <= b * M).
    { assert (lam * (a * vL lam kap r2) <= lam * (b * M)); [|apply Z.mul_le_mono_pos_l in H; lia].
      replace (lam * (a * vL lam kap r2)) with (a * (lam * vL lam kap r2)) by ring. rewrite H1.
      replace (a * (muL lam * vL lam kap r)) with (mu * a * vL lam kap r) by (unfold mu; ring).
      replace (lam * (b * M)) with (lam * b * M) by ring. exact Hc. }
    specialize (IH r2 M H2 ltac:(lia) Hc2).
    constructor; [|exact IH]. apply Forall_inv in IH. cbv beta in IH. lia.
Qed.
Theorem geoL_range kap r rs lo M : GeoL lam kap (r :: rs) -> 0 <= vL lam kap r -> lo <= r ->
  mu ^ Z.of_nat (length rs) * vL lam kap r <= lam ^ Z.of_nat (length rs) * vL lam kap M ->
  Forall (fun x => lo <= x <= M /\ 0 <= vL lam kap x) (r :: rs).
Proof.
  intros HG H0 Hlo Hc. pose proof (geoL_lo kap rs r HG H0) as A. pose proof (geoL_cap kap rs r _ HG H0 Hc) as B.
  revert A B. generalize (r :: rs). intros l A B. induction l as [|x l IH]; [constructor|].
  constructor; [|apply IH; [exact (Forall_inv_tail A)|exact (Forall_inv_tail B)]].
  apply Forall_inv in A, B. cbv beta in A, B. split; [split; [lia|apply (vL_mono kap); exact B]|].
  pose proof (vL_mono' kap r x A). lia.
Qed.
Theorem geoL_nth kap rs : forall r j, GeoL lam kap (r :: rs) -> (j <= length rs)%nat ->
  lam ^ Z.of_nat j * vL lam kap (nth j (r :: rs) 0) = mu ^ Z.of_nat j * vL lam kap r.
Proof.
  induction rs as [|r2 rs IH]; intros r j HG Hj.
  - cbn [length] in Hj. assert (j = 0%nat) by lia. subst j. cbn [nth]. change (Z.of_nat 0) with 0.
    rewrite !Z.pow_0_r. lia.
  - destruct j as [|j]; [cbn [nth]; change (Z.of_nat 0) with 0; rewrite !Z.pow_0_r; lia|].
    cbn [GeoL] in HG. destruct HG as [H1 H2]. cbn [length] in Hj.
    specialize (IH r2 j H2 ltac:(lia)).
    change (nth (S j) (r :: r2 :: rs) 0) with (nth j (r2 :: rs) 0).
    rewrite Nat2Z.inj_succ, !Z.pow_succ_r by lia.
    replace (lam * lam ^ Z.of_nat j * vL lam kap (nth j (r2 :: rs) 0))
      with (lam * (lam ^ Z.of_nat j * vL lam kap (nth j (r2 :: rs) 0))) by ring.
    rewrite IH. replace (lam * (mu ^ Z.of_nat j * vL lam kap r2)) with (mu ^ Z.of_nat j * (lam * vL lam kap r2)) by ring.
    rewrite H1. unfold mu. ring.
Qed.
Definition capL (C V : Z) (j : nat) : Prop := mu ^ Z.of_nat j * V <= lam ^ Z.of_nat j * C.
Theorem capL_exact kap r rs M j : GeoL lam kap (r :: rs) -> (j <= length rs)%nat ->
  (nth j (r :: rs) 0 <= M <-> capL (vL lam kap M) (vL lam kap r) j).
Proof.
  intros HG Hj. pose proof (geoL_nth kap rs r j HG Hj) as E. unfold capL. rewrite <- E.
  assert (Hp : 0 < lam ^ Z.of_nat j) by (apply Z.pow_pos_nonneg; lia).
  set (x := nth j (r :: rs) 0) in *. split; intro H.
  - apply Z.mul_le_mono_nonneg_l; [lia|]. apply vL_mono'. exact H.
  - apply Z.mul_le_mono_pos_l in H; [|lia]. apply (vL_mono kap). exact H.
Qed.
Lemma capL_mono C V j : 0 <= V -> capL C V (S j) -> capL C V j.
Proof.
  unfold capL. intros HV H. rewrite Nat2Z.inj_succ, !Z.pow_succ_r in H by lia. pose proof mu_ge as Hm.
  assert (Hq : 0 < mu ^ Z.of_nat j) by (apply Z.pow_pos_nonneg; lia).
  set (a := mu ^ Z.of_nat j * V) in *. set (b := lam ^ Z.of_nat j * C) in *.
  assert (Ha : 0 <= a) by (unfold a; apply Z.mul_nonneg_nonneg; lia).
  replace (mu * mu ^ Z.of_nat j * V) with (mu * a) in H by (unfold a; ring).
  replace (lam * lam ^ Z.of_nat j * C) with (lam * b) in H by (unfold b; ring).
  assert (lam * a <= lam * b) by (assert (lam * a <= mu * a) by (apply Z.mul_le_mono_nonneg_r; lia); lia).
  apply Z.mul_le_mono_pos_l in H0; lia.
Qed.
Variable a : nat.
Hypothesis Hdn : mu ^ Z.of_nat a <= lam ^ Z.of_nat (S a).
Hypothesis Hup : lam ^ Z.of_nat (S (S a)) <= mu ^ Z.of_nat (S a).
Theorem capL_dn C V j : 0 <= C -> capL C (lam * V) j -> capL C V (j + a).
Proof.
  unfold capL. intros HC H. rewrite !pw_split.
  assert (Hp : 0 < lam ^ Z.of_nat j) by (apply Z.pow_pos_nonneg; lia).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hdn by lia.
  set (x := mu ^ Z.of_nat j * V) in *. set (y := lam ^ Z.of_nat j * C) in *.
  set (ma := mu ^ Z.of_nat a) in *. set (la := lam ^ Z.of_nat a) in *.
  assert (Hy : 0 <= y) by (unfold y; apply Z.mul_nonneg_nonneg; lia).
  assert (Hma : 0 <= ma) by (unfold ma; apply Z.pow_nonneg; pose proof mu_ge; lia).
  replace (mu ^ Z.of_nat j * (lam * V)) with (lam * x) in H by (unfold x; ring).
  replace (mu ^ Z.of_nat j * ma * V) with (ma * x) by (unfold x; ring).
  replace (lam ^ Z.of_nat j * la * C) with (la * y) by (unfold y; ring).
  assert (E : lam * (ma * x) <= lam * (la * y)).
  { replace (lam * (ma * x)) with (ma * (lam * x)) by ring.
    apply Z.le_trans with (ma * y); [apply Z.mul_le_mono_nonneg_l; assumption|].
    replace (lam * (la * y)) with (lam * la * y) by ring. apply Z.mul_le_mono_nonneg_r; assumption. }
  apply Z.mul_le_mono_pos_l in E; lia.
Qed.
End Lam.
Definition lamNext (lam : Z) : Z := (lam * muL lam) ^ 2.
Definition lam2 : Z := 68317413376.
Lemma lamNext_ge lam : 2 <= lam -> 2 <= lamNext lam.
Proof. intro H. unfold lamNext, muL. nia. Qed.
Lemma exp_lam2 : muL lam2 ^ Z.of_nat 17 <= lam2 ^ Z.of_nat 18 /\ lam2 ^ Z.of_nat 19 <= muL lam2 ^ Z.of_nat 18.
Proof. split; vm_compute; discriminate. Qed.
