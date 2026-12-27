From L3 Require Import lin3e8_arith.
From Coq Require Import List ZArith Lia.
Import ListNotations.
Local Open Scope Z_scope.
Definition vv (cr r : Z) : Z := 255 * r + cr.
Fixpoint Geo (cr : Z) (rs : list Z) : Prop :=
  match rs with
  | r :: tl => match tl with r2 :: _ => 256 * vv cr r2 = 1021 * vv cr r | [] => True end /\ Geo cr tl
  | [] => True
  end.
Lemma trR_hd K Gs r : exists tl, trR K r Gs = r :: tl.
Proof. destruct Gs; cbn [trR]; eexists; reflexivity. Qed.
Lemma Geo_firstn cr rs : forall k, Geo cr rs -> Geo cr (firstn k rs).
Proof.
  induction rs as [|r rs IH]; intros k H; [destruct k; exact I|]. destruct k as [|k]; [exact I|].
  cbn [firstn]. cbn [Geo] in H. destruct H as [H1 H2]. specialize (IH k H2).
  destruct rs as [|r2 rs]; [destruct k; cbn; auto|]. destruct k as [|k]; [cbn; auto|].
  cbn [firstn] in *. cbn [Geo]. split; [exact H1|exact IH].
Qed.
Theorem geo_next K cr rs : forall r', Geo cr rs ->
  match rs with [] => True | r :: _ => vv cr r' = 256 * vv cr r end ->
  Geo cr (trR K r' (map (gOut K) rs)) /\
  Forall2 (fun a b => vv cr b = 256 * vv cr a) rs (removelast (trR K r' (map (gOut K) rs))) /\
  match rev rs with [] => True | rl :: _ => vv cr (rAt K r' (map (gOut K) rs)) = 1021 * vv cr rl end.
Proof.
  induction rs as [|r rs IH]; intros r' HG H0.
  - cbn. repeat split. constructor.
  - cbn [map trR rAt]. set (r2 := gOut K r + 4 * r' - K).
    assert (E2 : vv cr r2 = 1021 * vv cr r) by (unfold r2, gOut, vv in *; lia).
    cbn [Geo] in HG. destruct HG as [HG1 HG2].
    assert (H0' : match rs with [] => True | x :: _ => vv cr r2 = 256 * vv cr x end).
    { destruct rs as [|x rs]; [exact I|]. lia. }
    destruct (IH r2 HG2 H0') as (I1 & I2 & I3).
    destruct (trR_hd K (map (gOut K) rs) r2) as [tl Etl].
    split; [|split].
    + rewrite Etl. change (256 * vv cr r2 = 1021 * vv cr r' /\ Geo cr (r2 :: tl)). split; [lia|]. rewrite <- Etl. exact I1.
    + rewrite Etl. change (removelast (r' :: r2 :: tl)) with (r' :: removelast (r2 :: tl)). rewrite <- Etl.
      constructor; [exact H0|exact I2].
    + cbn [rev]. destruct (rev rs) as [|rl l] eqn:Er.
      * assert (rs = []) by (apply (f_equal (@rev Z)) in Er; rewrite rev_involutive in Er; exact Er). subst rs.
        cbn. exact E2.
      * cbn [app]. exact I3.
Qed.
Lemma Geo_removelast cr rs : Geo cr rs -> Geo cr (removelast rs).
Proof.
  induction rs as [|r rs IH]; intro H; [exact I|]. destruct rs as [|r2 rs]; [exact I|].
  change (removelast (r :: r2 :: rs)) with (r :: removelast (r2 :: rs)).
  destruct H as [H1 H2]. specialize (IH H2). destruct rs as [|r3 rs]; [cbn; auto|].
  change (removelast (r2 :: r3 :: rs)) with (r2 :: removelast (r3 :: rs)) in *.
  split; [exact H1|exact IH].
Qed.
Lemma geo_lo cr rs : forall r, Geo cr (r :: rs) -> 0 <= vv cr r -> Forall (fun x => r <= x) (r :: rs).
Proof.
  induction rs as [|r2 rs IH]; intros r HG H0; [constructor; [lia|constructor]|].
  cbn [Geo] in HG. destruct HG as [H1 H2].
  assert (H3 : vv cr r <= vv cr r2) by lia.
  constructor; [lia|]. specialize (IH r2 H2 ltac:(lia)).
  eapply Forall_impl; [|exact IH]. intros x Hx. cbv beta in Hx. unfold vv in H3. lia.
Qed.
Lemma geo_cap cr rs : forall r M, Geo cr (r :: rs) -> 0 <= vv cr r ->
  1021 ^ Z.of_nat (length rs) * vv cr r <= 256 ^ Z.of_nat (length rs) * M ->
  Forall (fun x => vv cr x <= M) (r :: rs).
Proof.
  induction rs as [|r2 rs IH]; intros r M HG H0 Hc.
  - cbn [length] in Hc. change (Z.of_nat 0) with 0 in Hc. rewrite !Z.pow_0_r in Hc. constructor; [lia|constructor].
  - cbn [Geo] in HG. destruct HG as [H1 H2].
    cbn [length] in Hc. rewrite Nat2Z.inj_succ, !Z.pow_succ_r in Hc by lia.
    assert (Hp : 0 < 256 ^ Z.of_nat (length rs)) by (apply Z.pow_pos_nonneg; lia).
    assert (Hq : 0 < 1021 ^ Z.of_nat (length rs)) by (apply Z.pow_pos_nonneg; lia).
    set (a := 1021 ^ Z.of_nat (length rs)) in *. set (b := 256 ^ Z.of_nat (length rs)) in *.
    assert (Hc2 : a * vv cr r2 <= b * M).
    { assert (256 * (a * vv cr r2) <= 256 * (b * M)); [|lia].
      replace (256 * (a * vv cr r2)) with (a * (256 * vv cr r2)) by ring. rewrite H1.
      replace (a * (1021 * vv cr r)) with (1021 * a * vv cr r) by ring.
      replace (256 * (b * M)) with (256 * b * M) by ring. exact Hc. }
    specialize (IH r2 M H2 ltac:(lia) Hc2).
    constructor; [|exact IH]. apply Forall_inv in IH. cbv beta in IH. lia.
Qed.
Theorem geo_range cr r rs lo M : Geo cr (r :: rs) -> 0 <= vv cr r -> lo <= r ->
  1021 ^ Z.of_nat (length rs) * vv cr r <= 256 ^ Z.of_nat (length rs) * (255 * M + cr) ->
  Forall (fun x => lo <= x <= M /\ 0 <= vv cr x) (r :: rs).
Proof.
  intros HG H0 Hlo Hc. pose proof (geo_lo cr rs r HG H0) as A. pose proof (geo_cap cr rs r _ HG H0 Hc) as B.
  revert A B. generalize (r :: rs). intros l A B. induction l as [|x l IH]; [constructor|].
  constructor; [|apply IH; [exact (Forall_inv_tail A)|exact (Forall_inv_tail B)]].
  apply Forall_inv in A, B. cbv beta in A, B. unfold vv in *. lia.
Qed.
Theorem geo_nth cr rs : forall r j, Geo cr (r :: rs) -> (j <= length rs)%nat ->
  256 ^ Z.of_nat j * vv cr (nth j (r :: rs) 0) = 1021 ^ Z.of_nat j * vv cr r.
Proof.
  induction rs as [|r2 rs IH]; intros r j HG Hj.
  - cbn [length] in Hj. assert (j = 0%nat) by lia. subst j. cbn [nth]. change (Z.of_nat 0) with 0.
    rewrite !Z.pow_0_r. lia.
  - destruct j as [|j]; [cbn [nth]; change (Z.of_nat 0) with 0; rewrite !Z.pow_0_r; lia|].
    cbn [Geo] in HG. destruct HG as [H1 H2]. cbn [length] in Hj.
    specialize (IH r2 j H2 ltac:(lia)).
    change (nth (S j) (r :: r2 :: rs) 0) with (nth j (r2 :: rs) 0).
    rewrite Nat2Z.inj_succ, !Z.pow_succ_r by lia.
    replace (256 * 256 ^ Z.of_nat j * vv cr (nth j (r2 :: rs) 0))
      with (256 * (256 ^ Z.of_nat j * vv cr (nth j (r2 :: rs) 0))) by ring.
    rewrite IH. replace (256 * (1021 ^ Z.of_nat j * vv cr r2)) with (1021 ^ Z.of_nat j * (256 * vv cr r2)) by ring.
    rewrite H1. ring.
Qed.
Lemma pw_split a (j k : nat) : a ^ Z.of_nat (j + k) = a ^ Z.of_nat j * a ^ Z.of_nat k.
Proof. rewrite Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. Qed.
