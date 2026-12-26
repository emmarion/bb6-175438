From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c5_res lin3d18_reent.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma RA_t1 H v x s : Forall (fun d => d <= 1) H -> In pBp v ->
  roundT (enc (Jb H v x s)) t1 = Some (enc (addLast (cr v) (2 :: H) ++ dg (r1 v) ++ [x] ++ dg s ++ [0]), t1, 0).
Proof. intros HH Hb. exact (proj2 (roundT_t1_tE _ _ _ _ (RA H v x s HH Hb))). Qed.
Lemma RB1_t1 H v x s : Forall (fun d => d <= 1) H -> ~ In pBp v -> x <= 1 ->
  exists c, roundT (enc (Jb H v x s)) t1 =
    Some (enc (addLast (snd (fst (rndc false v))) (2 :: H) ++ dg (fst (fst (rndc false v))) ++
               [x + (if cr s then 1 else 0)] ++ dg (r1 s) ++ [0]), t1, c).
Proof.
  intros HH Hb Hx. destruct (RB1 H v x s HH Hb Hx) as [c Hc]. exists c. exact (proj2 (roundT_t1_tE _ _ _ _ Hc)).
Qed.
Lemma Fsnoc L b : Forall (fun d => d <= 1) L -> b <= 1 -> Forall (fun d => d <= 1) (L ++ [b]).
Proof. intros HL Hb. apply Forall_app. split; [exact HL | constructor; [exact Hb | constructor]]. Qed.
Lemma Jb_tail L b1 v x : 2 :: L ++ b1 :: dg v ++ [x; 0] = Jb (L ++ [b1]) v x [].
Proof. unfold Jb. cbn [dg app]. rewrite <- app_assoc. reflexivity. Qed.
Lemma addLast_snoc2 c L b : addLast c (2 :: L ++ [b]) = 2 :: L ++ [if c then S b else b].
Proof. change (2 :: L ++ [b]) with ((2 :: L) ++ [b]). rewrite addLast_snoc. reflexivity. Qed.
Lemma iterC_one X T Y T' c : roundT X T = Some (Y, T', c) -> iterC 1 X T = Some (Y, T', c).
Proof. intro H. cbn [iterC]. rewrite H. cbn. rewrite Nat.add_0_r. reflexivity. Qed.
Lemma iterC_two X T Y T' c Z T'' c' : roundT X T = Some (Y, T', c) -> roundT Y T' = Some (Z, T'', c') ->
  iterC 2 X T = Some (Z, T'', c + c').
Proof. intros H1 H2. cbn [iterC]. rewrite H1, H2. cbn. rewrite Nat.add_0_r. reflexivity. Qed.
Ltac nob := let H := fresh in intro H; cbn [In] in H; repeat (destruct H as [H|H]; [discriminate H|]); exact H.
Lemma shape_b L b1 c1 b2 : Forall (fun d => d <= 1) L -> b1 <= 1 -> c1 <= 1 -> b2 <= 1 ->
  roundT (enc (2 :: L ++ [b1; c1; b2; 1; 2; 0; 0])) t1 = Some (enc (2 :: L ++ [b1; c1; b2; 0; 0; 0; 0]), t1, 0).
Proof.
  intros HL Hb1 Hc1 Hb2. pose proof (Fsnoc L b1 HL Hb1) as HH.
  destruct c1 as [|[|]], b2 as [|[|]]; try lia;
  match goal with |- roundT (enc (2 :: L ++ [b1; ?c; ?b; 1; 2; 0; 0])) _ = _ =>
    let q := constr:(mkp c b) in
    change (2 :: L ++ [b1; c; b; 1; 2; 0; 0]) with (2 :: L ++ b1 :: dg [q; pBp] ++ [0; 0]) end;
  rewrite Jb_tail; rewrite RA_t1 by (exact HH || (cbn; tauto));
  cbn [cr r1 rnd rndc fst snd mkp]; rewrite addLast_false; unfold Jb; cbn [dg pdig app];
  rewrite <- !app_assoc; reflexivity.
Qed.
Lemma shape_d0 L b1 c1 : Forall (fun d => d <= 1) L -> b1 <= 1 -> c1 <= 1 ->
  exists u, roundT (enc (2 :: L ++ [b1; c1; 0; 0; 2; 0; 0])) t1 = Some (enc (2 :: L ++ [b1; c1; 1; 1; 0; 1; 0]), t1, u).
Proof.
  intros HL Hb1 Hc1. pose proof (Fsnoc L b1 HL Hb1) as HH.
  destruct c1 as [|[|]]; try lia;
  match goal with |- exists _, roundT (enc (2 :: L ++ [b1; ?c; 0; 0; 2; 0; 0])) _ = _ =>
    let q := constr:(mkp c 0) in
    change (2 :: L ++ [b1; c; 0; 0; 2; 0; 0]) with (2 :: L ++ b1 :: dg [q; pDp] ++ [0; 0]) end;
  rewrite Jb_tail;
  match goal with |- context [Jb _ ?v _ _] =>
    destruct (RB1_t1 (L ++ [b1]) v 0 [] HH ltac:(nob) ltac:(lia)) as [u Hu] end;
  exists u; rewrite Hu; cbn [cr r1 rnd rndc fst snd mkp pinc pre cy]; rewrite addLast_false; unfold Jb;
  cbn [dg pdig app Nat.add]; rewrite <- !app_assoc; reflexivity.
Qed.
Lemma some_enc X Y (T : tailT) (c : nat) : X = Y -> Some (enc X, T, c) = Some (enc Y, T, c).
Proof. intros ->. reflexivity. Qed.
Lemma shape_d11 L b1 : Forall (fun d => d <= 1) L -> b1 <= 1 ->
  exists u, iterC 2 (enc (2 :: L ++ [b1; 1; 1; 0; 2; 0; 0])) t1 = Some (enc (2 :: L ++ [b1; 0; 0; 1; 0; 1; 0]), t1, u).
Proof.
  intros HL Hb1. pose proof (Fsnoc L b1 HL Hb1) as HH.
  change (2 :: L ++ [b1; 1; 1; 0; 2; 0; 0]) with (2 :: L ++ b1 :: dg [pB; pDp] ++ [0; 0]). rewrite Jb_tail.
  destruct (RB1_t1 (L ++ [b1]) [pB; pDp] 0 [] HH ltac:(nob) ltac:(lia)) as [u Hu].
  assert (H1 : roundT (enc (Jb (L ++ [b1]) [pB; pDp] 0 [])) t1 = Some (enc (Jb (L ++ [b1]) [pBp; pA] 1 []), t1, u))
    by (rewrite Hu; apply some_enc; reflexivity).
  pose proof (RA_t1 (L ++ [b1]) [pBp; pA] 1 [] HH ltac:(cbn; tauto)) as H2.
  exists (u + 0). rewrite (iterC_two _ _ _ _ _ _ _ _ H1 H2). apply some_enc.
  cbn [cr r1 rnd rndc fst snd addLast dg pdig app]. rewrite <- !app_assoc. reflexivity.
Qed.
Lemma shape_d10 L : Forall (fun d => d <= 1) L ->
  exists u, iterC 2 (enc (2 :: L ++ [0; 0; 1; 0; 2; 0; 0])) t1 = Some (enc (2 :: L ++ [1; 1; 0; 1; 0; 2; 0]), t1, u).
Proof.
  intros HL. pose proof (Fsnoc L 0 HL ltac:(lia)) as HH.
  change (2 :: L ++ [0; 0; 1; 0; 2; 0; 0]) with (2 :: L ++ 0 :: dg [pD; pDp] ++ [0; 0]). rewrite Jb_tail.
  destruct (RB1_t1 (L ++ [0]) [pD; pDp] 0 [] HH ltac:(nob) ltac:(lia)) as [u Hu].
  assert (H1 : roundT (enc (Jb (L ++ [0]) [pD; pDp] 0 [])) t1 = Some (enc (Jb (L ++ [0]) [pDp; pA] 1 []), t1, u))
    by (rewrite Hu; apply some_enc; reflexivity).
  destruct (RB1_t1 (L ++ [0]) [pDp; pA] 1 [] HH ltac:(nob) ltac:(lia)) as [u2 H2].
  exists (u + u2). rewrite (iterC_two _ _ _ _ _ _ _ _ H1 H2). apply some_enc.
  cbn [cr r1 rnd rndc fst snd pinc pre cy Nat.add]. rewrite addLast_snoc2. cbn [dg pdig app].
  rewrite <- !app_assoc. reflexivity.
Qed.
Fixpoint Vpre (u : list ps) (k : nat) : Z :=
  match u with [] => 0%Z | x :: u' => (baseZ (Z.of_nat (Lp (length u' + k))) x + Vpre u' k)%Z end.
Lemma Vz_app u t : Vz (u ++ t) = (Vpre u (length t) + Vz t)%Z.
Proof.
  induction u as [|x u IH]; [cbn; lia|]. cbn [app Vz Vpre]. rewrite length_app, IH. lia.
Qed.
Theorem Vz_app_same u t t' : length t = length t' -> (Vz (u ++ t) - Vz (u ++ t') = Vz t - Vz t')%Z.
Proof. intro H. rewrite !Vz_app, H. lia. Qed.
Lemma blk_tail2 : forall P r, 2 <= P -> r < Lp P -> exists w0 r', r' < Lp 2 /\ blk P r = w0 ++ blk 2 r'.
Proof.
  induction P as [|P IH]; intros r HP Hr; [lia|].
  destruct (Nat.eq_dec P 1) as [->|HP1].
  - exists (@nil ps), r. split; [exact Hr | reflexivity].
  - assert (Hl := Lp_pos P). cbn [Lp] in Hr.
    assert (Hsplit : exists x r1, r1 < Lp P /\ blk (S P) r = x :: blk P r1).
    { destruct (Nat.eqb_spec r 0) as [->|H0]; [exists pDp, (Lp P - 1); split; [lia | apply blkS_0]|].
      destruct (Nat.leb_spec r (Lp P)); [exists pD, (r - 1); split; [lia | apply blkS_D; lia]|].
      destruct (Nat.leb_spec r (2 * Lp P)); [exists pC, (r - Lp P - 1); split; [lia | apply blkS_C; lia]|].
      destruct (Nat.eqb_spec r (2 * Lp P + 1)); [exists pBp, (Lp P - 1); split; [lia | apply blkS_b; lia]|].
      destruct (Nat.leb_spec r (3 * Lp P + 1)); [exists pB, (r - 2 * Lp P - 2); split; [lia | apply blkS_B; lia]|].
      exists pA, (r - 3 * Lp P - 2). split; [lia | apply blkS_A; lia]. }
    destruct Hsplit as (x & r1 & Hr1 & ->).
    destruct (IH r1 ltac:(lia) Hr1) as (w0 & r' & Hr' & E). exists (x :: w0), r'. split; [exact Hr'|].
    rewrite E. reflexivity.
Qed.
Lemma blk2_notAB r : r < Lp 2 -> blk 2 r <> [pA; pB].
Proof.
  intro Hr. cbn [Lp] in Hr.
  do 21 (destruct r as [|r]; [cbn; discriminate|]). lia.
Qed.
Theorem blk_notAB P r w0 : 2 <= P -> r < Lp P -> blk P r <> w0 ++ [pA; pB].
Proof.
  intros HP Hr E. destruct (blk_tail2 P r HP Hr) as (w1 & r' & Hr' & E').
  rewrite E' in E. pose proof (blk_len 2 r') as HL.
  destruct (blk 2 r') as [|p1 [|p2 [|]]] eqn:Eb; cbn in HL; try lia.
  change [pA; pB] with ([pA] ++ [pB]) in E. change [p1; p2] with ([p1] ++ [p2]) in E.
  rewrite !app_assoc in E. apply app_inj_tail in E as [E Hb]. apply app_inj_tail in E as [_ Ha]. subst.
  exact (blk2_notAB r' Hr' Eb).
Qed.
Definition t3of (b1 c1 b2 c2 : nat) : list ps :=
  if c2 =? 2 then [mkp b1 c1; mkp b2 0; pC]
  else if b2 =? 0 then [mkp b1 c1; pB; pD]
  else if c1 =? 1 then [mkp b1 0; pD; pD]
  else [pB; pD; pDp].
Theorem phase_C1 L b1 c1 b2 c2 : Forall (fun d => d <= 1) L -> b1 <= 1 -> c1 <= 1 -> b2 <= 1 -> 1 <= c2 <= 2 ->
  ~ (b1 = 1 /\ c1 = 0 /\ b2 = 1 /\ c2 = 1) ->
  exists N u, N <= 2 /\
    iterC N (enc (2 :: L ++ [b1; c1; b2; c2 - 1; 2; 0; 0])) t1 = Some (enc (2 :: L ++ dg (t3of b1 c1 b2 c2) ++ [0]), t1, u) /\
    (Vz (t3of b1 c1 b2 c2) >= Vz [mkp b1 c1; mkp b2 c2; pC] + 9)%Z.
Proof.
  intros HL Hb1 Hc1 Hb2 Hc2 Hn.
  destruct b1 as [|[|]], c1 as [|[|]], b2 as [|[|]], c2 as [|[|[|]]]; try lia;
  unfold t3of; cbn [Nat.eqb mkp Nat.sub];
  first
  [
    exists 1, 0; split; [lia|]; split; [apply iterC_one; rewrite shape_b by (assumption || lia); cbn [dg pdig app];
      repeat rewrite <- app_assoc; reflexivity | cbn; lia]
  |
    match goal with |- context [2 :: L ++ [?b; ?c; 0; 0; 2; 0; 0]] =>
      destruct (shape_d0 L b c HL ltac:(lia) ltac:(lia)) as [u Hu] end;
    exists 1, u; split; [lia|]; split; [apply iterC_one; rewrite Hu; cbn [dg pdig app]; repeat rewrite <- app_assoc; reflexivity | cbn; lia]
  |
    match goal with |- context [2 :: L ++ [?b; 1; 1; 0; 2; 0; 0]] =>
      destruct (shape_d11 L b HL ltac:(lia)) as [u Hu] end;
    exists 2, u; split; [lia|]; split; [rewrite Hu; cbn [dg pdig app]; repeat rewrite <- app_assoc; reflexivity | cbn; lia]
  |
    destruct (shape_d10 L HL) as [u Hu];
    exists 2, u; split; [lia|]; split; [rewrite Hu; cbn [dg pdig app]; repeat rewrite <- app_assoc; reflexivity | cbn; lia]
  | exfalso; apply Hn; repeat split; reflexivity ].
Qed.
Lemma t3of_len b1 c1 b2 c2 : length (t3of b1 c1 b2 c2) = 3.
Proof. unfold t3of. destruct (c2 =? 2), (b2 =? 0), (c1 =? 1); reflexivity. Qed.
