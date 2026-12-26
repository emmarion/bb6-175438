From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3e0_fastphi lin3e19_head lin3e28_head.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition b2n (b : bool) : N := if b then 1 else 0.
Lemma rndc_cells w : forall cin w' c e, rndc cin w = (w', c, e) ->
  cellsW w' + b2n c + (if e then 0 else 3) = cellsW w + (if e then b2n cin else 0).
Proof.
  induction w as [|x w IH]; intros cin w' c e H.
  - cbn in H. injection H as <- <- <-. cbn. lia.
  - destruct x; cbn [rndc] in H;
      try (destruct (rndc cin w) as [[w2 c2] e2] eqn:E; injection H as <- <- <-; specialize (IH _ _ _ _ E);
           destruct c2, e2; cbn [cellsW ccl pinc pre cy b2n] in *; lia).
Qed.
Lemma rndK_cells k : forall w w' c, rndK k w = Some (w', c) -> N.of_nat c + cellsW w = cellsW w' + 3 * N.of_nat k.
Proof.
  induction k as [|k IH]; intros w w' c H; cbn [rndK] in H.
  - injection H as <- <-. lia.
  - destruct (rnd w) as [[w1 [|]] e] eqn:E; [discriminate|].
    destruct (rndK k w1) as [[w2 c2]|] eqn:E2; [|discriminate]. injection H as <- <-.
    specialize (IH _ _ _ E2). pose proof (rndc_cells w true w1 false e E) as HC.
    destruct e; cbn [b2n] in HC; lia.
Qed.
Lemma rndK_trans a : forall b w w1 c1 w2 c2, rndK a w = Some (w1, c1) -> rndK b w1 = Some (w2, c2) ->
  exists c, rndK (a + b) w = Some (w2, c).
Proof.
  induction a as [|a IH]; intros b w w1 c1 w2 c2 H1 H2; cbn [rndK Nat.add] in *.
  - injection H1 as <- <-. exists c2. exact H2.
  - destruct (rnd w) as [[w' [|]] e]; [discriminate|].
    destruct (rndK a w') as [[w'' c'']|] eqn:E; [|discriminate]. injection H1 as <- <-.
    destruct (IH b w' w'' c'' w2 c2 E H2) as [c Ec]. rewrite Ec. eexists. reflexivity.
Qed.
Lemma rndK_one w w' e : rnd w = (w', false, e) -> exists c, rndK 1 w = Some (w', c).
Proof. intro H. cbn [rndK]. rewrite H. eexists. reflexivity. Qed.
Lemma rnd_app_NF u : NF u -> forall v v' e, rnd v = (v', false, e) -> rnd (u ++ v) = (u ++ v', false, e).
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v v' e H; [exact H|].
  cbn [app]. rewrite rnd_cons by (destruct x; cbn in Hx; congruence). rewrite (IH _ _ _ H). cbn [fst snd].
  destruct x; cbn in Hx; try discriminate; reflexivity.
Qed.
Lemma rnd_blkN Q rho : rho < LpN Q ->
  exists e, rnd (blkN Q rho) = (blkN Q (if rho =? 0 then LpN Q - 1 else rho - 1), rho =? 0, e).
Proof.
  intro H. remember (N.to_nat rho) as r. assert (Er : rho = N.of_nat r) by lia. clear Heqr. subst rho.
  rewrite LpN_eq in H. destruct (rnd_blk Q r ltac:(lia)) as [e E]. exists e. rewrite blkN_eq, E. unfold predw.
  destruct r as [|r].
  - cbn [Nat.eqb N.of_nat N.eqb]. rewrite LpN_eq. replace (N.of_nat (Lp Q) - 1) with (N.of_nat (Lp Q - 1)) by lia.
    rewrite blkN_eq. reflexivity.
  - cbn [Nat.eqb]. destruct (N.eqb_spec (N.of_nat (S r)) 0) as [E0|E0]; [lia|].
    replace (N.of_nat (S r) - 1) with (N.of_nat r) by lia. rewrite blkN_eq.
    replace (S r - 1)%nat with r by lia. reflexivity.
Qed.
Lemma rnd_blkN_pos Q rho : 1 <= rho -> rho < LpN Q -> exists e, rnd (blkN Q rho) = (blkN Q (rho - 1), false, e).
Proof.
  intros H1 H. destruct (rnd_blkN Q rho H) as [e E]. exists e. rewrite E.
  destruct (N.eqb_spec rho 0) as [E0|E0]; [lia | reflexivity].
Qed.
Lemma rndK_blkN Q t : forall rho, N.of_nat t <= rho -> rho < LpN Q ->
  exists c, rndK t (blkN Q rho) = Some (blkN Q (rho - N.of_nat t), c).
Proof.
  induction t as [|t IH]; intros rho Ht Hr.
  - exists O. cbn [rndK]. replace (rho - N.of_nat 0) with rho by lia. reflexivity.
  - destruct (rnd_blkN Q rho Hr) as [e E]. destruct (N.eqb_spec rho 0) as [E0|E0]; [lia|].
    destruct (IH (rho - 1) ltac:(lia) ltac:(lia)) as [c Ec].
    cbn [rndK]. rewrite E, Ec. replace (rho - 1 - N.of_nat t) with (rho - N.of_nat (S t)) by lia. eexists. reflexivity.
Qed.
Lemma LpN_ge k : N.of_nat (S k) <= LpN k.
Proof. induction k as [|k IH]; [cbn; lia|]. rewrite LpN_S. lia. Qed.
Lemma LpN_mono j m : LpN m <= LpN (j + m).
Proof. induction j as [|j IH]; [cbn; lia|]. cbn [Nat.add]. rewrite LpN_S. lia. Qed.
Ltac bcs := repeat match goal with
  | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b); try lia
  | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b); try lia
  end.
Lemma blkN_B P r : r + 1 <= LpN P -> blkN (S P) (2 * LpN P + 2 + r) = pB :: blkN P r.
Proof.
  intro H. pose proof (blkN_x P (2 * LpN P + 2 + r)) as E. cbv zeta in E. rewrite E. bcs.
  f_equal. f_equal. lia.
Qed.
Theorem settle Q v s : v < LpN Q -> s <= 3 * LpN Q + 1 ->
  exists c, rndK (N.to_nat v + (1 + N.to_nat s)) (pA :: blkN Q v) = Some (blkN (S Q) (3 * LpN Q + 1 - s), c).
Proof.
  intros Hv Hs. pose proof (LpN_pos Q) as HL.
  destruct (rndK_blkN Q (N.to_nat v) v ltac:(lia) Hv) as [c1 E1].
  replace (v - N.of_nat (N.to_nat v)) with 0 in E1 by lia.
  pose proof (rndK_app [pA] ltac:(repeat constructor) _ _ _ _ E1) as E1'. cbn [app] in E1'.
  destruct (rnd_blkN Q 0 ltac:(lia)) as [e E]. cbn [N.eqb] in E.
  assert (E2 : rnd (pA :: blkN Q 0) = (blkN (S Q) (3 * LpN Q + 1), false, e)).
  { rewrite rnd_cons by discriminate. rewrite E. cbn [fst snd pre pinc cy].
    replace (3 * LpN Q + 1) with (2 * LpN Q + 2 + (LpN Q - 1)) by lia. rewrite blkN_B by lia. reflexivity. }
  destruct (rndK_one _ _ _ E2) as [c2 E2'].
  destruct (rndK_blkN (S Q) (N.to_nat s) (3 * LpN Q + 1) ltac:(lia) ltac:(rewrite LpN_S; lia)) as [c3 E3].
  replace (N.of_nat (N.to_nat s)) with s in E3 by lia.
  destruct (rndK_trans _ _ _ _ _ _ _ E2' E3) as [c4 E4].
  exact (rndK_trans _ _ _ _ _ _ _ E1' E4).
Qed.
Lemma rndc_travel a : forall Z Z' e, rnd Z = (Z', false, e) ->
  rndc true (repeat pD (S a) ++ pDp :: Z) = (repeat pD a ++ pDp :: pA :: Z', false, e).
Proof.
  induction a as [|a IH]; intros Z Z' e H.
  - cbn [repeat app rndc]. unfold rnd in H. rewrite H. reflexivity.
  - change (repeat pD (S (S a)) ++ pDp :: Z) with (pD :: (repeat pD (S a) ++ pDp :: Z)).
    cbn [rndc]. rewrite (IH _ _ _ H). reflexivity.
Qed.
Lemma rnd_travel a Z Z' e : rnd Z = (Z', false, e) ->
  rnd (pB :: repeat pD (S a) ++ pDp :: Z) = (pB :: repeat pD a ++ pDp :: pA :: Z', false, e).
Proof. intro H. unfold rnd. cbn [rndc]. rewrite (rndc_travel a _ _ _ H). reflexivity. Qed.
Lemma rnd_turn1 Z Z' e : rnd Z = (Z', false, e) -> rnd (pB :: pDp :: Z) = (pBp :: pA :: Z', false, e).
Proof. intro H. unfold rnd in *. cbn [rndc]. rewrite H. reflexivity. Qed.
Lemma rnd_turn2 Y : rnd (pBp :: Y) = (pC :: Y, false, false).
Proof. reflexivity. Qed.
Lemma NF_repA k : NF (repeat pA k).
Proof. induction k; [constructor|]. constructor; [reflexivity|assumption]. Qed.
Lemma rndK_travel a : forall Z Z' c U, NF U -> rndK a Z = Some (Z', c) ->
  exists c', rndK a (pB :: repeat pD a ++ pDp :: U ++ Z) = Some (pB :: pDp :: repeat pA a ++ U ++ Z', c').
Proof.
  induction a as [|a IH]; intros Z Z' c U HU H; cbn [rndK] in H.
  - injection H as <- <-. exists O. reflexivity.
  - destruct (rnd Z) as [[Z1 [|]] e] eqn:E; [discriminate|].
    destruct (rndK a Z1) as [[Z2 c2]|] eqn:E2; [|discriminate]. injection H as <- <-.
    pose proof (rnd_travel a _ _ _ (rnd_app_NF U HU _ _ _ E)) as R.
    destruct (IH Z1 Z2 c2 (pA :: U) ltac:(constructor; [reflexivity | exact HU]) E2) as [c' Ec].
    cbn [rndK]. rewrite R.
    change (pA :: U ++ Z1) with ((pA :: U) ++ Z1). rewrite Ec.
    replace (repeat pA a ++ (pA :: U) ++ Z2) with (repeat pA (S a) ++ U ++ Z2).
    + eexists. reflexivity.
    + change (repeat pA (S a)) with (pA :: repeat pA a). rewrite (repeat_cons a pA), <- app_assoc. reflexivity.
Qed.
Theorem phase3 a t2 Z Z1 c1 Z2 e Z3 c3 : rndK a Z = Some (Z1, c1) -> rnd Z1 = (Z2, false, e) -> rndK t2 Z2 = Some (Z3, c3) ->
  exists c, rndK (a + (1 + (1 + t2))) (pB :: repeat pD a ++ pDp :: Z) = Some (pC :: pA :: repeat pA a ++ Z3, c).
Proof.
  intros H1 H2 H3.
  destruct (rndK_travel a Z Z1 c1 [] ltac:(constructor) H1) as [ca Ea]. cbn [app] in Ea.
  assert (HN : NF (pA :: repeat pA a)) by (constructor; [reflexivity | apply NF_repA]).
  pose proof (rnd_turn1 _ _ _ (rnd_app_NF _ (NF_repA a) _ _ _ H2)) as R1.
  destruct (rndK_one _ _ _ R1) as [cb Eb].
  destruct (rndK_one _ _ _ (rnd_turn2 (pA :: repeat pA a ++ Z2))) as [cc Ec].
  pose proof (rndK_app (pC :: pA :: repeat pA a) ltac:(constructor; [reflexivity | exact HN]) _ _ _ _ H3) as Ed.
  cbn [app] in Ed.
  destruct (rndK_trans _ _ _ _ _ _ _ Ec Ed) as [c5 E5].
  destruct (rndK_trans _ _ _ _ _ _ _ Eb E5) as [c6 E6].
  exact (rndK_trans _ _ _ _ _ _ _ Ea E6).
Qed.
Lemma maxblk j : forall m i, i + N.of_nat j + 1 <= LpN m ->
  blkN (j + m) (LpN (j + m) - 1 - i) = repeat pA j ++ blkN m (LpN m - 1 - i - N.of_nat j).
Proof.
  induction j as [|j IH]; intros m i H.
  - cbn [Nat.add repeat app]. f_equal. lia.
  - cbn [Nat.add repeat app]. pose proof (LpN_mono j m) as HM.
    pose proof (blkN_x (j + m) (LpN (S (j + m)) - 1 - i)) as E. cbv zeta in E. rewrite E. clear E.
    rewrite LpN_S. bcs. f_equal.
    transitivity (blkN (j + m) (LpN (j + m) - 1 - (i + 1))); [f_equal; lia|].
    rewrite IH by lia. f_equal. f_equal. lia.
Qed.
Lemma blkN_D a : forall q, blkN (a + S q) (N.of_nat a) = repeat pD a ++ pDp :: blkN q (LpN q - 1).
Proof.
  induction a as [|a IH]; intro q.
  - reflexivity.
  - cbn [Nat.add repeat app]. pose proof (LpN_ge (a + S q)) as HG.
    pose proof (blkN_x (a + S q) (N.of_nat (S a))) as E. cbv zeta in E. rewrite E. clear E. bcs.
    f_equal. transitivity (blkN (a + S q) (N.of_nat a)); [f_equal; lia | apply IH].
Qed.
Lemma blkN_X1 a q : blkN (S (a + S q)) (2 * LpN (a + S q) + 2 + N.of_nat a) = pB :: repeat pD a ++ pDp :: blkN q (LpN q - 1).
Proof. pose proof (LpN_ge (a + S q)). rewrite blkN_B by lia. rewrite blkN_D. reflexivity. Qed.
Lemma valW_repA k : forall w, valW (repeat pA k ++ w) + LpN (length w) = valW w + LpN (length (repeat pA k ++ w)) + N.of_nat k.
Proof.
  induction k as [|k IH]; intro w; [cbn [repeat app]; lia|].
  cbn [repeat app valW offp length]. rewrite LpN_S. specialize (IH w). lia.
Qed.
Lemma okW_repA k : forall w, okW w -> (k = O \/ valW w + N.of_nat k + 1 <= LpN (length w)) -> okW (repeat pA k ++ w).
Proof.
  induction k as [|k IH]; intros w Hw H; [exact Hw|].
  destruct H as [H|H]; [discriminate|].
  cbn [repeat app okW]. split.
  - apply IH; [exact Hw|]. destruct k; [left; reflexivity | right; lia].
  - pose proof (valW_repA k w). lia.
Qed.
Lemma okW_repD_app k w : okW w -> okW (repeat pD k ++ w).
Proof. intro H. induction k as [|k IH]; [exact H|]. cbn [repeat app okW]. split; [exact IH | exact I]. Qed.
Lemma Tv_repA k : Tv (repeat pA k) + 4 = 4 ^ N.of_nat (S k).
Proof.
  induction k as [|k IH]; [reflexivity|]. cbn [repeat Tv tdg]. rewrite repeat_length.
  rewrite (pow4_S (S k)). lia.
Qed.
Lemma cells_repA k : cellsW (repeat pA k) = N.of_nat k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat cellsW ccl]. lia. Qed.
Lemma cells_repD k : cellsW (repeat pD k) = N.of_nat k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat cellsW ccl]. lia. Qed.
Lemma lowW_small T q d : T < 4 ^ N.of_nat (S q) -> lowW T (d + q) = repeat pD d ++ lowW T q.
Proof.
  intro H. induction d as [|d IH]; [reflexivity|]. cbn [Nat.add lowW repeat app]. rewrite IH. f_equal.
  assert (HP : 4 ^ N.of_nat (S q) <= 4 ^ N.of_nat (S (d + q))) by (apply N.pow_le_mono_r; lia).
  rewrite N.div_small by lia. reflexivity.
Qed.
Lemma rpu_repD k r : rpu 1 (repeat pD k ++ r) = repeat pA k ++ rpu 1 r.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app rpu phi_ plo mk]. rewrite IH. reflexivity. Qed.
