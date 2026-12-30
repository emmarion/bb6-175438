(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand d25_to_s5_absorb e28_to_xs8_can e0_to_e0_fastphi e19_to_e29_pass e1b_to_e1b_sim8 e22_aend_to_aend e31_cert_to_cert e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e68_rounds.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e0_fastphi lin3e19_head lin3e28_head.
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
  intros Hv Hs.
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
    rewrite IH by lia. f_equal. f_equal. clear;lia.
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
Lemma cells_repA k : cellsW (repeat pA k) = N.of_nat k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat cellsW ccl]. lia. Qed.
Lemma cells_repD k : cellsW (repeat pD k) = N.of_nat k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat cellsW ccl]. lia. Qed.
Lemma rpu_repD k r : rpu 1 (repeat pD k ++ r) = repeat pA k ++ rpu 1 r.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app rpu phi_ plo mk]. rewrite IH. reflexivity. Qed.
End lin3e68_rounds.

Module lin3e71_cert.
Import lin3t_round lin3k_phi lin3b1_jump lin3m3_child lin3r13_psi lin3s7_blk lin3r20_jumpc lin3e0_fastphi lin3e15_psi lin3e19_land lin3e19_head lin3e19_can
 lin3e28_head lin3e31_child lin3e31_cert lin3e68_rounds lin3e19_cert lin3s7_cells lin3d31_child lin3e22_climb lin3e19_chain lin3e19_step lin3xs8_can.
Definition PnW (m0 : nat) : nat := (92 * Lp m0 + 28)%nat.
Definition YgW (m0 : nat) : N := 80 * LpN m0 + 28.
Definition qW (m0 : nat) : nat := S (S (S m0)).
Definition sW (m0 : nat) : N := 28 * LpN m0 + 5 - N.of_nat m0.
Definition a1W (m0 : nat) : nat := ((116 * Lp m0 + 34 + m0) / 3)%nat.
Definition jW (m0 : nat) : nat := S (S (S (S (S m0)))).
Lemma Lp_ge m : (m + 1 <= Lp m)%nat.
Proof. induction m as [|m IH]; cbn [Lp]; lia. Qed.
Lemma a1W_3 m : (3 * a1W m = 116 * Lp m + 34 + m)%nat.
Proof.
  assert (H : exists k, (116 * Lp m + 34 + m = 3 * k)%nat).
  { induction m as [|m [k E]]; [exists 50%nat; reflexivity|]. exists (4 * k + 5 - m)%nat. cbn [Lp]. lia. }
  destruct H as [k E]. unfold a1W. rewrite E, (Nat.mul_comm 3 k), Nat.div_mul by lia. lia.
Qed.
Lemma p4_m0 m : 4 * 4 ^ N.of_nat m = 3 * LpN m + 1.
Proof. rewrite <- pow4_S. symmetry. apply LpN_q. Qed.
Lemma vB_eq k : 3 * valW (repeat pB k) + 2 = 2 * LpN k + 4 * N.of_nat k.
Proof.
  induction k as [|k IH]; [reflexivity|]. cbn [repeat valW offp]. rewrite repeat_length. cbn [LpN]. lia.
Qed.
Lemma valW_repB k w : 3 * valW (repeat pB k ++ w) + 2 * LpN (length w) = 3 * valW w + 2 * LpN (k + length w) + 4 * N.of_nat k.
Proof.
  induction k as [|k IH]; [cbn [repeat app Nat.add]; lia|]. cbn [repeat app valW offp Nat.add].
  rewrite length_app, repeat_length. cbn [LpN]. lia.
Qed.
Lemma valW_repD k w : valW (repeat pD k ++ w) = N.of_nat k + valW w.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app valW offp]. rewrite IH. lia. Qed.
Lemma valW_repD0 k : valW (repeat pD k) = N.of_nat k.
Proof. pose proof (valW_repD k []) as H. rewrite app_nil_r in H. cbn [valW] in H. lia. Qed.
Lemma okb_repB k w : okb (repeat pB k ++ w) = okb w.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app okb]. rewrite IH. apply andb_true_r. Qed.
Lemma okb_repD k w : okb (repeat pD k ++ w) = okb w.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app okb]. rewrite IH. apply andb_true_r. Qed.
Lemma okb_repB0 k : okb (repeat pB k) = true.
Proof. pose proof (okb_repB k []) as H. rewrite app_nil_r in H. exact H. Qed.
Lemma okb_repD0 k : okb (repeat pD k) = true.
Proof. pose proof (okb_repD k []) as H. rewrite app_nil_r in H. exact H. Qed.
Lemma nfb_repB k w : nfb (repeat pB k ++ w) = nfb w.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app nfb nfz]. exact IH. Qed.
Lemma nfb_repD k w : nfb (repeat pD k ++ w) = nfb w.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app nfb nfz]. exact IH. Qed.
Lemma nfb_repB0 k : nfb (repeat pB k) = true.
Proof. pose proof (nfb_repB k []) as H. rewrite app_nil_r in H. exact H. Qed.
Lemma nfb_repD0 k : nfb (repeat pD k) = true.
Proof. pose proof (nfb_repD k []) as H. rewrite app_nil_r in H. exact H. Qed.
Lemma cells_repB k : cellsW (repeat pB k) = 2 * N.of_nat k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat cellsW ccl]. lia. Qed.
Lemma rpu1_repB k : rpu 1 (repeat pB k) = repeat pB k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat rpu phi_ plo mk]. rewrite IH. reflexivity. Qed.
Lemma rep_snoc {A} (x : A) k : repeat x k ++ [x] = repeat x (S k).
Proof. symmetry. apply repeat_cons. Qed.
Lemma blk_of w k rho : okb w = true -> length w = k -> valW w = rho -> blkN k rho = w.
Proof. intros H <- <-. exact (proj2 (okW_blk w (okb_ok w H))). Qed.
Section Cert.
Variable m0 : nat.
Local Notation n := (S (PnW m0)).
Local Notation Yg := (YgW m0).
Local Notation q := (qW m0).
Local Notation s := (sW m0).
Local Notation a1 := (a1W m0).
Local Notation j := (jW m0).
Ltac facts := pose proof (Lp_ge m0) as FLp; pose proof (a1W_3 m0) as FA; pose proof (p4_m0 m0) as FP; pose proof (LpN_eq m0) as FL.
Ltac nrm := cbn [Nat.add length LpN app]; repeat (progress (rewrite ?length_app, ?repeat_length; cbn [Nat.add length LpN app]));
            rewrite ?Nat.add_succ_r, ?Nat.add_0_r; cbn [LpN]; rewrite ?pow4_S.

(* The two walks have the same prefix of A digits and the same cost.
   Their lengths are a+1 and a+3. Only the short suffixes below vary. *)
Local Notation P := (PnW m0).
Local Notation d := (P - q)%nat.
Local Notation r := (P - a1 - 1 - q)%nat.
Local Notation rate := (116 * LpN m0 + 36).
Definition start_tail := pC :: repeat pB m0.
Definition first_tail := pB :: pB :: pC :: repeat pD (S m0).
Definition last_tail := pD :: pD :: pC :: repeat pD m0 ++ [pC].
Definition input := repeat pD d ++ start_tail.
Definition first_word := repeat pA d ++ first_tail.
Definition last_word := pC :: repeat pA d ++ last_tail.
Definition target := 2 * LpN P + 2 + N.of_nat a1.

Lemma widths : (1 <= a1 /\ a1 + S r = d /\ d + q = P /\ 3*j + 2 <= n)%nat.
Proof. unfold PnW, qW, jW. facts. lia. Qed.

Lemma first_register :
  Rof pD input = repeat pA d ++ pA :: pD :: repeat pB (S (S m0)).
Proof.
  unfold Rof, input, start_tail. cbn [plo]. rewrite <- app_assoc, rpu_repD, <- app_assoc.
  cbn [app]. change [pB; pB] with (repeat pB 2). rewrite <- repeat_app.
  rewrite ?Nat.add_succ_r, ?Nat.add_0_r. cbn [repeat rpu phi_ plo mk].
  rewrite rpu1_repB. cbn [app]. rewrite rep_snoc. reflexivity.
Qed.
Lemma first_value : 3 * valW (pD :: repeat pB (S (S m0))) = 32 * LpN m0 + 19 + 4 * N.of_nat m0.
Proof. cbn [valW offp]. pose proof (vB_eq (S (S m0))) as H. revert H. nrm. lia. Qed.
Lemma first_block : blkN (S q) (3 * LpN q + 1 - s) = first_tail.
Proof.
  unfold first_tail. apply blk_of.
  - cbn [okb]. rewrite okb_repD0. reflexivity.
  - unfold qW. nrm. reflexivity.
  - cbn [valW offp]. rewrite valW_repD0. unfold sW, qW. nrm. facts. lia.
Qed.
Lemma first_walk :
  rndK (a1+1) (Rof pD input) = Some (first_word, N.to_nat rate).
Proof.
  set (w := pD :: repeat pB (S (S m0))).
  assert (H : okW w) by (apply okb_ok; unfold w; cbn [okb]; rewrite okb_repB0; reflexivity).
  destruct (okW_blk w H) as [L E].
  replace (length w) with q in L, E by (unfold w, qW; cbn [length]; rewrite repeat_length; reflexivity).
  destruct (settle q (valW w) s L ltac:(unfold sW, qW; nrm; facts; lia)) as [u Walk].
  rewrite E, first_block in Walk.
  pose proof first_value as V. fold w in V.
  replace (N.to_nat (valW w) + (1 + N.to_nat s))%nat with (a1+1)%nat in Walk
    by (unfold sW; facts; lia).
  pose proof (rndK_cells _ _ _ _ Walk) as C.
  assert (U : u = N.to_nat rate).
  { unfold first_tail,w in C. cbn [cellsW ccl] in C. rewrite cells_repD, cells_repB in C. facts. lia. }
  subst u. rewrite first_register. exact (rndK_app (repeat pA d) (NF_repA d) _ _ _ _ Walk).
Qed.

(* The marker crosses r more A digits after its block of a1 D digits.
   Together with the one extra A, that gives the same prefix of length d. *)
Definition marker := pD :: repeat pB m0 ++ [pA; pDp].
Definition next_tail := pD :: repeat pB q.
Lemma second_register :
  blkN n target = pB :: repeat pD a1 ++ pDp :: repeat pA r ++ marker.
Proof.
  destruct widths as (A & B & C & D).
  assert (H : N.of_nat r + 1 <= LpN q) by (unfold PnW, qW; nrm; facts; lia).
  assert (EP : P = (a1 + S (r + q))%nat) by lia.
  pose proof (blkN_X1 a1 (r+q)) as E. rewrite <- EP in E. unfold target. rewrite E.
  pose proof (maxblk r q 0 ltac:(lia)) as M. rewrite N.sub_0_r in M. rewrite M, N.sub_0_r.
  assert (Em : blkN q (LpN q - 1 - N.of_nat r) = marker).
  { unfold marker. apply blk_of.
    - cbn [okb]. rewrite okb_repB. reflexivity.
    - unfold qW. nrm. reflexivity.
    - cbn [valW offp]. pose proof (valW_repB m0 [pA; pDp]) as V.
      revert V. unfold PnW, qW. nrm. change (valW [pA; pDp]) with 17. facts. lia. }
  rewrite Em. reflexivity.
Qed.
Lemma marker_step : rnd (marker ++ [pDp]) = (next_tail,false,true).
Proof.
  unfold marker, next_tail, qW. cbn [app]. rewrite <- app_assoc.
  change (pD :: repeat pB m0 ++ [pA; pDp] ++ [pDp]) with ((pD :: repeat pB m0) ++ [pA; pDp; pDp]).
  rewrite (rnd_app_NF (pD :: repeat pB m0) ltac:(apply nfb_NF; cbn [nfb nfz]; apply nfb_repB0)
    [pA; pDp; pDp] [pB; pB; pB] true eq_refl).
  cbn [app]. change [pB; pB; pB] with (repeat pB 3).
  rewrite <- repeat_app. rewrite ?Nat.add_succ_r, ?Nat.add_0_r. reflexivity.
Qed.
Lemma next_value : 3 * valW next_tail = 128 * LpN m0 + 55 + 4 * N.of_nat m0.
Proof. unfold next_tail, qW. cbn [valW offp]. pose proof (vB_eq (S (S (S m0)))) as H. revert H. nrm. lia. Qed.
Lemma last_block : blkN (S q) (valW next_tail - N.of_nat a1 - 1) = last_tail.
Proof.
  unfold last_tail. apply blk_of.
  - cbn [okb]. rewrite okb_repD. reflexivity.
  - unfold qW. nrm. reflexivity.
  - cbn [valW offp]. rewrite valW_repD. pose proof next_value as V. cbn [valW offp]. nrm. facts. lia.
Qed.

Lemma second_walk :
  rndK (a1+3) (blkN n target ++ [pDp]) = Some (last_word,N.to_nat rate).
Proof.
  destruct widths as (A & B & C & D).
  assert (H : okW next_tail) by (apply okb_ok; unfold next_tail; cbn [okb]; rewrite okb_repB0; reflexivity).
  destruct (okW_blk next_tail H) as [L E].
  replace (length next_tail) with (S q) in L,E by (unfold next_tail; cbn [length]; rewrite repeat_length; reflexivity).
  set (v := valW next_tail) in *.
  assert (Enough : N.of_nat a1 + 1 <= v) by (pose proof next_value as V; unfold v; facts; lia).
  destruct (rndK_blkN (S q) (a1-1) v ltac:(lia) L) as [ca EA]. rewrite E in EA.
  destruct (rndK_one _ _ _ marker_step) as [cb EB].
  destruct (rndK_trans _ _ _ _ _ _ _ EB EA) as [cc EC].
  replace (1+(a1-1))%nat with a1 in EC by lia.
  destruct (rnd_blkN_pos (S q) (v-N.of_nat (a1-1)) ltac:(lia) ltac:(lia)) as [e Mid].
  replace (v - N.of_nat (a1-1) - 1) with (v - N.of_nat a1) in Mid by lia.
  destruct (rndK_blkN (S q) 1 (v-N.of_nat a1) ltac:(lia) ltac:(lia)) as [cd ED].
  change (N.of_nat 1) with 1 in ED. unfold v in ED. rewrite last_block in ED.
  destruct (phase3 a1 1 _ _ _ _ _ _ _
    (rndK_app _ (NF_repA r) _ _ _ _ EC) (rnd_app_NF _ (NF_repA r) _ _ _ Mid)
    (rndK_app _ (NF_repA r) _ _ _ _ ED)) as [u Run].
  assert (In : blkN n target ++ [pDp] = pB :: repeat pD a1 ++ pDp :: repeat pA r ++ marker ++ [pDp]).
  { rewrite second_register. cbn [app]. rewrite <- app_assoc. cbn [app]. rewrite <- app_assoc. reflexivity. }
  rewrite <- In in Run.
  assert (Out : pC :: pA :: repeat pA a1 ++ repeat pA r ++ last_tail = last_word).
  { unfold last_word. rewrite app_assoc, <- repeat_app. replace d with (S (a1+r)) by lia. reflexivity. }
  rewrite Out in Run. pose proof (rndK_cells _ _ _ _ Run) as Cost.
  rewrite second_register in Cost. unfold marker,last_word,last_tail in Cost.
  cbn [cellsW ccl] in Cost. repeat (rewrite cellsW_app in Cost; cbn [cellsW ccl] in Cost).
  rewrite !cells_repD, !cells_repA, cells_repB in Cost.
  replace u with (N.to_nat rate) in Run by (facts; lia). exact Run.
Qed.

Lemma word_shapes :
  (NF first_word /\ okW first_word /\ length first_word = n) /\
  (NF last_word /\ okW last_word /\ length last_word = S n).
Proof.
  pose proof widths as (A & B & C & D).
  assert (F : length first_tail = S q) by (unfold first_tail, qW; nrm; reflexivity).
  assert (L : length last_tail = S q) by (unfold last_tail, qW; nrm; reflexivity).
  unfold first_word, last_word. split; split.
  - apply NF_app. split; [apply NF_repA|].
    apply nfb_NF. unfold first_tail. cbn [nfb nfz]. exact (nfb_repD0 _).
  - split; [|rewrite length_app, repeat_length, F; lia].
    apply okW_repA.
    + apply okb_ok. unfold first_tail. cbn [okb]. rewrite okb_repD0. reflexivity.
    + right. rewrite F. unfold first_tail, qW, PnW. cbn [valW offp].
      rewrite valW_repD0. nrm. facts. lia.
  - constructor; [reflexivity|]. apply NF_app. split; [apply NF_repA|].
    apply nfb_NF. unfold last_tail. cbn [nfb nfz]. rewrite nfb_repD. reflexivity.
  - split; [|cbn [length]; rewrite length_app, repeat_length, L; lia].
    cbn [okW]. split; [|exact I]. apply okW_repA.
    + apply okb_ok. unfold last_tail. cbn [okb]. rewrite okb_repD. reflexivity.
    + right. rewrite L. unfold last_tail, qW, PnW. cbn [valW offp].
      rewrite valW_repD. cbn [valW offp]. nrm. facts. lia.
Qed.

Lemma common_room : rate + 3 <= 6 * LpN P /\ rate + 3 <= 6 * LpN (n-2).
Proof.
  pose proof (LpN_ge P). pose proof (LpN_ge (n-2)). unfold PnW in *. facts. lia.
Qed.

(* Regardless of the digit at the contact, both walks pay rate.
   The cell differences are m0+1 and m0+7, offsetting two rounds. *)
Lemma middle_value :
  1 <= target < LpN n /\
  (Ev (blkN n target) + Z.of_N (6 * LpN P - rate) = Z.of_N (Tv first_word) + 2)%Z.
Proof.
  pose proof widths as (A & B & C & D).
  pose proof (LpN_ge P) as Room.
  assert (L : target < LpN n) by (unfold target; rewrite LpN_S; lia).
  split; [split; [unfold target; lia|exact L]|].
  assert (Cells : cellsW (blkN n target) = N.of_nat P + N.of_nat m0 + 4).
  { rewrite second_register. unfold marker. cbn [cellsW ccl].
    repeat (rewrite cellsW_app; cbn [cellsW ccl]). rewrite cells_repD, cells_repA, cells_repB.
    unfold qW in *. lia. }
  assert (Value : Tv first_word + 3*N.of_nat P + 8 = p4 (S n)).
  { pose proof (Tv_runA d first_tail) as T.
    assert (Len : length first_tail = S q) by (unfold first_tail, qW; nrm; reflexivity).
    rewrite Len in T. replace (d + S q)%nat with n in T by lia.
    fold first_word in T. unfold first_tail at 1 in T. cbn [Tv tdg] in T.
    rewrite Tv_repD in T.
    unfold qW in T. revert T. nrm. unfold PnW. facts. lia. }
  destruct (okG_blk _ (blk_okG n target L)) as (Free & _).
  pose proof (idx3 _ Free) as E. rewrite (idx_blkN _ _ L), blkN_length, Cells in E.
  pose proof (LpN_q P). pose proof (pow4_S n). pose proof (proj1 common_room).
  unfold target in E |- *. facts. lia.
Qed.

(* The high part contributes a multiple of 4^(j+1), so the whole
   final test depends on the short word at the bottom of the register. *)
Definition last_value := 94 * p4 P - (640 * LpN m0 + 208).
Definition short_tail := pA :: pD :: repeat pB (S m0) ++ [pA; pD].

Lemma scales :
  8*N.of_nat n + 7 <= p4 j /\ p4 (S j) <= p4 P.
Proof.
  split.
  - unfold PnW, jW. nrm. facts. lia.
  - pose proof widths. apply N.pow_le_mono_r; lia.
Qed.
Lemma high_part :
  last_value + (6 * LpN (n-2) - rate) = Tv last_word + hvO (S n) 0 + 2 /\
  p4 P <= last_value < 2 * p4 (S (S n)).
Proof.
  pose proof widths as (A & B & C & D).
  pose proof (proj2 scales) as High.
  assert (Scl : p4 (S j) = 3072 * LpN m0 + 1024) by (unfold jW; nrm; facts; lia).
  assert (X : Tv last_word + 756 * LpN m0 + 248 = 32 * p4 P).
  { pose proof (Tv_runA d last_tail) as T.
    assert (Len : length last_tail = S q) by (unfold last_tail, qW; nrm; reflexivity).
    rewrite Len in T. replace (d + S q)%nat with n in T by lia.
    assert (Tail : Tv last_tail = 12 * LpN m0 + 8).
    { unfold last_tail. cbn [Tv tdg]. rewrite Tv_runD. cbn [Tv tdg].
      nrm. facts. change (4 ^ N.of_nat 0) with 1. lia. }
    unfold last_word. cbn [Tv tdg]. rewrite length_app,repeat_length,Len.
    replace (d + S q)%nat with n by lia. rewrite !pow4_S in T |- *.
    unfold qW in T |- *. rewrite !pow4_S in T. facts. lia. }
  assert (Lp : 3 * LpN (n-2) + 1 = p4 P) by (rewrite LpN_q; f_equal; lia).
  unfold last_value, hvO. rewrite N.sub_0_r,N.mul_1_l,!pow4_S. pose proof (proj2 common_room). lia.
Qed.

Lemma low_part :
  last_value mod 4 = 0 /\ okW (lowW last_value j) /\
  Tv (lowW last_value j) + 4 * N.of_nat n + 15 <= p4 (S j).
Proof.
  assert (Len : length short_tail = j) by (unfold short_tail, jW; nrm; reflexivity).
  assert (Free : NF short_tail).
  { apply nfb_NF. unfold short_tail. cbn [nfb nfz]. rewrite nfb_repB. reflexivity. }
  assert (V : Tv short_tail = 2432 * LpN m0 + 816).
  { unfold short_tail. cbn [Tv tdg]. pose proof (Tv_rep pB (S m0) [pA; pD]) as H. cbn [Tv tdg] in H.
    revert H. nrm. facts. change (4 ^ N.of_nat 0) with 1. lia. }
  assert (Pay : Tv short_tail + 4 * N.of_nat n + 15 <= p4 (S j)).
  { rewrite V. unfold jW, PnW. nrm. facts. lia. }
  set (R := p4 (P - S j)).
  assert (X : p4 P = p4 (S j) * R).
  { unfold R. rewrite <-p4_add. f_equal. pose proof widths. lia. }
  assert (R1 : 1 <= R) by apply p4_pos.
  assert (B : last_value = Tv short_tail + (94*R-1)*p4 (S j)).
  { assert (Scale : p4 (S j) = 3072 * LpN m0 + 1024) by (unfold jW; nrm; facts; lia).
    assert (E : (94*R-1)*p4 (S j) + p4 (S j) = 94*p4 P).
    { rewrite X. replace (p4 (S j)) with (1*p4 (S j)) at 2 by lia.
      rewrite <- N.mul_add_distr_r, N.sub_add by lia. ring. }
    unfold last_value. rewrite <- E, V.
    generalize ((94*R-1)*p4 (S j)). clear - Scale. lia. }
  split.
  - rewrite B, V, pow4_S.
    replace (2432*LpN m0 + 816 + (94*R-1)*(4*p4 j)) with ((608*LpN m0 + 204 + (94*R-1)*p4 j)*4) by ring.
    apply N.Div0.mod_mul.
  - rewrite lowW_mod, B, N.Div0.mod_add, N.mod_small by lia.
    pose proof (lowW_Tv _ Free) as Word. rewrite Len in Word. rewrite Word. split; [|exact Pay].
    unfold short_tail. apply okb_ok. cbn [okb]. rewrite okb_repB.
    apply andb_true_intro. split; [reflexivity|]. apply N.leb_le.
    cbn [valW offp]. pose proof (valW_repB (S m0) [pA; pD]) as H.
    revert H. nrm. change (valW [pA; pD]) with 18. facts. lia.
Qed.

Lemma start_word :
  let w := (pD :: input) ++ [pA; pDp] in
  NF (pD :: input) /\ okW w /\ fzl w = true /\ length w = n /\
  (psi (FE n tE) (valW w) = Z.of_N Yg - (4 * Z.of_nat n + 8))%Z.
Proof.
  intros w.
  assert (H : NF (pD :: input)).
  { apply nfb_NF. unfold input. cbn [nfb nfz]. rewrite nfb_repD. unfold start_tail.
    cbn [nfb nfz]. apply nfb_repB0. }
  assert (Ok : okW w).
  { apply okb_ok. unfold w, input, start_tail. cbn [app okb]. rewrite <- app_assoc, okb_repD.
    cbn [app okb]. rewrite okb_repB. reflexivity. }
  assert (Len : length w = n).
  { unfold w, input, start_tail. rewrite length_app. cbn [length].
    rewrite length_app, repeat_length. cbn [length]. rewrite repeat_length.
    pose proof widths. unfold qW in *. lia. }
  assert (V : Tv w = Yg + 4).
  { unfold w, input, start_tail. cbn [app Tv tdg]. rewrite <- app_assoc, Tv_runD.
    cbn [app Tv tdg]. pose proof (Tv_rep pB m0 [pA; pDp]) as T. cbn [Tv tdg] in T.
    revert T. nrm. facts. unfold YgW. change (4 ^ N.of_nat 0) with 1. lia. }
  assert (F : NF ((pD :: input) ++ [pA])) by (apply NF_app; split; [exact H|repeat constructor]).
  assert (B : fzl w = true /\ nfrz w = 1).
  { unfold w. replace ((pD :: input) ++ [pA; pDp]) with (((pD :: input) ++ [pA]) ++ [pDp])
      by (rewrite <- app_assoc; reflexivity).
    split; [apply fzl_Dp | apply nfrz_Dp]; exact F. }
  split; [exact H|]. split; [exact Ok|]. split; [exact (proj1 B)|]. split; [exact Len|].
  destruct (ESt_facts n w (valW w) (conj Ok (conj (proj1 B) (conj Len (conj (le_n_S 0 P (Nat.le_0_l P)) eq_refl)))))
    as (_ & _ & E). rewrite V,(proj2 B) in E. lia.
Qed.

(* At the second landing only the bound on the final register will
   be used. The earlier walks already determine the input to the chain. *)
Definition first_index := valW first_word + offO n 0.
Definition last_index := valW last_word + offO (S n) 0.

Lemma first_state : OSt n 0 first_word first_index.
Proof.
  destruct (proj1 word_shapes) as (F & Ok & L).
  exact (OSt_NF _ _ _ F Ok L ltac:(lia) (or_introl eq_refl)).
Qed.

Lemma last_chain :
  exists cs fin sf, chainb n first_index (6 * LpN P - rate)
      (gapsN (P - 1) ++ [6]) cs fin = Some ((2 * P + 3)%nat, sf, 4%nat) /\
    sf <= 2 * LpN (2 * P + 3).
Proof.
  pose proof widths as (A & B & C & D).
  destruct common_room as [R0 R1]. destruct middle_value as [[Lo Hi] Mid].
  destruct high_part as (Out & Lower & Upper).
  destruct low_part as (Div & Good & Pay).
  destruct word_shapes as ((F0 & _ & _) & (F1 & Ok1 & L1)).
  assert (J : (1<=j)%nat) by (unfold jW; lia).
  destruct (climb3 n j j last_value J (le_n _) ltac:(lia) (proj1 scales) Div Good Pay
    ltac:(replace (n-1)%nat with P by lia; pose proof (p4_pos P); lia) Upper) as [Ok Next].
  destruct (dec_val (S n) last_value Div Upper) as [Head Value].
  assert (Gap : Gq (n - 2) = 6 * LpN (n - 2)).
  { replace (n - 2)%nat with (S (n - 3)) by lia. reflexivity. }
  assert (Rest : ChOK (S n) 0 last_word (Gq (n-2) - rate) (Hq (n-2))).
  { assert (HeadGap : Hq (n-2) = Gq (n-3) :: Hq (n-3)).
    { replace (n - 2)%nat with (S (n - 3)) by lia. apply Hq_S. }
    rewrite HeadGap,Gap. cbn [ChOK]. exists (hOf (S n) last_value), (lowW last_value (S n)).
    split; [apply NF_lowW|]. split; [exact Ok|]. split; [apply lowW_length|]. split; [exact Head|].
    split; [lia|]. split; [|exact Next]. rewrite (nfrz_NF _ F1). lia. }
  assert (Last : OSt (S n) 0 last_word last_index)
    by (apply OSt_NF; [exact F1|exact Ok1|exact L1|lia|left; reflexivity]).
  destruct (chain_ex _ _ _ _ _ _ Last Rest) as (cs & fin & sf & Run & Bound).
  assert (Length : (S n + length (Hq (n-2)) + 2 = 2 * P + 3)%nat).
  { replace (n-2)%nat with (S (n-3)) by lia. cbn [Hq]. rewrite length_app, lin3e16_child.gapsN_len. cbn [length]. lia. }
  rewrite Length in Run, Bound. set (x := target + offO n 0).
  exists ((first_index-x, 2%nat, (a1+3)%nat, S n, last_index) :: cs), fin, sf. split; [|exact Bound].
  replace (gapsN (P - 1) ++ [6]) with (Gq (n-2) :: Hq (n-2)).
  2: { rewrite <- Hq_S. replace (S (n-2)) with P by lia.
       replace P with (S (P-1)) at 1 by lia. reflexivity. }
  pose proof (stepb_exK n first_index 0 first_word (6*LpN P-rate) (Gq (n-2)) 0 (blkN n target) x
    _ last_word _ last_index first_state (GSt_blk n 0 target (or_introl eq_refl) Lo Hi)
    ltac:(lia)
    ltac:(rewrite (nfrz_NF _ F0); lia)
    second_walk Last ltac:(rewrite Gap, N2Nat.id; lia)) as Step.
  rewrite N2Nat.id in Step. cbn [chainb]. rewrite Step. exact Run.
Qed.

Theorem certW_m : child_at P Yg.
Proof.
  intros rho gbc Hd Hr Hg EY.
  destruct (debB_spec P Hd) as (Yd & Ed & EYd).
  destruct start_word as (Free & Ok & Flags & Len & Start).
  destruct widths as (A & B & C & D).
  pose proof (proj1 common_room) as Paid.
  apply (cert_exA (fun sf => sf <= 2 * LpN (2*P+3)) P rho gbc (debc P) Yd
    2 (a1+1) (N.to_nat rate) ((pD :: input) ++ [pA; pDp]) 0 first_word 2
    (3 :: 3 :: 3 :: stk (dg (pD :: input)) ++ [3])%nat);
    try assumption.
  - lia.
  - lia.
  - change (N.of_nat 2) with 2. clear - Start EY Hg. lia.
  - exact (psweepF (pD :: input) Free).
  - rewrite resume2F, (head2F _ _ Free).
    exact (rndK_iterC [0%nat] ltac:(repeat constructor; lia) _ _ _ _ first_walk).
  - exact first_state.
  - lia.
  - rewrite N2Nat.id. exact last_chain.
Qed.

End Cert.
End lin3e71_cert.
