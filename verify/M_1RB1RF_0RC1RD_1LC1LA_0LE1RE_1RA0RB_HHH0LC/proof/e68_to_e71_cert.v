(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret
 d20_to_d39_inst d28_to_d44_partial d31_to_e16_pi d40_to_r20_jumpc d42_to_e55_reent e12_to_e17_bval e16_to_e16_chk e17_to_e19_step e19_chain_to_chain
 e22_aend_to_aend e22_to_e55_even e28_to_e272_landing e29_to_e55_aoff e29_to_e67_alg e55_to_e63_step m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e68_rounds.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e0_fastphi lin3e19_head lin3e28_head.
Local Open Scope N_scope.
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
End lin3e68_rounds.

Module lin3e68_cert.
Import lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e15_psi
 lin3e19_land lin3e19_head lin3e19_can lin3e28_head lin3e31_child lin3e31_cert lin3e68_rounds.
Local Open Scope N_scope.
Definition pn (x : ps) : nat := match x with pA => 0 | pB => 1 | pBp => 2 | pC => 3 | pD => 4 | pDp => 5 end%nat.
Fixpoint pw_eqb (u v : list ps) : bool :=
  match u, v with [], [] => true | x :: u', y :: v' => Nat.eqb (pn x) (pn y) && pw_eqb u' v' | _, _ => false end.
Lemma pw_eqb_eq u : forall v, pw_eqb u v = true -> u = v.
Proof.
  induction u as [|x u IH]; intros [|y v] H; try discriminate; [reflexivity|].
  cbn [pw_eqb] in H. apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. rewrite (IH _ H2).
  destruct x, y; cbn in H1; try discriminate; reflexivity.
Qed.
Definition isA (x : ps) : bool := match x with pA => true | _ => false end.
Lemma isA_repeat l : forallb isA l = true -> l = repeat pA (length l).
Proof.
  induction l as [|x l IH]; intro H; [reflexivity|]. cbn [forallb] in H. apply andb_prop in H as [H1 H2].
  destruct x; try discriminate. cbn [length repeat]. rewrite <- (IH H2). reflexivity.
Qed.
Definition wyp (Yg : N) (q0 : nat) : list ps := firstn (q0 - 2) (lowW (Yg + 4) q0).
Definition wRw (Yg : N) (q0 : nat) : list ps := rpu 1 (wyp Yg q0 ++ [pB; pB]) ++ [pB].
Definition wQw (Yg : N) (q0 Q : nat) : list ps := repeat pA (Q - S q0) ++ skipn (S q0 - Q) (wRw Yg q0).
Definition B0w (Q : nat) (s : N) : list ps := blkN (S Q) (3 * LpN Q + 1 - s).
Definition krw (Yg : N) (q0 Q : nat) (s : N) : nat := (N.to_nat (valW (wQw Yg q0 Q)) + (1 + N.to_nat s))%nat.
Definition urw (Yg : N) (q0 Q : nat) (s : N) : N :=
  cellsW (B0w Q s) + 3 * N.of_nat (krw Yg q0 Q s) - 1 - cellsW (wQw Yg q0 Q).
Definition wmw (n a1 m : nat) : list ps := blkN m (LpN m - 1 - N.of_nat (n - a1 - 2 - m)).
Definition cMw (n a1 m : nat) : N := N.of_nat (n - a1 - 2 - m) + cellsW (wmw n a1 m).
Definition wz1w (n a1 m : nat) : list ps := fst (fst (rnd (wmw n a1 m ++ [pDp]))).
Definition wfw (n a1 m t2 : nat) : list ps := blkN (S m) (valW (wz1w n a1 m) - N.of_nat a1 - N.of_nat t2).
Definition k2w (a1 t2 : nat) : nat := (a1 + (1 + (1 + t2)))%nat.
Definition uw (n a1 m t2 : nat) : N := cellsW (wfw n a1 m t2) + 3 * N.of_nat (k2w a1 t2) - 5 - cellsW (wmw n a1 m).
Definition Enw (n a1 m t2 : nat) : N := Tv (wfw n a1 m t2) + uw n a1 m t2 + 4.
Definition eww (n a1 m t2 j : nat) : N := (Enw n a1 m t2 + p4 (S j) - p4 (m + 2)) mod p4 (S j).
Definition ebW (P a1 m t2 : nat) : N := 94 * p4 (S P - 1) + Enw (S P) a1 m t2 - p4 (m + 2).
Definition r1W (P a1 : nat) : N := 2 * LpN P + 2 + N.of_nat a1.
Definition certWB (P : nat) (Yg : N) (q0 Q : nat) (s : N) (a1 m t2 k0 j : nat) : bool :=
  let n := S P in
  let v1 := valW (wz1w n a1 m) in
  (Nat.leb 2 P && ((Yg + 4) mod 4 =? 0) && (Yg + 4 <? p4 (S q0)) && Nat.leb 2 q0 && Nat.leb (q0 + 2) n && Nat.leb (Q + 3) n &&
   pw_eqb (lowW (Yg + 4) q0) (wyp Yg q0 ++ [pA; pD]) && forallb isA (firstn (S q0 - Q) (wRw Yg q0)) &&
   okb (wyp Yg q0 ++ [pA; pDp]) &&
   okb (wQw Yg q0 Q) && (s <=? 3 * LpN Q + 1) && (N.of_nat (n - Q) <=? s + LpN Q) && nfb (B0w Q s) &&
   (urw Yg q0 Q s + 3 <=? 6 * N.of_nat n) &&
   Nat.leb 1 a1 && Nat.leb (a1 + 2 + m) n && (N.of_nat (n - a1 - 2 - m) + 1 <=? LpN m) &&
   (2 * N.of_nat a1 + p4 (Q + 2) =? cMw n a1 m + 2 * N.of_nat n + urw Yg q0 Q s + Tv (B0w Q s) + 4) &&
   negb (snd (fst (rnd (wmw n a1 m ++ [pDp])))) &&
   okb (wz1w n a1 m) && nfb (wz1w n a1 m) && Nat.eqb (length (wz1w n a1 m)) (S m) &&
   (N.of_nat a1 + N.of_nat t2 <=? v1) && nfb (wfw n a1 m t2) &&
   (v1 - N.of_nat a1 - N.of_nat t2 + N.of_nat (n - 1 - m) + 1 <=? LpN (S m)) &&
   (uw n a1 m t2 + 3 <=? 6 * N.of_nat (n - 1)) &&
   (Enw n a1 m t2 mod 4 =? 0) && Nat.leb (m + 2) (S j) && Nat.leb (j + 2) n && (Enw n a1 m t2 <? p4 (S j)) &&
   okb (lowW (eww n a1 m t2 j) j) && (Tv (lowW (eww n a1 m t2 j) j) + 4 * N.of_nat n + 15 <=? p4 (S j)) &&
   Nat.leb 1 k0 && Nat.leb k0 j && Nat.leb (2 * k0 + j + 2) n && (8 * N.of_nat n + 7 <=? p4 k0))%bool.
Lemma p4S k : p4 (S k) = 4 * p4 k.
Proof. apply pow4_S. Qed.
Lemma wsplit_app x v' : wsplit ((x :: v') ++ [pA; pD]) = Some (x, v').
Proof.
  unfold wsplit. rewrite rev_app_distr. change (rev [pA; pD]) with [pD; pA]. cbn [app]. rewrite rev_involutive. reflexivity.
Qed.
Lemma okW_okb' w : okW w -> okb w = true.
Proof.
  induction w as [|x v IH]; intro H; [reflexivity|]. destruct H as [H1 H2]. cbn [okb]. rewrite (IH H1).
  destruct x; try reflexivity; try (subst v; reflexivity). apply N.leb_le. exact H2.
Qed.
Lemma NF_nfb' w : NF w -> nfb w = true.
Proof. induction 1 as [|x v Hx _ IH]; [reflexivity|]. cbn [nfb]. rewrite Hx, IH. reflexivity. Qed.
Ltac spl k := match k with O => idtac | S ?k' => apply andb_true_intro; split; [spl k' | ] end.
(* the certificate certF2B of lin3e31_cert holds, and its last word is ebW *)
Theorem certW_F2 P Yg q0 Q s a1 m t2 k0 j : certWB P Yg q0 Q s a1 m t2 k0 j = true ->
  certF2B P Yg (krw Yg q0 Q s) k0 j 0 (r1W P a1) (k2w a1 t2) = true /\ ebF P 0 (r1W P a1) (k2w a1 t2) = ebW P a1 m t2.
Proof.
  unfold certWB, certF2B, ebF, krw, r1W, k2w. cbv zeta. intro H.
  apply andb_prop in H as [H Hsz].
  apply andb_prop in H as [H Hk0n].
  apply andb_prop in H as [H Hk0j].
  apply andb_prop in H as [H Hk0].
  apply andb_prop in H as [H Hcrit].
  apply andb_prop in H as [H Hokw].
  apply andb_prop in H as [H HEnJ].
  apply andb_prop in H as [H Hjn].
  apply andb_prop in H as [H Hm2j].
  apply andb_prop in H as [H HEn4].
  apply andb_prop in H as [H Hu].
  apply andb_prop in H as [H Hv1f].
  apply andb_prop in H as [H HNf].
  apply andb_prop in H as [H Hat].
  apply andb_prop in H as [H Hlz].
  apply andb_prop in H as [H HNz].
  apply andb_prop in H as [H Hokz].
  apply andb_prop in H as [H Hcz].
  apply andb_prop in H as [H Hsc].
  apply andb_prop in H as [H Hmx].
  apply andb_prop in H as [H Ha1n].
  apply andb_prop in H as [H Ha1].
  apply andb_prop in H as [H Hur].
  apply andb_prop in H as [H HNB0].
  apply andb_prop in H as [H Has].
  apply andb_prop in H as [H Hs].
  apply andb_prop in H as [H HokQ].
  apply andb_prop in H as [H HokJ].
  apply andb_prop in H as [H HfA].
  apply andb_prop in H as [H Hsplit].
  apply andb_prop in H as [H HQn].
  apply andb_prop in H as [H Hq0n].
  apply andb_prop in H as [H Hq2].
  apply andb_prop in H as [H HYq].
  apply andb_prop in H as [H HY4].
  rename H into HP2.
  apply Nat.leb_le in HP2, Hq2, Hq0n, HQn, Ha1, Ha1n, Hm2j, Hjn, Hk0, Hk0j, Hk0n.
  apply N.eqb_eq in HY4, Hsc, HEn4. apply N.ltb_lt in HYq, HEnJ.
  apply N.leb_le in Hs, Has, Hur, Hmx, Hat, Hv1f, Hu, Hcrit, Hsz.
  apply pw_eqb_eq in Hsplit. apply isA_repeat in HfA. apply okb_ok in HokJ, HokQ, Hokz, Hokw.
  apply nfb_NF in HNB0, HNz, HNf. apply Nat.eqb_eq in Hlz. apply negb_true_iff in Hcz.
  set (n := S P) in *.
  unfold ebW. change (S P) with n.
  unfold eww, Enw, uw, urw, cMw, krw, k2w in *.
  set (wy' := wyp Yg q0) in *. set (wR := wRw Yg q0) in *. set (wQ := wQw Yg q0 Q) in *.
  set (B0 := B0w Q s) in *. set (wm := wmw n a1 m) in *. set (wz1 := wz1w n a1 m) in *. set (wf := wfw n a1 m t2) in *.
  set (kr := (N.to_nat (valW wQ) + (1 + N.to_nat s))%nat) in *.
  set (k2 := (a1 + (1 + (1 + t2)))%nat) in *.
  assert (Lwy : length wy' = (q0 - 2)%nat).
  { pose proof (f_equal (@length ps) Hsplit) as HL. rewrite lowW_length, length_app in HL. cbn [length] in HL. clear - HL. lia. }
  set (d0 := (n - q0)%nat).
  assert (Ew : lowW (Yg + 4) n = (pD :: repeat pD (d0 - 1) ++ wy') ++ [pA; pD]).
  { replace n with (d0 + q0)%nat at 1 by (unfold d0; clear - Hq0n; lia). rewrite (lowW_small _ _ _ HYq), Hsplit.
    replace d0 with (S (d0 - 1)) at 1 by (unfold d0; clear - Hq0n; lia). cbn [repeat app]. rewrite <- app_assoc. reflexivity. }
  set (v' := repeat pD (d0 - 1) ++ wy') in *.
  assert (HNw : NF ((pD :: v') ++ [pA; pD])) by (rewrite <- Ew; apply NF_lowW).
  assert (Hn : NF (pD :: v')) by (apply NF_app in HNw; exact (proj1 HNw)).
  assert (Hlw : length ((pD :: v') ++ [pA; pD]) = n) by (rewrite <- Ew; apply lowW_length).
  assert (Hl : length ((pD :: v') ++ [pA; pDp]) = n) by (rewrite length_app in Hlw |- *; exact Hlw).
  assert (HYn : Yg + 4 < p4 (S n)).
  { assert (Hpp : p4 (S q0) <= p4 (S n)) by (apply N.pow_le_mono_r; clear - Hq0n; lia). clear - Hpp HYq. lia. }
  assert (HokwJ : okW ((pD :: v') ++ [pA; pDp])).
  { unfold v'. change (pD :: repeat pD (d0 - 1) ++ wy') with (repeat pD (S (d0 - 1)) ++ wy'). rewrite <- app_assoc.
    apply okW_repD_app. exact HokJ. }
  set (a := (n - Q)%nat) in *.
  assert (LwR : length wR = S q0).
  { unfold wR, wRw. change (wyp Yg q0) with wy'. rewrite length_app, rpu_length, length_app, Lwy. cbn [length]. clear - Hq2. lia. }
  assert (ERof : Rof pD v' = repeat pA a ++ wQ).
  { unfold Rof, v'. cbn [plo]. rewrite <- app_assoc, rpu_repD, <- app_assoc.
    change (rpu 1 (wy' ++ [pB; pB]) ++ [pB]) with wR.
    unfold wQ, wQw. change (wRw Yg q0) with wR.
    rewrite <- (firstn_skipn (S q0 - Q) wR) at 1. rewrite HfA, length_firstn, LwR.
    rewrite !app_assoc, <- !repeat_app. f_equal. f_equal. unfold a, d0. clear - Hq0n HQn. lia. }
  assert (LwQ : length wQ = Q).
  { unfold wQ, wQw. change (wRw Yg q0) with wR. rewrite length_app, repeat_length, length_skipn, LwR. clear - HQn. lia. }
  destruct (okW_blk wQ HokQ) as [Hv EwQ]. rewrite LwQ in Hv, EwQ.
  set (v := valW wQ) in *.
  pose proof (LpN_pos Q) as HLQ.
  destruct (settle Q v s Hv Hs) as [ur Eset].
  change (N.to_nat v + (1 + N.to_nat s))%nat with kr in Eset.
  change (blkN (S Q) (3 * LpN Q + 1 - s)) with B0 in Eset.
  rewrite EwQ in Eset.
  pose proof (rndK_app (repeat pA (a - 1)) (NF_repA _) _ _ _ _ Eset) as ER0.
  assert (Ea : repeat pA (a - 1) ++ pA :: wQ = repeat pA a ++ wQ).
  { replace a with (S (a - 1)) at 2 by (unfold a; clear - HQn; lia). cbn [repeat]. rewrite (repeat_cons (a - 1) pA), <- app_assoc. reflexivity. }
  rewrite Ea, <- ERof in ER0.
  set (W0 := repeat pA (a - 1) ++ B0) in *.
  assert (HN0 : NF W0) by (apply NF_app; split; [apply NF_repA | exact HNB0]).
  assert (HrB0 : 3 * LpN Q + 1 - s < LpN (S Q)) by (rewrite LpN_S; clear - HLQ; lia).
  destruct (blk_okW (S Q) _ HrB0 (fzl_NF _ HNB0)) as [HokB0 HvB0].
  change (blkN (S Q) (3 * LpN Q + 1 - s)) with B0 in HokB0, HvB0.
  assert (LB0 : length B0 = S Q) by apply blkN_length.
  assert (Hok0 : okW W0).
  { apply okW_repA; [exact HokB0|]. right. rewrite HvB0, LB0, LpN_S. clear - Hs Has HQn. unfold a in *. lia. }
  assert (Hl0 : length W0 = n) by (unfold W0; rewrite length_app, repeat_length, LB0; unfold a; clear - HQn; lia).
  pose proof (rndK_cells _ _ _ _ ER0) as HC0.
  rewrite ERof in HC0. unfold W0 in HC0. rewrite !cellsW_app, !cells_repA in HC0.
  assert (Eur : N.of_nat ur = cellsW B0 + 3 * N.of_nat kr - 1 - cellsW wQ) by (clear - HC0 HQn; unfold a in *; lia).
  rewrite <- Eur in Hur, Hsc.
  pose proof (LpN_ge P) as HLP.
  assert (Hur3 : N.of_nat ur + 3 <= 6 * LpN P) by (clear - Hur HLP; unfold n in *; lia).
  set (qm := (n - a1 - 2)%nat) in *.
  set (r1 := 2 * LpN P + 2 + N.of_nat a1).
  assert (Hqm : (m <= qm)%nat) by (clear - Ha1n; unfold qm; lia).
  assert (EP : P = (a1 + S qm)%nat) by (clear - Ha1n; unfold qm, n; lia).
  assert (EM : blkN qm (LpN qm - 1) = repeat pA (qm - m) ++ wm).
  { pose proof (maxblk (qm - m) m 0 ltac:(clear - Hmx; lia)) as E. replace (qm - m + m)%nat with qm in E by (clear - Hqm; lia).
    rewrite N.sub_0_r in E. rewrite E. unfold wm, wmw. change (n - a1 - 2)%nat with qm. do 2 f_equal. clear. lia. }
  assert (EX1 : blkN n r1 = pB :: repeat pD a1 ++ pDp :: repeat pA (qm - m) ++ wm).
  { pose proof (blkN_X1 a1 qm) as E. rewrite <- EP in E. unfold n, r1. rewrite E, EM. reflexivity. }
  assert (Hr1 : r1 < LpN n) by (clear - HLP Ha1n; unfold r1, n in *; rewrite LpN_S; lia).
  assert (Hr1' : 1 <= r1) by (unfold r1; clear; lia).
  assert (EvX : (Ev (blkN n r1) = 3 * Z.of_N r1 - Z.of_N (cellsW (blkN n r1)) - 2 * Z.of_nat n)%Z).
  { pose proof (blk_okG n r1 Hr1) as HG. destruct (okG_blk _ HG) as (Hfx & _ & _).
    pose proof (idx3 _ Hfx) as E3. rewrite (idx_blkN n r1 Hr1), blkN_length in E3. clear - E3. lia. }
  assert (CX : cellsW (blkN n r1) = 4 + N.of_nat a1 + (N.of_nat (qm - m) + cellsW wm)).
  { rewrite EX1. cbn [cellsW ccl]. rewrite cellsW_app. cbn [cellsW ccl]. rewrite cellsW_app, cells_repD, cells_repA. clear. lia. }
  assert (TW0 : Tv W0 + p4 (Q + 2) = p4 (S n) + Tv B0).
  { unfold W0. rewrite Tv_app, LB0. pose proof (Tv_repA (a - 1)) as HT.
    assert (E1 : p4 (S n) = p4 (S Q) * p4 (S (a - 1))) by (rewrite <- p4_add; f_equal; unfold a; clear - HQn; lia).
    assert (E2 : p4 (Q + 2) = 4 * p4 (S Q)) by (replace (Q + 2)%nat with (S (S Q)) by (clear; lia); apply p4S).
    rewrite E1, E2, <- HT. ring. }
  pose proof (LpN_q P) as HLq.
  assert (EEv : (Ev (blkN n r1) + Z.of_N (hvO n 0) + Z.of_N (6 * LpN P - N.of_nat ur) =
                 Z.of_N (Tv W0) + Z.of_N (hvO n (N.of_nat (phi_ pD))) + 2)%Z).
  { cbn [phi_ N.of_nat]. rewrite EvX, CX. pose proof (p4S n) as E4.
    clear - Hur3 Hsc TW0 HLq E4. unfold r1, n in *. lia. }
  destruct (rnd (wm ++ [pDp])) as [[wz1' cz] e1] eqn:ERz.
  assert (Ez1 : wz1 = wz1') by (unfold wz1, wz1w; change (wmw n a1 m) with wm; rewrite ERz; reflexivity).
  cbn [fst snd] in Hcz. subst cz. subst wz1'.
  destruct (okW_blk wz1 Hokz) as [Hv1 Ewz1]. rewrite Hlz in Hv1, Ewz1.
  set (v1 := valW wz1) in *.
  assert (Ea1 : a1 = S (a1 - 1)) by (clear - Ha1; lia).
  destruct (rndK_blkN (S m) (a1 - 1) v1 ltac:(clear - Hat; lia) Hv1) as [cA EA].
  rewrite Ewz1 in EA. destruct (rndK_one _ _ _ ERz) as [cB EB].
  destruct (rndK_trans _ _ _ _ _ _ _ EB EA) as [cC EC]. cbn [Nat.add] in EC. rewrite <- Ea1 in EC.
  pose proof (rndK_app (repeat pA (qm - m)) (NF_repA _) _ _ _ _ EC) as EZ1.
  destruct (rnd_blkN_pos (S m) (v1 - N.of_nat (a1 - 1)) ltac:(clear - Hat Ha1; lia) ltac:(clear - Hv1; lia)) as [e2 ER2].
  replace (v1 - N.of_nat (a1 - 1) - 1) with (v1 - N.of_nat a1) in ER2 by (clear - Ha1; lia).
  pose proof (rnd_app_NF (repeat pA (qm - m)) (NF_repA _) _ _ _ ER2) as EZ2.
  destruct (rndK_blkN (S m) t2 (v1 - N.of_nat a1) ltac:(clear - Hat; lia) ltac:(clear - Hv1; lia)) as [cD ED3].
  change (blkN (S m) (v1 - N.of_nat a1 - N.of_nat t2)) with wf in ED3.
  pose proof (rndK_app (repeat pA (qm - m)) (NF_repA _) _ _ _ _ ED3) as EZ3.
  destruct (phase3 a1 t2 _ _ _ _ _ _ _ EZ1 EZ2 EZ3) as [u EU].
  change (a1 + (1 + (1 + t2)))%nat with k2 in EU.
  assert (EX1d : blkN n r1 ++ [pDp] = pB :: repeat pD a1 ++ pDp :: repeat pA (qm - m) ++ wm ++ [pDp]).
  { rewrite EX1. cbn [app]. rewrite <- app_assoc. cbn [app]. rewrite <- app_assoc. reflexivity. }
  rewrite <- EX1d in EU.
  set (W1 := pC :: pA :: repeat pA a1 ++ repeat pA (qm - m) ++ wf) in *.
  assert (LWf : length wf = S m) by apply blkN_length.
  assert (EW1 : W1 = pC :: repeat pA (n - 1 - m) ++ wf).
  { unfold W1. f_equal. change (pA :: repeat pA a1 ++ repeat pA (qm - m) ++ wf) with (repeat pA (S a1) ++ repeat pA (qm - m) ++ wf).
    rewrite app_assoc, <- repeat_app. f_equal. f_equal. clear - Ha1n. unfold qm. lia. }
  assert (HN1 : NF W1).
  { rewrite EW1. constructor; [reflexivity|]. apply NF_app. split; [apply NF_repA | exact HNf]. }
  assert (Hrf : v1 - N.of_nat a1 - N.of_nat t2 < LpN (S m)) by (clear - Hv1; lia).
  destruct (blk_okW (S m) _ Hrf (fzl_NF _ HNf)) as [Hokf Hvf].
  change (blkN (S m) (v1 - N.of_nat a1 - N.of_nat t2)) with wf in Hokf, Hvf.
  assert (Hok1 : okW W1).
  { rewrite EW1. cbn [okW]. split; [|exact I]. apply okW_repA; [exact Hokf|]. right. rewrite Hvf, LWf. exact Hv1f. }
  assert (Hl1 : length W1 = S n).
  { rewrite EW1. cbn [length]. rewrite length_app, repeat_length, LWf. clear - Ha1n. lia. }
  pose proof (rndK_cells _ _ _ _ EU) as HC1.
  rewrite cellsW_app, CX in HC1. rewrite EW1 in HC1. cbn [cellsW ccl] in HC1. rewrite cellsW_app, cells_repA in HC1.
  assert (Eu : N.of_nat u = cellsW wf + 3 * N.of_nat k2 - 5 - cellsW wm) by (clear - HC1 Ha1n; unfold qm in *; lia).
  rewrite <- Eu in *.
  pose proof (LpN_ge (n - 2)) as HLn2.
  assert (Hu3 : N.of_nat u + 3 <= 6 * LpN (n - 2)) by (clear - Hu HLn2 HP2; unfold n in *; lia).
  set (X := p4 (n - 1)).
  assert (EX16 : p4 (S n) = 16 * X).
  { unfold X. replace (S n) with (S (S (n - 1))) by (clear; unfold n; lia). rewrite !p4S. clear. lia. }
  assert (EX64 : p4 (S (S n)) = 64 * X) by (rewrite p4S, EX16; clear; lia).
  assert (EL2 : 3 * LpN (n - 2) + 1 = X) by (unfold X; rewrite (LpN_q (n - 2)); f_equal; clear - HP2; unfold n; lia).
  set (PJ := p4 (S j)) in *.
  set (R := p4 (n - 1 - S j)).
  assert (EXJ : X = PJ * R) by (unfold X, PJ, R; rewrite <- p4_add; f_equal; clear - Hjn; lia).
  pose proof (p4_pos (n - 1 - S j)) as HRpos. change (1 <= R) in HRpos.
  set (M2 := p4 (m + 2)) in *.
  assert (HM2 : M2 <= PJ) by (unfold M2, PJ; apply N.pow_le_mono_r; clear - Hm2j; lia).
  assert (HPJX : PJ <= X) by (rewrite EXJ; clear - HRpos; nia).
  assert (EM2 : M2 = 4 * p4 (S m)).
  { unfold M2. replace (m + 2)%nat with (S (S m)) by (clear; lia). apply p4S. }
  set (En := Tv wf + N.of_nat u + 4) in *.
  set (eb := 94 * X + En - M2).
  assert (TW1 : Tv W1 + M2 = 32 * X + Tv wf).
  { rewrite EW1. cbn [Tv tdg]. rewrite length_app, repeat_length, LWf, Tv_app, LWf.
    replace (S (n - 1 - m + S m)) with (S n) by (clear - Ha1n; lia).
    pose proof (Tv_repA (n - 1 - m)) as HT.
    assert (E1 : p4 (S n) = p4 (S m) * p4 (S (n - 1 - m))) by (rewrite <- p4_add; f_equal; clear - Ha1n; lia).
    assert (E3 : p4 (S m) * Tv (repeat pA (n - 1 - m)) + 4 * p4 (S m) = 16 * X) by (rewrite <- EX16, E1, <- HT; ring).
    rewrite EM2, EX16. clear - E3. lia. }
  assert (Eeb : eb + (6 * LpN (n - 2) - N.of_nat u) = Tv W1 + hvO (S n) 0 + 2).
  { unfold hvO. rewrite N.sub_0_r, N.mul_1_l, EX64. clear - TW1 EL2 Hu3 HM2 HPJX. unfold eb, En in *. lia. }
  assert (Hb4 : eb mod 4 = 0).
  { pose proof (N.div_mod En 4 ltac:(clear; lia)) as E1. rewrite HEn4, N.add_0_r in E1.
    assert (E2 : X = 4 * p4 (n - 1 - 1)) by (unfold X; rewrite <- p4S; f_equal; clear - HP2; unfold n; lia).
    replace eb with ((94 * p4 (n - 1 - 1) + En / 4 - p4 (S m)) * 4).
    - apply N.Div0.mod_mul.
    - unfold eb. clear - E1 E2 EM2. lia. }
  assert (Hblo : p4 (n - 1) <= eb) by (change (X <= eb); clear - HM2 HPJX; unfold eb; lia).
  assert (Hbhi : eb < 2 * p4 (S (S n))) by (rewrite EX64; clear - HEnJ HPJX; unfold eb; lia).
  assert (Elow : lowW eb j = lowW ((En + PJ - M2) mod PJ) j).
  { rewrite (lowW_mod eb j), (lowW_mod ((En + PJ - M2) mod PJ) j). f_equal.
    change (4 ^ N.of_nat (S j)) with PJ. rewrite N.Div0.mod_mod.
    assert (E5 : (94 * R - 1) * PJ + PJ = 94 * (PJ * R)).
    { set (k := 94 * R - 1). assert (Ek : 94 * R = k + 1) by (unfold k; clear - HRpos; lia).
      rewrite (N.mul_comm PJ R), N.mul_assoc, Ek. ring. }
    replace eb with (En + PJ - M2 + (94 * R - 1) * PJ) by (unfold eb; rewrite EXJ; set (K := (94 * R - 1) * PJ) in *; set (Y := PJ * R) in *; clearbody K Y; clear - E5 HM2; lia).
    apply N.Div0.mod_add. }
  rewrite <- Elow in Hokw, Hcrit.
  assert (Eeb' : Tv W1 + hvO (S n) 0 + 2 - (6 * LpN (n - 2) - N.of_nat u) = eb) by (clear - Eeb; lia).
  rewrite Ew, wsplit_app, ER0, EU. rewrite Eeb'. split; [|reflexivity].
  spl 25%nat.
  - apply Nat.leb_le. exact HP2.
  - apply N.eqb_eq. exact HY4.
  - apply N.ltb_lt. exact HYn.
  - apply okW_okb'. exact HokwJ.
  - apply NF_nfb'. exact HN0.
  - apply okW_okb'. exact Hok0.
  - apply Nat.eqb_eq. exact Hl0.
  - apply N.leb_le. exact Hur3.
  - apply Nat.leb_le. exact Hk0.
  - apply Nat.leb_le. exact Hk0j.
  - apply Nat.leb_le. exact Hk0n.
  - apply N.leb_le. exact Hsz.
  - reflexivity.
  - apply N.leb_le. exact Hr1'.
  - apply N.ltb_lt. exact Hr1.
  - apply Z.eqb_eq. exact EEv.
  - apply NF_nfb'. exact HN1.
  - apply okW_okb'. exact Hok1.
  - apply Nat.eqb_eq. exact Hl1.
  - apply N.leb_le. exact Hu3.
  - apply N.leb_le. clear - Eeb. lia.
  - apply N.eqb_eq. exact Hb4.
  - apply N.leb_le. exact Hblo.
  - apply N.ltb_lt. exact Hbhi.
  - apply okW_okb'. exact Hokw.
  - apply N.leb_le. exact Hcrit.
Qed.
Theorem certW_F2B P Yg q0 Q s a1 m t2 k0 j : certWB P Yg q0 Q s a1 m t2 k0 j = true ->
  certF2B P Yg (krw Yg q0 Q s) k0 j 0 (r1W P a1) (k2w a1 t2) = true.
Proof. intro H. exact (proj1 (certW_F2 _ _ _ _ _ _ _ _ _ _ H)). Qed.
Theorem certW_ok P rho gbc Yg q0 Q s a1 m t2 k0 j c Yd : certWB P Yg q0 Q s a1 m t2 k0 j = true ->
  rho <= LpN (S P) - 1 -> 3 <= gbc ->
  (Z.of_N Yg = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) + 2)%Z ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  exists ct sf inc hf wf, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P (ebW P a1 m t2).
Proof.
  intros H Hr Hg EY Ed EYd. destruct (certW_F2 _ _ _ _ _ _ _ _ _ _ H) as [C <-]. exact (certF2_ok P rho gbc Yg _ k0 j 0 _ _ c Yd C Hr Hg EY Ed EYd).
Qed.
End lin3e68_cert.

Module lin3e68_child.
Import lin3t_round lin3b1_jump lin3m3_child lin3e19_cert lin3r13_psi lin3e19_land lin3e31_child lin3e68_cert.
Local Open Scope N_scope.
Theorem certW_dec P rho gbc Yg q0 Q s a1 m t2 k0 j : debB P = true -> certWB P Yg q0 Q s a1 m t2 k0 j = true ->
  rho <= LpN (S P) - 1 -> 3 <= gbc ->
  (Z.of_N Yg = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) + 2)%Z ->
  exists ct sf inc hf wf, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, debc P) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P (ebW P a1 m t2).
Proof.
  intros Hd H Hr Hg EY. destruct (debB_spec P Hd) as (Yd & Ed & EYd).
  exact (certW_ok P rho gbc Yg q0 Q s a1 m t2 k0 j _ Yd H Hr Hg EY Ed EYd).
Qed.
Local Open Scope Z_scope.
End lin3e68_child.

Module lin3e68_even.
Import lin3e55_aoff lin3e55_off.
Local Open Scope N_scope.
Definition YzE (q M : nat) (h T0 : Z) (g : N) : Z := (EvEo q M h T0 - (Z.of_N g - 4) + 2)%Z.
Definition YzF (M q : nat) (G g : N) : Z := (YF M q G g + 2)%Z.
End lin3e68_even.

Module lin3e70_child.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3m3_child lin3e13_turn
 lin3e16_child lin3e19_cert lin3r13_psi lin3s7_blk lin3e15_psi lin3e17_ddj lin3e22_fam lin3e19_land lin3e29_pass lin3e65_child lin3e67_pre
 lin3e68_cert lin3e68_child lin3e68_even lin3e9_unit lin3e17_word lin3e17_abs lin3e17_val lin3m2_ahalf lin3e22_aend lin3e55_aoff lin3e55_off
 lin3d18_frame.
Local Open Scope N_scope.
Theorem aoff_childUN q M hb w G (n : nat) g q0 Q s a1 m t2 k0c j (gs : nat) lb K0 R : (1 <= q)%nat -> (3 <= M + q)%nat ->
  let P := (M + q + 2)%nat in
  AOffOut q M hb w G n g (ls lb K0) (lin3m2_ahalf.WOv (S P) *> [S0]^^gs *> R) ->
  debB P = true ->
  let Yz := YzE q M (Z.of_nat (hdd hb)) (Ev w - Z.of_N (G - 2)) g in
  (0 <= Yz)%Z -> 7 <= g ->
  certWB P (Z.to_N Yz) q0 Q s a1 m t2 k0c j = true ->
  (debc P <= gs)%nat ->
  (Z.of_nat (debc P) + Uout P + Kd P + 4 <= Z.of_nat gs)%Z ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (2 * P + 3))%nat /\
    (15 * (UO (2 * P + 3) t1 (N.to_nat sf) - cO (2 * P + 3) 0) = UcR P (Yz - 4 * Z.of_nat (S P) - 10) 4)%Z /\
    (3 * (Z.of_nat nf + 3 * Z.of_N sf) =
       3 * (UO (2 * P + 3) t1 (N.to_nat sf) - cO (2 * P + 3) 0)
       + 3 * (Z.of_nat n + Z.of_N (cellsW w) + Z.of_N (absQ G (dtsN q)) + Z.of_nat (hdd hb))
       + 3 * (Z.of_N g - 4) + 2 * FF P + 30 * Z.of_nat P + 118)%Z /\
    (Z.of_nat gf = Z.of_nat gs - Z.of_nat (debc P) - Uout P - Kd P - 4)%Z /\
    cfgR (ls lb K0) n (reg hb w)
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN q))
         (Dd *> [S0]^^(N.to_nat g) *> lin3m2_ahalf.WOv (S P) *> [S0]^^gs *> R))
    -[tm]->+
    cfgR (ls lb K0) nf (enc (phiO (2 * P + 3) (N.to_nat sf))) (tc t1 *> [S0]^^gf *> R).
Proof.
  intros Hq HMq P HA Hdeb Yz HY0 Hg HC Hcg Hroom.
  destruct HA as (u & nE & Hu & Lu & HE & EZ & EQ & R1).
  destruct (aoff_value q M hb w u G n nE Hq HMq Hu Lu HE EZ EQ) as (EE & _).
  assert (LE : length (wEof hb u) = S P) by (rewrite wE_length, Lu; unfold P; lia).
  replace (M + q + 3)%nat with (S P) in R1 by (unfold P; lia).
  pose proof (cE_cellsW (S P) _ HE LE) as EcE.
  set (rho := idx (wEof hb u)) in *.
  destruct (okG_blk _ HE) as (_ & Hlt & _). rewrite LE in Hlt. fold rho in Hlt.
  pose proof (psiE_G (S P) _ HE LE) as EP. fold rho in EP. rewrite EE in EP.
  set (c := debc P) in *.
  assert (EY : (Z.of_N (Z.to_N Yz) = psi (FE (S P) tE) rho - Z.of_N (g - 4) + (4 * Z.of_nat (S P) + 8) + 2)%Z).
  { rewrite Z2N.id by exact HY0. rewrite EP. unfold Yz, YzE. lia. }
  destruct (certW_dec P rho (g - 4) (Z.to_N Yz) q0 Q s a1 m t2 k0c j Hdeb HC ltac:(lia) ltac:(lia) EY)
    as (ct & sf & inc & hf & wf & Ech & HSf & EV).
  fold c in Ech.
  destruct (OSt_facts _ _ _ _ HSf) as (HsL & _).
  destruct (child_UV P rho (g - 4) ct _ sf 4 inc c (N.to_nat nE) Ech HsL) as (_ & EU & EN).
  assert (HsL' : (N.to_nat sf <= 2 * Lp (2 * P + 3))%nat) by (rewrite LpN_eq in HsL; lia).
  set (gf := Z.to_nat (Z.of_nat gs - Z.of_nat c - Uout P - Kd P - 4)).
  exists sf, (N.to_nat inc + N.to_nat nE)%nat, gf.
  split; [exact HsL'|]. split; [|split; [|split]].
  - rewrite EU. f_equal. rewrite Z2N.id in EY by exact HY0. lia.
  - rewrite (Vreg_cO (2 * P + 3) _ _ HsL') in EN. rewrite EcE in EN.
    change (Z.of_nat 4) with 4%Z in EN.
    set (UU := UO (2 * P + 3) lin3t_round.t1 (N.to_nat sf)) in *. set (CO := cO (2 * P + 3) 0) in *.
    set (FFv := FF P) in *. set (aq := absQ G (dtsN q)) in *.
    set (cwv := cellsW w) in *. set (cwe := cellsW (wEof hb u)) in *.
    clearbody UU CO FFv aq cwv cwe. clear - EN EQ Hg. lia.
  - unfold gf; lia.
  - eapply progress_trans; [exact R1|].
    rewrite WOv_D7.
    replace gs with (c + (gs - c))%nat at 1 by (clear - Hcg Hg c;lia).
    rewrite <- lin3d23_casc.phiON_eq, N2Nat.id.
    apply (childChk_run P rho (g - 4) ct (2 * P + 3) sf 4 inc c lb K0 (N.to_nat nE) (gs - c) gf R Ech); unfold gf; (clear - Hcg Hg Hroom P c;lia).
Qed.
Definition cntE (M q : nat) (G : N) : Z :=
  let t := tailF M q G in (tS t + Z.of_N (tG t) + 4 + qKz (tq t - 1))%Z.
Theorem off_childUN M q k0 jw1 jw G g q0 Q s a1 m t2 k0c j (gs : nat) lb K0 R :
  offAllB M q k0 jw1 jw G g = true ->
  let P := (M + q + 2)%nat in
  debB P = true -> (0 <= YzF M q G g)%Z -> 7 <= g ->
  certWB P (Z.to_N (YzF M q G g)) q0 Q s a1 m t2 k0c j = true ->
  (debc P <= gs)%nat ->
  (Z.of_nat (debc P) + Uout P + Kd P + 4 <= Z.of_nat gs)%Z ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (2 * P + 3))%nat /\
    (15 * (UO (2 * P + 3) t1 (N.to_nat sf) - cO (2 * P + 3) 0) = UcR P (YzF M q G g - 4 * Z.of_nat (S P) - 10) 4)%Z /\
    (3 * (Z.of_nat nf + 3 * Z.of_N sf) =
       3 * (UO (2 * P + 3) t1 (N.to_nat sf) - cO (2 * P + 3) 0) + 3 * cntE M q G
       + 3 * (Z.of_N g - 4) + 2 * FF P + 30 * Z.of_nat P + 118)%Z /\
    (Z.of_nat gf = Z.of_nat gs - Z.of_nat (debc P) - Uout P - Kd P - 4)%Z /\
    cfgR (ls lb K0) 2 (enc (phiO M (lin3d44_partial.fresh M)))
      (tc t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc (q - 1))
         (Dd *> [S0]^^(N.to_nat g) *> lin3m2_ahalf.WOv (S P) *> [S0]^^gs *> R))
    -[tm]->+
    cfgR (ls lb K0) nf (enc (phiO (2 * P + 3) (N.to_nat sf))) (tc t1 *> [S0]^^gf *> R).
Proof.
  intros H P Hdeb HY0 Hg HC Hcg Hroom.
  destruct (offAll_tail M q k0 jw1 jw G g H) as ((w' & n' & Hw' & Lw' & H1' & ET & ES & RT) & EMq & Hq' & HO).
  assert (HM : (1 <= M)%nat /\ (2 <= q)%nat).
  { unfold offAllB in H. cbv zeta in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H _].
    apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1, H2. split; assumption. }
  destruct HM as [HM Hq].
  set (t := tailF M q G) in *.
  pose proof (offB_ok _ _ _ _ _ _ _ HO true w' n' (ls lb K0) (lin3m2_ahalf.WOv (S P) *> [S0]^^gs *> R) Hw' Lw' H1' ET) as HA.
  assert (EP : (tM t + tq t + 2 = P)%nat) by (unfold P; lia).
  rewrite <- EP in HA.
  pose proof (aoff_childUN (tq t) (tM t) true w' (tG t) n' g q0 Q s a1 m t2 k0c j gs lb K0 R Hq' ltac:(lia) HA) as HC2.
  cbv zeta in HC2. rewrite EP in HC2.
  change (Z.of_nat (hdd true)) with 0%Z in HC2. rewrite ET in HC2.
  assert (EYz : YzE (tq t) (tM t) 0 (tT t) g = YzF M q G g).
  { unfold YzE, YzF, YF, EvEF. cbv zeta. fold t. reflexivity. }
  rewrite EYz in HC2.
  destruct (HC2 Hdeb HY0 Hg HC Hcg Hroom) as (sf & nf & gf & HsL & EU & EN & Egf & Rn).
  exists sf, nf, gf. split; [exact HsL|]. split; [exact EU|]. split; [|split; [exact Egf|]].
  - rewrite EN. rewrite (absQ_G (tq t) _ Hq'). unfold cntE. cbv zeta. fold t. rewrite <- qKz_eq.
    set (UU := UO (2 * P + 3) lin3t_round.t1 (N.to_nat sf)) in *. set (CO := cO (2 * P + 3) 0) in *.
    clearbody UU CO. clear - ES. lia.
  - destruct (fresh_reg M HM) as (ER & _). rewrite ER.
    replace (lin3d32_climb.hc (q - 1)) with (map N.to_nat (dtsN q)).
    2: { rewrite <- hc_dts. f_equal. f_equal. lia. }
    eapply evstep_progress_trans; [exact (RT (ls lb K0) _)|]. exact Rn.
Qed.
End lin3e70_child.

Module lin3e70_pre.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death lin3d28_dd
 lin3d24_leftend lin3d38_level0 lin3m2_ahalf lin3m2_reent lin3m3_reent lin3m3_beven lin3d42_bend lin3e23_body lin3e23_end lin3e25_body lin3e25_stop
 lin3e55_reent lin3e55_even.
Section PreE.
Variable p : nat.
Hypothesis Hp : 3 <= p.
Variables (KAc KBc : list nat) (gA0 gB0 NA NB : nat).
Hypothesis HKA : Forall (le 2) KAc.
Hypothesis HKB : Forall (le 2) KBc.
Local Notation eA := (eA p gA0 gB0).
Local Notation eB := (eB p gA0 gB0).
Local Notation mA := (mA p gA0 gB0).
Local Notation mB := (mB p gA0 gB0).
Local Notation HA := (HA p gA0 gB0).
Local Notation HB := (HB p gA0 gB0).
Local Notation gd := (gd p).
Local Notation fresh := lin3d44_partial.fresh.
Local Notation hc := lin3d32_climb.hc.
Variable k : nat.
Hypothesis Hk : 2 <= k.
Hypothesis MA : MemoAf p KAc KBc gA0 NA.
Hypothesis MB : MemoBf p KAc KBc gA0 gB0 NB.
Variables (Gs : N) (e : Z) (GB : N).
Let mR : nat := mRe (S p) e (6 * Lp p).
Local Notation LAk := (lin3e55_even.LA p KAc gA0 gB0 k).
Hypothesis HAff : forall i, i < k -> mOK (S p) (eA i) (HA i).
Hypothesis HGs : Z.of_N Gs = (Uout (S p) + eA k)%Z.
Hypothesis HNB : NB <= HB 0.
Hypothesis HBa : forall i, i < k - 1 -> mOK p (eB i) (HB i).
Hypothesis HBs : mOK p (eB (k - 1)) (S mR).
Hypothesis HGB : Z.of_N GB = (Uout p + stepm p (eB (k - 1)) (S mR))%Z.
Hypothesis HNA : NA <= HA 0.
Definition MidE (e2 st3 : Z) (X : side) : Q * tape :=
  lin3w_wipe.CHr 0inf (dstk (map mB (seq 0 k)) ++ KBc ++ KA) (repeat Tp (S (lin3d42_bend.mshedB p 2)))
    ([S0] *> trainR (map S (lin3s2_train.mmem (p - 1) e2 :: Mdeath (p - 1) 2))
       (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^(Z.to_nat (st3 - Kd (p - 1))) *> X))).
Definition ReCfg (st2 : Z) (Fb2 : nat) (X : side) : Q * tape :=
  cfgR (ls LAk [2; 3 + mR]) 2 (enc (phiO (S (S p)) (fresh (S (S p)))))
    (tc t1 *> [S0]^^(Z.to_nat (Uout (S (S p)) + st2)) *> trainR (hc (p - 1)) (Dd *> [S0]^^Fb2 *> X)).
Lemma seq_k : seq 0 k = O :: seq 1 (k - 1).
Proof. destruct k as [|k']; [lia|]. cbn [seq]. f_equal. f_equal. lia. Qed.
Lemma hd_k h : hd O (map HB (seq 0 (k - 1)) ++ [S mR; h]) = HB 0.
Proof. destruct k as [|[|k']]; try lia. reflexivity. Qed.
Lemma bhalfE (h : nat) (e2 st3 : Z) X : Fin X -> bevenChk p GB (N.of_nat h) = Some (e2, st3) ->
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X)) -[tm]->+ MidE e2 st3 X.
Proof.
  intros HX HBE.
  assert (W4 : Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X)) -[tm]->*
               cfgR (ls 0inf (KBc ++ KA)) 2 (enc (phiO p (2 * Lp p - 2)))
                 (tc t1 *> [S0]^^gB0 *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X)).
  { pose proof (hd_k h) as Eh.
    destruct (map HB (seq 0 (k - 1)) ++ [S mR; h]) as [|h0 T] eqn:EL.
    - destruct (map HB (seq 0 (k - 1))); discriminate.
    - cbn [hd] in Eh. subst h0. cbn [trainR]. exact (MB (HB 0) (trainR T X) (Fin_trainR T _ HX) HNB). }
  pose proof (walk_seq p ltac:(lia) eB HB (eB_S p gA0 gB0) (k - 1) (S mR) (ls 0inf (KBc ++ KA)) (trainR [h] X) HBa HBs) as W5.
  rewrite <- (gB0_eq p ltac:(lia) gA0 gB0) in W5.
  replace (S (k - 1)) with k in W5 by lia.
  change (map (fun i => lin3s2_train.mmem p (eB i)) (seq 0 k)) with (map mB (seq 0 k)) in W5.
  rewrite <- ls_app', <- trainR_app, <- app_assoc in W5. cbn [app] in W5.
  destruct (beven_run p GB (N.of_nat h) e2 st3 (ls 0inf (dstk (map mB (seq 0 k)) ++ KBc ++ KA)) 2 X HBE)
    as (p' & EP & Hp' & Ee2 & Est3 & HKd & W6).
  assert (EP1 : S p' = p - 1) by lia. rewrite EP1 in W6.
  rewrite Nat2N.id in W6.
  replace (N.to_nat GB) with (Z.to_nat (Uout p + stepm p (eB (k - 1)) (S mR))) in W6 by lia.
  cbn [trainR] in W5.
  eapply evstep_progress_trans; [exact W4|].
  eapply evstep_progress_trans; [exact W5|].
  exact W6.
Qed.
Lemma ahalfE (e2 st3 st2 : Z) X : Fin X ->
  reentChk (S p) Gs (6 * LpN p) (N.of_nat (S (lin3s2_train.mmem (p - 1) e2))) = Some (e, st2) ->
  MidE e2 st3 X -[tm]->+ ReCfg st2 (Z.to_nat (st3 - Kd (p - 1))) X.
Proof.
  intros HX HR2.
  pose proof seq_k as Eseq.
  unfold MidE. set (Fb2 := Z.to_nat (st3 - Kd (p - 1))). set (hM := S (lin3s2_train.mmem (p - 1) e2)) in *.
  set (Y := trainR (hc (p - 1)) (Dd *> [S0]^^Fb2 *> X)).
  assert (EY : [S0] *> trainR (map S (lin3s2_train.mmem (p - 1) e2 :: Mdeath (p - 1) 2))
                 (mk6 *> rs (tl0 (repeat Tp 7)) (Ddeath *> [S0]^^Fb2 *> X)) = [S0] *> trainR [hM] Y).
  { cbn [map trainR]. rewrite (rs_tl0_rep 6). change Ddeath with Dd. rewrite death_tail. reflexivity. }
  rewrite EY. rewrite Eseq. cbn [map].
  pose proof (ret_debris KBc (mB 0) (map mB (seq 1 (k - 1))) (lin3d42_bend.mshedB p 2) ([S0] *> trainR [hM] Y) HKB) as W7.
  rewrite mshedB_2 in W7 |- *.
  assert (Egd : 1 <= gd) by (unfold lin3e23_body.gd; pose proof (Lp_pos1 p); lia).
  change (6 * Lp p) with gd in W7 |- *.
  rewrite trainR_snoc0 in W7 by exact Egd.
  assert (HY : Fin (trainR (map S (map mB (seq 1 (k - 1))) ++ [gd]) (trainR [hM] Y))).
  { apply Fin_trainR, Fin_trainR, Fin_trainR, Fin_app, Fin_pow, HX. }
  pose proof (MA (HA 0) _ HY HNA) as W8.
  pose proof (walkA p Hp KAc gA0 gB0 k ltac:(lia) (trainR [gd; hM] Y) HAff) as W9.
  rewrite Eseq in W9. cbn [map trainR] in W9.
  rewrite (map_map mB S) in W7, W8.
  change (fun i => S (mB i)) with HA in W7, W8.
  change (S (mB 0)) with (HA 0) in W7.
  rewrite trainR_app in W7, W8. cbn [trainR] in W7, W8.
  destruct (reent_run (S p) Gs (6 * LpN p) (N.of_nat hM) e st2 LAk Y ltac:(lia) HR2) as (Ee & Est & Hst & W10).
  rewrite LpN_nat6, Nat2N.id in W10. fold mR in W10.
  replace (N.to_nat Gs) with (Z.to_nat (Uout (S p) + eA k)) in W10 by lia.
  change (6 * Lp p) with gd in W10. cbn [trainR] in W10.
  unfold ReCfg. fold Y.
  eapply progress_evstep_trans; [exact W7|].
  eapply evstep_trans; [exact W8|].
  eapply evstep_trans; [exact W9|].
  apply progress_evstep. exact W10.
Qed.
Definition K1E : list nat := [2; 3 + mR] ++ dstk (map mA (seq 0 k)).
Lemma K1E_dstk : K1E = dstk (mA 0 :: (map mA (seq 1 (k - 1)) ++ [mR])).
Proof. unfold K1E. rewrite <- dstk_snoc', seq_k. reflexivity. Qed.
Lemma retS_K1E (h : nat) X :
  retS (K1E ++ KAc) ([S0]^^h *> X) = retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X).
Proof.
  rewrite K1E_dstk, retS_app, retS_dstk. cbn [gtr]. rewrite gtr_train.
  rewrite map_app, (seq_map_shift mA (k - 1)), map_map. cbn [map]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma ret_K1E (n : nat) X :
  lin3w_wipe.CHr 0inf (K1E ++ KAc ++ KA) (repeat Tp (S n)) X -[tm]->+
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; n]) X)).
Proof.
  rewrite K1E_dstk.
  pose proof (ret_debris KAc (mA 0) (map mA (seq 1 (k - 1)) ++ [mR]) n X HKA) as W3.
  assert (ET : map S (map mA (seq 1 (k - 1)) ++ [mR]) ++ [n] = map HB (seq 0 (k - 1)) ++ [S mR; n]).
  { rewrite map_app, (seq_map_shift mA (k - 1)), map_map. cbn [map]. rewrite <- app_assoc. reflexivity. }
  rewrite ET in W3. exact W3.
Qed.
Lemma halfE (h : nat) (e2 st3 st2 : Z) X : Fin X -> bevenChk p GB (N.of_nat h) = Some (e2, st3) ->
  reentChk (S p) Gs (6 * LpN p) (N.of_nat (S (lin3s2_train.mmem (p - 1) e2))) = Some (e, st2) ->
  Barr0 (retS KAc ([S0]^^(S (mA 0)) *> trainR (map HB (seq 0 (k - 1)) ++ [S mR; h]) X)) -[tm]->+
  ReCfg st2 (Z.to_nat (st3 - Kd (p - 1))) X.
Proof.
  intros HX HBE HR2.
  eapply progress_trans; [exact (bhalfE h e2 st3 X HX HBE) | exact (ahalfE e2 st3 st2 X HX HR2)].
Qed.
Theorem memo_prefixE (t : nat) (e2 st3a st3b st2 : Z) (a : Z) (g' : nat) (G : nat) X : Fin X -> 3 <= t ->
  bevenChk p GB (N.of_nat (t - 2)) = Some (e2, st3a) ->
  reentChk (S p) Gs (6 * LpN p) (N.of_nat (S (lin3s2_train.mmem (p - 1) e2))) = Some (e, st2) ->
  OffOvf (S (S p)) (hc (p - 1)) (2 * p + 5) (Z.to_N (Uout (S (S p)) + st2)) (Z.to_N (st3a - Kd (p - 1))) a g' ->
  (5 <= a)%Z ->
  bevenChk p GB (Z.to_N (a - 2)) = Some (e2, st3b) ->
  Barr0 (retS ([2; t] ++ K1E ++ KAc) ([S0]^^G *> X)) -[tm]->+
  ReCfg st2 (Z.to_nat (st3b - Kd (p - 1))) (WOv (2 * p + 5) *> [S0]^^g' *> mk6 *> [S0]^^G *> X).
Proof.
  intros HX Ht HBE1 HR2 HO Ha HBE2.
  set (X1 := mk6 *> [S0]^^G *> X).
  assert (HX1 : Fin X1) by (apply (Fin_app mk6), Fin_pow, HX).
  set (X2 := WOv (2 * p + 5) *> [S0]^^g' *> X1).
  assert (HX2 : Fin X2) by (apply Fin_app, Fin_pow, HX1).
  assert (E0 : retS ([2; t] ++ K1E ++ KAc) ([S0]^^G *> X) = retS (K1E ++ KAc) ([S0]^^(t - 2) *> X1)).
  { reflexivity. }
  rewrite E0, retS_K1E.
  eapply progress_trans; [exact (halfE (t - 2) e2 st3a st2 X1 HX1 HBE1 HR2)|].
  unfold ReCfg at 1.
  destruct (HO 0inf (K1E ++ KAc ++ KA) X1) as (rho & nE & Ea & W2).
  rewrite !Z_N_nat in W2. fold X2 in W2.
  assert (EL : ls LAk [2; 3 + mR] = ls 0inf (K1E ++ KAc ++ KA)).
  { unfold lin3e55_even.LA, K1E. rewrite <- ls_app', <- app_assoc. reflexivity. }
  rewrite EL.
  eapply progress_trans; [exact W2|].
  set (n3 := Z.to_nat (a - 2)).
  assert (En : 3 + (3 * rho + nE) = n3) by (unfold n3; lia).
  rewrite En.
  eapply progress_trans; [exact (ret_K1E n3 X2)|].
  replace (Z.to_N (a - 2)) with (N.of_nat n3) in HBE2 by (unfold n3; lia).
  exact (halfE n3 e2 st3b st2 X2 HX2 HBE2 HR2).
Qed.
End PreE.
End lin3e70_pre.

Module lin3e70_chk.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d24_leftend lin3d25_comp lin3d25_train lin3d25_window lin3d26_debris lin3d28_dd
 lin3d38_level0 lin3e16_child lin3e19_cert lin3m2_ahalf lin3m2_reent lin3m3_reent lin3m3_beven lin3e0_fastphi lin3e23_body lin3e23_seq lin3e25_body
 lin3d18_frame lin3e55_even lin3e55_off lin3e55_chk lin3e65_child lin3e68_cert lin3e68_even lin3e70_pre lin3e70_child.
Definition isS {A} (o : option A) : bool := match o with Some _ => true | None => false end.
Record EWit := mkEW { ek0 : nat; ej1 : nat; ejw : nat; eq0 : nat; eQ : nat; es : N; ea1 : nat; em : nat; et2 : nat; ek0c : nat; ej : nat }.
Section Chk.
Variables (p : nat) (c : cst) (k : nat) (gA0 gB0 NA NB : Z) (W : EWit).
Local Open Scope Z_scope.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Local Notation M2 := (S (S p)).
Definition eE : Z := Z.of_N (GsF p c k gA0 gB0) - UoN (S p).
Definition mRE : Z := mRzF p eE.
Definition GBE : N := GBF p c k gA0 gB0 eE.
Definition e2E : Z := Z.of_N GBE - UoN p - lin3m2_rcfg.KturnF (p - 1).
Definition st3E (h : N) : Z := lin3s2_train.stepZ (UoN (p - 1)) (lin3d39_inst.cAN (p - 1)) (lin3s2_train.pw2 (p - 1)) e2E h.
Definition hME : N := Z.to_N (hMzF p e2E).
Definition st2E : Z :=
  lin3s2_train.stepZ (UoN M2) (lin3d39_inst.cAN M2) (lin3s2_train.pw2 M2) (cstepN (S p) eE (6 * LpF p)) hME.
Definition G2E : N := G1F p st2E.
Definition KdmE : Z := lin3s6_kd.KdC (p - 1).
Definition FbT (h : N) : N := Z.to_N (st3E h - KdmE).
Definition bevB (h : N) : bool :=
  Nat.leb 3 p && (0 <=? e2E + UoN (p - 1)) && (e2E <=? - TN (p - 1)) && Z.even e2E && (0 <=? st3E h + UoN (p - 1)) &&
  (KdmE <=? st3E h).
Definition aE : Z := aF M2 p G2E.
Definition hbE : N := Z.to_N (aE - 2).
Definition gsE (t : N) : Z := gF M2 p G2E (FbT (t - 2)).
Definition YzL : Z := YzF M2 p G2E (FbT hbE).
Definition evC : bool :=
  Nat.leb 3 p && Nat.leb 2 k && (0 <=? gA0) && (0 <=? gB0) && cstOK p c && affL p c k (gA0 - cUA c) (gB0 - cUB c) &&
  isS (reentChk (S p) (GsF p c k gA0 gB0) (6 * LpF p) hME) && (0 <=? mRE) &&
  (NB <=? WA p - cCA c - 3 * zA p c gA0 gB0 1) && (0 <=? eBpF p c k gA0 gB0 eE + cUB c) &&
  (0 <=? mmemZ (p - 1) e2E) && (NA <=? WB p - cCB c - 3 * zB p c gA0 gB0 0) && (5 <=? aE) &&
  bevB hbE.
Definition evT (t : N) : bool :=
  (3 <=? t)%N && bevB (t - 2) && offAllB M2 p (ek0 W) (ej1 W) (ejw W) G2E (FbT (t - 2)) &&
  ovfB M2 p G2E (FbT (t - 2)).
Definition chC : bool :=
  offAllB M2 p (ek0 W) (ej1 W) (ejw W) G2E (FbT hbE) && debB (2 * p + 4) && (0 <=? YzL) && (7 <=? FbT hbE)%N &&
  certWB (2 * p + 4) (Z.to_N YzL) (eq0 W) (eQ W) (es W) (ea1 W) (em W) (et2 W) (ek0c W) (ej W).
Definition roomE (t : N) : bool :=
  (Z.of_nat (debc (2 * p + 4)) + lin3e16_chk.U16c (2 * p + 4) 4 <=? gsE t) && (Z.of_nat (debc (2 * p + 4)) <=? gsE t).
Definition tpE15 : Z :=
  15 * (cO (4 * p + 11) 0 + Z.of_nat (debc (2 * p + 4)) + lin3e16_chk.U16c (2 * p + 4) 4 + 4 + lifeF M2 p G2E
        + Z.of_nat (lin3m3_ovf.cOvN (M2 + p + 3)) + KdmE - st3E 0 + 2)
  + UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4.
Definition N15E : Z :=
  UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4
  + 5 * (3 * cntE M2 p G2E + 3 * (Z.of_N (FbT hbE) - 4) + 2 * FF (2 * p + 4) + 60 * Z.of_nat p + 238).
Definition K1Z : list nat := [2%nat; (3 + Z.to_nat mRE)%nat] ++ dstk (map (mA p gAn gBn) (seq 0 k)).
Lemma isS_some {A} (o : option A) : isS o = true -> exists x, o = Some x.
Proof. destruct o as [x|]; [intros _; exists x; reflexivity | discriminate]. Qed.
Lemma st3E_aff h : st3E h = st3E 0 + Z.of_N h.
Proof. unfold st3E, lin3s2_train.stepZ. lia. Qed.
Lemma reentE_val e st : reentChk (S p) (GsF p c k gA0 gB0) (6 * LpF p) hME = Some (e, st) -> e = eE /\ st = st2E.
Proof. intro H. destruct (reentChk_val _ _ _ _ _ _ H) as [E1 E2]. split; [exact E1 | exact E2]. Qed.
Lemma KdmE_eq : KdmE = lin3m2_rcfg.KdF (p - 1).
Proof. unfold KdmE. apply lin3s6_kd.KdC_eq. Qed.
Lemma FbT_eq h : FbT h = Fb2F p (st3E h).
Proof. unfold FbT, Fb2F. rewrite KdmE_eq. reflexivity. Qed.
Lemma bevB_ok h : bevB h = true -> bevenChk p GBE h = Some (e2E, st3E h) /\ KdmE <= st3E h.
Proof.
  intro H. split.
  - unfold bevB in H. rewrite KdmE_eq in H. unfold bevenChk. cbv zeta.
    fold e2E. fold (st3E h). rewrite H. reflexivity.
  - unfold bevB in H. apply andb_prop in H as [_ H]. apply Z.leb_le in H. exact H.
Qed.
Lemma reentChk_pos P G H0 H1 e st : reentChk P G H0 H1 = Some (e, st) -> 0 <= st + UoN (S P).
Proof.
  unfold reentChk. cbv zeta. match goal with |- match ?x with _ => _ end = _ -> _ => destruct x end; [|discriminate].
  destruct (_ && _ && _)%bool eqn:Eb; [|discriminate]. intro E. injection E as _ <-.
  apply andb_prop in Eb as [_ Eb]. apply Z.leb_le in Eb. exact Eb.
Qed.
Lemma evC_facts : evC = true ->
  (3 <= p)%nat /\ (2 <= k)%nat /\ 0 <= gA0 /\ 0 <= gB0 /\ cstOK p c = true /\ affL p c k (gA0 - cUA c) (gB0 - cUB c) = true /\
  0 <= mRE /\ 0 <= eBpF p c k gA0 gB0 eE + cUB c /\ 0 <= mmemZ (p - 1) e2E /\
  5 <= aE /\ KdmE <= st3E hbE /\ 0 <= UoN M2 + st2E.
Proof.
  intro H. unfold evC in H. do 13 (apply andb_prop in H as [H ?]).
  repeat match goal with
  | Hx : Nat.leb _ _ = true |- _ => apply Nat.leb_le in Hx
  | Hx : Z.leb _ _ = true |- _ => apply Z.leb_le in Hx
  end.
  match goal with Hx : isS (reentChk _ _ _ _) = true |- _ => apply isS_some in Hx; destruct Hx as [[e' st2] R2] end.
  destruct (reentE_val _ _ R2) as [_ Es1]. subst st2.
  pose proof (reentChk_pos _ _ _ _ _ _ R2) as HS.
  match goal with Hx : bevB _ = true |- _ => destruct (bevB_ok _ Hx) as [_ HKd] end.
  repeat split; try assumption. lia.
Qed.
Variables (KAc KBc : list nat).
Hypothesis HKA : Forall (le 2%nat) KAc.
Hypothesis HKB : Forall (le 2%nat) KBc.
Hypothesis MA : MemoAf p KAc KBc gAn (Z.to_nat NA).
Hypothesis MB : MemoBf p KAc KBc gAn gBn (Z.to_nat NB).
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN.
Theorem memo_stepE (t : N) (G : nat) X : evC = true -> evT t = true -> Fin X ->
  Barr0 (retS ([2%nat; N.to_nat t] ++ K1Z ++ KAc) ([S0]^^G *> X)) -[tm]->+
  cfgR (ls 0inf (K1Z ++ KAc ++ KA)) 2 (enc (phiO M2 (lin3d44_partial.fresh M2)))
    (tc t1 *> [S0]^^(N.to_nat G2E) *> trainR (lin3d32_climb.hc (p - 1))
       (Dd *> [S0]^^(N.to_nat (FbT hbE)) *> WOv (2 * p + 5) *> [S0]^^(Z.to_nat (gsE t)) *> mk6 *> [S0]^^G *> X)).
Proof.
  intros HC0 HT HX. unfold evC in HC0. unfold evT in HT.
  do 13 (apply andb_prop in HC0 as [HC0 ?]). do 3 (apply andb_prop in HT as [HT ?]).
  repeat match goal with
  | H : Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
  | H : Z.leb _ _ = true |- _ => apply Z.leb_le in H
  | H : N.leb _ _ = true |- _ => apply N.leb_le in H
  end.
  match goal with H : cstOK _ _ = true |- _ => rename H into HC end.
  match goal with H : affL _ _ _ _ _ = true |- _ => rename H into HL end.
  match goal with H : isS (reentChk _ _ _ _) = true |- _ => apply isS_some in H; destruct H as [[e' st2] R2] end.
  match goal with H : bevB hbE = true |- _ => destruct (bevB_ok _ H) as [BEb Hst3b] end.
  match goal with H : bevB (t - 2) = true |- _ => destruct (bevB_ok _ H) as [BEa Hst3a] end.
  match goal with H : offAllB _ _ _ _ _ _ _ = true |- _ => rename H into HoA end.
  match goal with H : ovfB _ _ _ _ = true |- _ => rename H into HovA end.
  rename HC0 into Hp3.
  match goal with H : (2 <= k)%nat |- _ => rename H into Hk2 end.
  match goal with H : 0 <= gA0 |- _ => rename H into HgA end.
  match goal with H : 0 <= gB0 |- _ => rename H into HgB end.
  match goal with H : 0 <= mRE |- _ => rename H into HmR0 end.
  match goal with H : 0 <= mmemZ _ _ |- _ => rename H into Hmm0 end.
  match goal with H : 0 <= eBpF _ _ _ _ _ _ + _ |- _ => rename H into HeBp end.
  match goal with H : 5 <= aE |- _ => rename H into Ha5 end.
  match goal with H : NB <= _ |- _ => rename H into HNB end.
  match goal with H : NA <= _ |- _ => rename H into HNA end.
  destruct (reentE_val _ _ R2) as [Ee1 Es1]. subst e' st2.
  assert (Hp1 : (1 <= p)%nat) by lia.
  assert (HAffB : forall i, (i < k)%nat -> affOK p c gA0 gB0 i = true).
  { intros i Hi. exact (affL_ok p c gA0 gB0 Hp1 k O HL i ltac:(lia)). }
  pose proof (z_eq p c gA0 gB0 Hp1 HgA HgB HC k HAffB) as HZ.
  destruct (cstOK_ok p c Hp1 HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  assert (EmR : mRe (S p) eE (6 * Lp p) = Z.to_nat mRE).
  { unfold mRe, mRE, mRzF. rewrite (phiONW2_fresh (S p)) by lia. rewrite (mReN_eq (S p) eE (6 * LpF p)) by lia.
    rewrite LpF_eq, LpN_nat6. reflexivity. }
  destruct (HZ k (le_n k)) as [Ek _].
  destruct (affOK_ok p c gA0 gB0 (k - 1)%nat (HAffB (k - 1)%nat ltac:(lia))) as ((_ & _ & _ & A4) & (B1' & B2' & B3' & _) & _).
  replace (S (k - 1)) with k in A4 by lia.
  destruct (HZ (k - 1)%nat ltac:(lia)) as [_ Ekb].
  assert (EstB : stepm p (eB p gAn gBn (k - 1)) (S (Z.to_nat mRE)) = eBpF p c k gA0 gB0 eE).
  { rewrite stepm_eq, Ekb, ECB. unfold eBpF, WB, muZ. fold mRE. lia. }
  pose proof (memo_prefixE p Hp3 KAc KBc gAn gBn (Z.to_nat NA) (Z.to_nat NB) HKA HKB k Hk2 MA MB
                (GsF p c k gA0 gB0) eE GBE) as HE.
  cbv zeta in HE. unfold ReCfg, K1E, lin3e55_even.LA in HE. rewrite EmR in HE.
  assert (EL : ls (ls 0inf (dstk (map (mA p gAn gBn) (seq 0 k)) ++ KAc ++ KA)) [2%nat; (3 + Z.to_nat mRE)%nat] =
               ls 0inf (K1Z ++ KAc ++ KA)).
  { unfold K1Z. rewrite <- ls_app', <- app_assoc. reflexivity. }
  unfold K1Z.
  specialize (HE ltac:(intros i Hi; destruct (HZ i ltac:(lia)) as [E1 _]; destruct (HZ (S i) ltac:(lia)) as [E2 _];
                        destruct (affOK_ok p c gA0 gB0 i (HAffB i Hi)) as ((A1 & A2 & A3 & A4') & _);
                        unfold mOK; rewrite <- eA_S, E1, E2, ETA, EUA; auto)).
  specialize (HE ltac:(rewrite EUA, Ek; unfold GsF; lia)).
  assert (HNB' : (Z.to_nat NB <= HB p gAn gBn 0)%nat).
  { unfold HB, mA.
    destruct (HZ 1%nat ltac:(clear - Hk2;lia)) as [E1 _].
    destruct (affOK_ok p c gA0 gB0 O (HAffB O ltac:(lia))) as (_ & _ & _ & A5 & _).
    pose proof (mmem_S (S p) (eA p gAn gBn 1)) as HM. rewrite E1, ECA in HM. unfold muZ in HM.
    change (2 ^ Z.of_nat (2 * S p + 3)) with (WA p) in HM. specialize (HM A5). rewrite E1. lia. }
  specialize (HE HNB').
  specialize (HE ltac:(intros i Hi; destruct (HZ i ltac:(clear - Hi Hk2;lia)) as [_ E1]; destruct (HZ (S i) ltac:(clear - Hi Hk2;lia)) as [_ E2];
                        destruct (affOK_ok p c gA0 gB0 i (HAffB i ltac:(clear - Hi Hk2;lia))) as (_ & (A1 & A2 & A3 & A4') & _);
                        unfold mOK; rewrite <- eB_S, E1, E2, ETB, EUB; auto)).
  specialize (HE ltac:(unfold mOK; rewrite EstB, Ekb, ETB, EUB; repeat split; try assumption; lia)).
  specialize (HE ltac:(rewrite EstB, EUB; unfold GBE, GBF; lia)).
  assert (HNA' : (Z.to_nat NA <= HA p gAn gBn 0)%nat).
  { unfold HA, mB. destruct (HZ O ltac:(lia)) as [_ E0].
    destruct (affOK_ok p c gA0 gB0 O (HAffB O ltac:(lia))) as (_ & _ & A5 & _).
    pose proof (mmem_S p (eB p gAn gBn 0)) as HM. rewrite E0, ECB in HM. unfold muZ in HM.
    change (2 ^ Z.of_nat (2 * p + 3)) with (WB p) in HM. specialize (HM A5). rewrite E0. lia. }
  specialize (HE HNA').
  specialize (HE (N.to_nat t) e2E (st3E (t - 2)) (st3E hbE) st2E aE (Z.to_nat (gsE t)) G X HX ltac:(lia)).
  replace (N.of_nat (N.to_nat t - 2)) with (t - 2)%N in HE by lia.
  specialize (HE BEa).
  assert (EhM : N.of_nat (S (lin3s2_train.mmem (p - 1) e2E)) = hME).
  { unfold hME, hMzF. rewrite <- (mmemZ_eq (p - 1) e2E) by lia. lia. }
  rewrite EhM, <- LpF_eq in HE. specialize (HE R2).
  pose proof (offOvf_ok M2 p _ _ _ G2E (FbT (t - 2)) HoA HovA) as HO.
  replace (M2 + p + 3)%nat with (2 * p + 5)%nat in HO by (clear; lia).
  change (gF M2 p G2E (FbT (t - 2))) with (gsE t) in HO. change (aF M2 p G2E) with aE in HO.
  unfold G2E at 1, G1F in HO. rewrite FbT_eq in HO. unfold Fb2F in HO.
  rewrite UoN_eq, lin3m2_rcfg.KdF_eq in HO.
  specialize (HE HO Ha5 BEb).
  rewrite !EL in HE.
  rewrite FbT_eq. unfold G2E, G1F, Fb2F. rewrite UoN_eq, lin3m2_rcfg.KdF_eq, !Z_N_nat.
  exact HE.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN.
Theorem pre_childE (t : N) (G : nat) X : evC = true -> evT t = true -> chC = true -> roomE t = true -> Fin X ->
  exists sf nf gf, (N.to_nat sf <= 2 * Lp (4 * p + 11))%nat /\
    15 * (UO (4 * p + 11) t1 (N.to_nat sf) - cO (4 * p + 11) 0) = UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4 /\
    15 * (Z.of_nat gf - UO (4 * p + 11) t1 (N.to_nat sf)) = 15 * Z.of_N t - tpE15 /\
    15 * (Z.of_nat nf + 3 * Z.of_N sf) = N15E /\
    Barr0 (retS ([2%nat; N.to_nat t] ++ K1Z ++ KAc) ([S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (K1Z ++ KAc ++ KA)) nf (enc (phiO (4 * p + 11) (N.to_nat sf))) (tc t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros HC0 HT HCh HRm HX.
  pose proof (memo_stepE t G X HC0 HT HX) as R1.
  unfold chC in HCh. do 4 (apply andb_prop in HCh as [HCh ?]).
  unfold roomE in HRm. apply andb_prop in HRm as [HR1 HR2].
  apply Z.leb_le in HR1, HR2. rewrite lin3e16_chk.U16c_eq in HR1. change (Z.of_nat 4) with 4 in HR1.
  match goal with H : debB _ = true |- _ => rename H into Hdeb end.
  match goal with H : certWB _ _ _ _ _ _ _ _ _ _ = true |- _ => rename H into HCt end.
  match goal with H : (0 <=? YzL) = true |- _ => apply Z.leb_le in H; rename H into HY0 end.
  match goal with H : (7 <=? _)%N = true |- _ => apply N.leb_le in H; rename H into HF7 end.
  assert (EP : (M2 + p + 2 = 2 * p + 4)%nat) by lia.
  pose proof (off_childUN M2 p (ek0 W) (ej1 W) (ejw W) G2E (FbT hbE) (eq0 W) (eQ W) (es W) (ea1 W) (em W) (et2 W) (ek0c W) (ej W)
                (Z.to_nat (gsE t)) 0inf (K1Z ++ KAc ++ KA) (mk6 *> [S0]^^G *> X) HCh) as HC2.
  cbv zeta in HC2. rewrite EP in HC2. fold YzL in HC2.
  destruct (HC2 Hdeb HY0 HF7 HCt ltac:(lia) ltac:(lia)) as (sf & nf & gf & HsL & EU & EN & Egf & R2).
  replace (2 * (2 * p + 4) + 3)%nat with (4 * p + 11)%nat in * by lia.
  replace (S (2 * p + 4)) with (2 * p + 5)%nat in * by lia.
  exists sf, nf, gf. split; [exact HsL|].
  assert (EU' : 15 * (UO (4 * p + 11) t1 (N.to_nat sf) - cO (4 * p + 11) 0) = UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4).
  { rewrite EU. f_equal. lia. }
  split; [exact EU'|]. split; [|split].
  -
    unfold evT in HT. do 3 (apply andb_prop in HT as [HT ?]). apply N.leb_le in HT.
    match goal with H : bevB (t - 2) = true |- _ => destruct (bevB_ok _ H) as [BEa Hst3a] end.
    assert (Eg : Z.of_nat (Z.to_nat (gsE t)) = gsE t) by lia. rewrite Eg in Egf.
    unfold gsE, gF, FbT in Egf. rewrite Z2N.id in Egf by lia. rewrite (st3E_aff (t - 2)) in Egf.
    unfold tpE15. rewrite lin3e16_chk.U16c_eq. change (Z.of_nat 4) with 4.
    set (UU := UO (4 * p + 11) t1 (N.to_nat sf)) in *.
    set (RR := UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4) in *.
    set (LF := lifeF M2 p G2E) in *. set (S0 := st3E 0) in *. set (KD := KdmE) in *.
    clearbody UU RR LF S0 KD. clear - Egf EU' HT. lia.
  - unfold N15E.
    set (UU := UO (4 * p + 11) t1 (N.to_nat sf)) in *.
    set (RR := UcR (2 * p + 4) (YzL - 8 * Z.of_nat p - 30) 4) in *.
    set (FFv := FF (2 * p + 4)) in *. set (ne := cntE M2 p G2E) in *.
    clearbody UU RR FFv ne. clear - EU' EN. lia.
  - eapply progress_trans; [exact R1|]. exact R2.
Qed.
End Chk.
End lin3e70_chk.

Module lin3e71_cert.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e0_fastphi lin3e19_head lin3e22_climb lin3e68_rounds lin3e68_cert.
Local Open Scope N_scope.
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
Lemma Tv_repB k w : 3 * Tv (repeat pB k ++ w) + 2 * 4 ^ N.of_nat (S (length w)) = 2 * 4 ^ N.of_nat (S (k + length w)) + 3 * Tv w.
Proof.
  induction k as [|k IH]; [cbn [repeat app Nat.add]; lia|]. cbn [repeat app Tv tdg Nat.add].
  rewrite length_app, repeat_length. rewrite (pow4_S (S (k + length w))). lia.
Qed.
Lemma Tv_repD k w : Tv (repeat pD k ++ w) = Tv w.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app Tv tdg]. rewrite IH. lia. Qed.
Lemma Tv_repD0 k : Tv (repeat pD k) = 0.
Proof. pose proof (Tv_repD k []) as H. rewrite app_nil_r in H. exact H. Qed.
Lemma rpu1_repB k : rpu 1 (repeat pB k) = repeat pB k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat rpu phi_ plo mk]. rewrite IH. reflexivity. Qed.
Lemma pw_eqb_refl u : pw_eqb u u = true.
Proof. induction u as [|x u IH]; [reflexivity|]. cbn [pw_eqb]. rewrite Nat.eqb_refl, IH. reflexivity. Qed.
Lemma firstn_len {A} (l r : list A) : firstn (length l) (l ++ r) = l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [length app firstn]. rewrite IH. reflexivity. Qed.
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
Ltac spl k := match k with O => idtac | S ?k' => apply andb_true_intro; split; [spl k' | ] end.
Lemma W1 : lowW (Yg + 4) q = (pC :: repeat pB m0) ++ [pA; pD].
Proof.
  set (w := (pC :: repeat pB m0) ++ [pA; pD]).
  assert (L : length w = q) by (unfold w, qW; nrm; reflexivity).
  assert (Nw : NF w) by (apply nfb_NF; unfold w; cbn [app nfb nfz]; rewrite nfb_repB; reflexivity).
  assert (E : Yg + 4 = Tv w).
  { unfold w. cbn [app Tv tdg]. pose proof (Tv_repB m0 [pA; pD]) as H. cbn [Tv tdg] in H. revert H. nrm. facts. unfold YgW.
    change (4 ^ N.of_nat 0) with 1. lia. }
  rewrite E, <- L. apply (lowW_Tv w Nw).
Qed.
Lemma W2 : wyp Yg q = pC :: repeat pB m0.
Proof.
  unfold wyp. rewrite W1. replace (q - 2)%nat with (length (pC :: repeat pB m0)).
  - apply firstn_len.
  - cbn [length]. rewrite repeat_length. reflexivity.
Qed.
Lemma W3 : wRw Yg q = pA :: pD :: repeat pB (S (S m0)).
Proof.
  unfold wRw. rewrite W2. cbn [app]. change [pB; pB] with (repeat pB 2). rewrite <- repeat_app.
  rewrite ?Nat.add_succ_r, ?Nat.add_0_r. cbn [repeat rpu phi_ plo mk]. rewrite rpu1_repB.
  cbn [app]. rewrite rep_snoc. reflexivity.
Qed.
Lemma W4 : wQw Yg q q = pD :: repeat pB (S (S m0)).
Proof.
  unfold wQw. rewrite W3. replace (q - S q)%nat with 0%nat by lia. replace (S q - q)%nat with 1%nat by lia. reflexivity.
Qed.
Lemma VQ : 3 * valW (pD :: repeat pB (S (S m0))) = 32 * LpN m0 + 19 + 4 * N.of_nat m0.
Proof. cbn [valW offp]. pose proof (vB_eq (S (S m0))) as H. revert H. nrm. lia. Qed.
Lemma W5 : B0w q s = pB :: pB :: pC :: repeat pD (S m0).
Proof.
  unfold B0w. apply blk_of.
  - cbn [okb]. rewrite okb_repD0. reflexivity.
  - unfold qW. nrm. reflexivity.
  - cbn [valW offp]. rewrite valW_repD0. unfold sW, qW. nrm. facts. lia.
Qed.
Lemma W6 : N.of_nat (krw Yg q q s) = valW (pD :: repeat pB (S (S m0))) + 1 + s.
Proof. unfold krw. rewrite W4. lia. Qed.
Lemma W7 : urw Yg q q s = 116 * LpN m0 + 36.
Proof.
  unfold urw. rewrite W6, W5, W4. pose proof VQ as HV. cbn [cellsW ccl]. rewrite cells_repB, cells_repD.
  unfold sW. facts. lia.
Qed.
Lemma Hd : 3 * N.of_nat (n - a1 - 2 - q) = 160 * LpN m0 + 38 - 4 * N.of_nat m0.
Proof. unfold PnW, qW. facts. lia. Qed.
Lemma W8 : wmw n a1 q = pD :: repeat pB m0 ++ [pA; pDp].
Proof.
  unfold wmw. apply blk_of.
  - cbn [okb]. rewrite okb_repB. reflexivity.
  - unfold qW. nrm. reflexivity.
  - cbn [valW offp]. pose proof (valW_repB m0 [pA; pDp]) as H. pose proof Hd as HD. revert H HD. unfold qW. nrm.
    change (valW [pA; pDp]) with 17. facts. lia.
Qed.
Lemma W9 : cMw n a1 q = N.of_nat (n - a1 - 2 - q) + (2 * N.of_nat m0 + 4).
Proof. unfold cMw. rewrite W8. cbn [cellsW ccl]. rewrite cellsW_app, cells_repB. cbn [cellsW ccl]. lia. Qed.
Lemma W10 : rnd (wmw n a1 q ++ [pDp]) = (pD :: repeat pB (S (S (S m0))), false, true).
Proof.
  rewrite W8. change ((pD :: repeat pB m0 ++ [pA; pDp]) ++ [pDp]) with (pD :: (repeat pB m0 ++ [pA; pDp]) ++ [pDp]).
  rewrite <- app_assoc. change (pD :: repeat pB m0 ++ [pA; pDp] ++ [pDp]) with ((pD :: repeat pB m0) ++ [pA; pDp; pDp]).
  rewrite (rnd_app_NF (pD :: repeat pB m0) ltac:(apply nfb_NF; cbn [nfb nfz]; apply nfb_repB0) [pA; pDp; pDp] [pB; pB; pB] true eq_refl).
  cbn [app]. change [pB; pB; pB] with (repeat pB 3). rewrite <- repeat_app. rewrite ?Nat.add_succ_r, ?Nat.add_0_r. reflexivity.
Qed.
Lemma W11 : wz1w n a1 q = pD :: repeat pB (S (S (S m0))).
Proof. unfold wz1w. rewrite W10. reflexivity. Qed.
Lemma V1 : 3 * valW (pD :: repeat pB (S (S (S m0)))) = 128 * LpN m0 + 55 + 4 * N.of_nat m0.
Proof. cbn [valW offp]. pose proof (vB_eq (S (S (S m0)))) as H. revert H. nrm. lia. Qed.
Lemma W12 : wfw n a1 q 1 = pD :: pD :: pC :: repeat pD m0 ++ [pC].
Proof.
  unfold wfw. rewrite W11. apply blk_of.
  - cbn [okb]. rewrite okb_repD. reflexivity.
  - unfold qW. nrm. reflexivity.
  - cbn [valW offp]. rewrite valW_repD. pose proof V1 as HV. cbn [valW offp] in HV |- *. revert HV. nrm. facts. lia.
Qed.
Lemma W13 : uw n a1 q 1 = 116 * LpN m0 + 36.
Proof.
  unfold uw, k2w. rewrite W12, W8. cbn [cellsW ccl]. rewrite !cellsW_app, cells_repB, cells_repD. cbn [cellsW ccl]. facts. lia.
Qed.
Lemma W14 : Enw n a1 q 1 = 128 * LpN m0 + 48.
Proof.
  unfold Enw. rewrite W13, W12. cbn [Tv tdg]. rewrite Tv_repD. cbn [Tv tdg]. nrm. facts. change (4 ^ N.of_nat 0) with 1. lia.
Qed.
Lemma W15 : eww n a1 q 1 j = 2432 * LpN m0 + 816.
Proof.
  unfold eww. rewrite W14. unfold qW, jW. nrm. facts. rewrite N.mod_small; lia.
Qed.
Lemma W16 : lowW (eww n a1 q 1 j) j = pA :: pD :: repeat pB (S m0) ++ [pA; pD].
Proof.
  set (w := pA :: pD :: repeat pB (S m0) ++ [pA; pD]).
  assert (L : length w = j) by (unfold w, jW; nrm; reflexivity).
  assert (Nw : NF w) by (apply nfb_NF; unfold w; cbn [nfb nfz]; rewrite nfb_repB; reflexivity).
  assert (E : eww n a1 q 1 j = Tv w).
  { rewrite W15. unfold w. cbn [Tv tdg]. pose proof (Tv_repB (S m0) [pA; pD]) as H. cbn [Tv tdg] in H. revert H. nrm. facts.
    change (4 ^ N.of_nat 0) with 1. lia. }
  rewrite E, <- L. apply (lowW_Tv w Nw).
Qed.
Theorem certW_m : certWB (PnW m0) Yg q q s a1 q 1 j j = true.
Proof.
  unfold certWB. cbv zeta. spl 35%nat.
  - apply Nat.leb_le. unfold PnW. lia.
  - apply N.eqb_eq. unfold YgW. replace (80 * LpN m0 + 28 + 4) with ((20 * LpN m0 + 8) * 4) by lia. apply N.Div0.mod_mul.
  - apply N.ltb_lt. unfold YgW, qW. nrm. facts. lia.
  - reflexivity.
  - apply Nat.leb_le. unfold PnW, qW. facts. lia.
  - apply Nat.leb_le. unfold PnW, qW. facts. lia.
  - rewrite W1, W2. apply pw_eqb_refl.
  - rewrite W3. replace (S q - q)%nat with 1%nat by lia. reflexivity.
  - rewrite W2. cbn [app okb]. rewrite okb_repB. reflexivity.
  - rewrite W4. cbn [okb]. rewrite okb_repB0. reflexivity.
  - apply N.leb_le. unfold sW, qW. nrm. facts. lia.
  - apply N.leb_le. unfold sW, qW, PnW. nrm. facts. lia.
  - rewrite W5. cbn [nfb nfz]. apply nfb_repD0.
  - apply N.leb_le. rewrite W7. unfold PnW. facts. lia.
  - apply Nat.leb_le. facts. lia.
  - apply Nat.leb_le. unfold PnW, qW. facts. lia.
  - apply N.leb_le. pose proof Hd as HD. revert HD. unfold qW. nrm. facts. lia.
  - apply N.eqb_eq. rewrite W9, W7, W5. pose proof Hd as HD. cbn [Tv tdg]. rewrite Tv_repD0. revert HD. unfold qW. nrm.
    unfold PnW. facts. lia.
  - rewrite W10. reflexivity.
  - rewrite W11. cbn [okb]. rewrite okb_repB0. reflexivity.
  - rewrite W11. cbn [nfb nfz]. apply nfb_repB0.
  - rewrite W11. apply Nat.eqb_eq. cbn [length]. rewrite repeat_length. reflexivity.
  - apply N.leb_le. rewrite W11. pose proof V1 as HV. facts. lia.
  - rewrite W12. cbn [nfb nfz]. rewrite nfb_repD. reflexivity.
  - apply N.leb_le. rewrite W11. pose proof V1 as HV. unfold qW, PnW. nrm. facts. lia.
  - apply N.leb_le. rewrite W13. unfold PnW. facts. lia.
  - apply N.eqb_eq. rewrite W14. replace (128 * LpN m0 + 48) with ((32 * LpN m0 + 12) * 4) by lia. apply N.Div0.mod_mul.
  - apply Nat.leb_le. unfold qW, jW. lia.
  - apply Nat.leb_le. unfold PnW, jW. facts. lia.
  - apply N.ltb_lt. rewrite W14. unfold jW. nrm. facts. lia.
  - rewrite W16. cbn [okb]. rewrite okb_repB. apply andb_true_intro. split; [reflexivity|]. apply N.leb_le.
    cbn [valW offp]. pose proof (valW_repB (S m0) [pA; pD]) as H. revert H. nrm. change (valW [pA; pD]) with 18. facts. lia.
  - apply N.leb_le. rewrite W16.
    assert (E : Tv (pA :: pD :: repeat pB (S m0) ++ [pA; pD]) = 2432 * LpN m0 + 816).
    { cbn [Tv tdg]. pose proof (Tv_repB (S m0) [pA; pD]) as H. cbn [Tv tdg] in H. revert H. nrm. facts.
      change (4 ^ N.of_nat 0) with 1. lia. }
    rewrite E. unfold PnW, jW. nrm. facts. lia.
  - reflexivity.
  - apply Nat.leb_le. lia.
  - apply Nat.leb_le. unfold PnW, jW. facts. lia.
  - apply N.leb_le. unfold PnW, jW. nrm. facts. lia.
Qed.
End Cert.
Theorem certW_all m0 : certWB (PnW m0) (YgW m0) (qW m0) (qW m0) (sW m0) (a1W m0) (qW m0) 1 (jW m0) (jW m0) = true.
Proof. exact (certW_m m0). Qed.
End lin3e71_cert.
