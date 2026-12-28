(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d25_to_s5_absorb e0_to_e0_fastphi e19_to_e29_pass e1b_to_e1b_sim8 e22_aend_to_aend e31_cert_to_cert e9_to_e16_pi r_to_t_count.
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
Import lin3t_round lin3k_phi lin3b1_jump lin3m3_child lin3r13_psi lin3s7_blk lin3r20_jumpc lin3e0_fastphi lin3e15_psi lin3e19_land lin3e19_head lin3e19_can
 lin3e28_head lin3e31_child lin3e31_cert lin3e68_rounds.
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

Module lin3e71_cert.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e0_fastphi lin3e19_head lin3e22_climb lin3e68_rounds lin3e68_cert.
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
