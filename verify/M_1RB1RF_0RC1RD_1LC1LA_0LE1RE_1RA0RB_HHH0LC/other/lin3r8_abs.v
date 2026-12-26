From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3r6_sym lin3r8_sym.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition uToks (U : list nat) : list N := rev (map (fun d => N.of_nat d + 2)%N U).
Lemma uimg U : Forall (fun d => d <= 1) U -> forall X,
  imgS (map N.to_nat (uToks U)) X = flat (enc U) *> X.
Proof.
  induction U as [|d U IH]; intros HF X; [reflexivity|].
  inversion HF as [|x y Hd HF']; subst. unfold uToks. cbn [map rev]. rewrite map_app, imgS_app.
  fold (uToks U). rewrite IH by exact HF'. cbn [map imgS enc].
  replace (N.to_nat (N.of_nat d + 2)) with (d + 2) by lia.
  unfold flat. rewrite flat_map_app, Str_app_assoc.
  destruct d as [|[|d]]; [reflexivity|reflexivity|lia].
Qed.
Definition runsI (L : list run) : list item8 := map (fun p => Kc (fst p) (snd p)) L.
Lemma runsI_sem e L I far : semL8 e (runsI L ++ I) far = den L (semL8 e I far).
Proof. induction L as [|[b n] L IH]; [reflexivity|]. cbn [runsI map app semL8 fold_right semI8 den fst snd].
  fold (runsI L). fold (semL8 e (runsI L ++ I) far). rewrite IH. reflexivity. Qed.
Definition cntI (cs : bool) (n : N) : item8 := if cs then Kv S1 0 0 0 else Kc S1 n.
Definition tplLM (cs : bool) (n : N) (top Ld : list nat) (T : tailT) (RI' : list item8) : sc8 :=
  (C, [Kc S0 2; cntI cs n],
   Kc S1 1 :: runsI (rle_cells (S0 :: flat (enc top))) ++ Krs 0 :: runsI (rle_cells (flat (enc Ld) ++ tc T)) ++ RI').
Lemma tplLM_sem e cs n top U Ld T RI' l r :
  ex e 0 = n -> eT e 0 = uToks U -> Forall (fun d => d <= 1) U ->
  sem8 e (tplLM cs n top Ld T RI') l r = cfgR l (N.to_nat n) (enc (top ++ U ++ Ld)) (tc T *> semL8 e RI' r).
Proof.
  intros Hx HT HU. unfold tplLM. rewrite cfgR_eq. cbn [sem8].
  assert (EL : semL8 e [Kc S0 2; cntI cs n] l = base l (N.to_nat n)).
  { unfold base. destruct cs; cbn [cntI semL8 fold_right semI8]; unfold xv; [rewrite Hx; f_equal; f_equal; f_equal; lia|reflexivity]. }
  rewrite EL. f_equal.
  change (semL8 e (Kc S1 1 :: ?X) r) with ([S1]^^1 *> semL8 e X r).
  rewrite runsI_sem, rle_cells_den. change (semL8 e (Krs 0 :: ?X) r) with (imgS (map N.to_nat (eT e 0)) (semL8 e X r)).
  rewrite runsI_sem, rle_cells_den, HT, (uimg U HU). cbn [lpow app Str_app hd tl]. f_equal.
  rewrite !enc_app. unfold flat. rewrite !flat_map_app. cbn [Streams.tl Streams.hd]. rewrite <- !Str_app_assoc, <- !app_assoc. reflexivity.
Qed.
