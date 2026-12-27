From L3 Require Import c0_to_c0_closure.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition rtl (x : rt) : nat := match x with Tp => 1 | T0 => 3 | T1 => 4 end.
Fixpoint rl (X : list rt) : nat := match X with [] => 0 | x :: X' => rtl x + rl X' end.
Definition tlen (T : tailT) : nat := length (tc T).
Fixpoint kc (K : list nat) : nat := match K with [] => 0 | t :: K' => S t + kc K' end.
Lemma rl_app A B : rl (A ++ B) = rl A + rl B.
Proof. induction A as [|a A IH]; cbn; [reflexivity|]. rewrite IH. lia. Qed.
Lemma rl_rep m : rl (repeat Tp m) = m.
Proof. induction m as [|m IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma rl_rc x : length (rc x) = rtl x.
Proof. destruct x; reflexivity. Qed.
Definition flat (X : list rt) : list Sym := flat_map rc X.
Lemma rs_flat X r : rs X r = flat X *> r.
Proof. induction X as [|x X IH]; cbn [rs flat flat_map]; [reflexivity|]. rewrite IH, Str_app_assoc. reflexivity. Qed.
Lemma flat_len X : length (flat X) = rl X.
Proof. induction X as [|x X IH]; cbn [flat flat_map rl]; [reflexivity|]. rewrite length_app, rl_rc. fold (flat X). lia. Qed.
Lemma sweepE_cells_aux n : forall W, length W <= n -> forall K,
  (forall K' W', sweepE K W = Turn K' W' -> kc K + rl W = kc K' + rl W' + 2) /\
  (forall K', sweepE K W = End K' -> kc K + rl W = kc K').
Proof.
  induction n as [|n IH]; intros W Hlen K.
  - destruct W; [|cbn in Hlen; lia]. cbn [sweepE]. split; [intros; discriminate | intros K' H; inversion H; cbn; lia].
  - destruct W as [|x W].
    + cbn [sweepE]. split; [intros; discriminate | intros K' H; inversion H; cbn; lia].
    + assert (IHW : forall K, (forall K' W', sweepE K W = Turn K' W' -> kc K + rl W = kc K' + rl W' + 2) /\
                              (forall K', sweepE K W = End K' -> kc K + rl W = kc K'))
        by (intro; apply IH; cbn in Hlen; lia).
      destruct x.
      * destruct W as [|y W]; [cbn [sweepE]; split; intros; discriminate|].
        assert (IHW2 : forall K, (forall K' W', sweepE K W = Turn K' W' -> kc K + rl W = kc K' + rl W' + 2) /\
                              (forall K', sweepE K W = End K' -> kc K + rl W = kc K'))
          by (intro; apply IH; cbn in Hlen; lia).
        destruct y.
        -- cbn [sweepE]. destruct K as [|t K]; [split; intros; discriminate|].
           destruct (3 <=? t) eqn:H3.
           ++ apply Nat.leb_le in H3. split; [intros K' W' H' | intros K' H'; discriminate].
              inversion H'; subst. cbn [kc rl rtl]. rewrite rl_app, rl_rep. cbn [rl rtl]. lia.
           ++ destruct (t =? 2) eqn:H2; [|split; intros; discriminate]. apply Nat.eqb_eq in H2; subst.
              destruct K as [|s K]; [split; intros; discriminate|].
              destruct (IHW2 (3 :: S s :: K)) as [IT IE]. split.
              ** intros K' W' H. specialize (IT K' W' H). cbn [kc rl rtl] in *. lia.
              ** intros K' H. specialize (IE K' H). cbn [kc rl rtl] in *. lia.
        -- cbn [sweepE]. destruct (IHW2 (3 :: K)) as [IT IE]. split.
           ++ intros K' W' H. specialize (IT K' W' H). cbn [kc rl rtl] in *. lia.
           ++ intros K' H. specialize (IE K' H). cbn [kc rl rtl] in *. lia.
        -- cbn [sweepE]. destruct K as [|t K]; [split; intros; discriminate|].
           destruct (3 <=? t) eqn:H3.
           ++ apply Nat.leb_le in H3. split; [intros K' W' H' | intros K' H'; discriminate].
              inversion H'; subst. cbn [kc rl rtl]. rewrite rl_app, rl_rep. cbn [rl rtl app]. lia.
           ++ destruct (t =? 2) eqn:H2; [|split; intros; discriminate]. apply Nat.eqb_eq in H2; subst.
              destruct K as [|s K]; [split; intros; discriminate|].
              destruct (IHW2 (2 :: 3 :: S s :: K)) as [IT IE]. split.
              ** intros K' W' H. specialize (IT K' W' H). cbn [kc rl rtl] in *. lia.
              ** intros K' H. specialize (IE K' H). cbn [kc rl rtl] in *. lia.
      * cbn [sweepE]. destruct (IHW (2 :: K)) as [IT IE]. split.
        -- intros K' W' H. specialize (IT K' W' H). cbn [kc rl rtl] in *. lia.
        -- intros K' H. specialize (IE K' H). cbn [kc rl rtl] in *. lia.
      * cbn [sweepE]. destruct (IHW (3 :: K)) as [IT IE]. split.
        -- intros K' W' H. specialize (IT K' W' H). cbn [kc rl rtl] in *. lia.
        -- intros K' H. specialize (IE K' H). cbn [kc rl rtl] in *. lia.
Qed.
Lemma walk_cells K : forall W Y, walk K W = Some Y -> sPO W -> kc K + rl W = rl Y.
Proof.
  induction K as [|t K IH]; intros W Y H HS; cbn [walk] in H.
  - inversion H; subst. reflexivity.
  - destruct (2 <=? t) eqn:Ht; [|discriminate]. rewrite (sPO_nz W HS) in H. cbn in H.
    apply Nat.leb_le in Ht.
    rewrite <- (IH _ _ H (rep_sPO _ _)). unfold wstep. rewrite rl_app, rl_rep.
    destruct HS as [W'' [-> | ->]]; cbn [kc rl rtl tl0]; lia.
Qed.
Lemma endT_cells K T K' W' T' c : endT K T = Some (K', W', T', c) ->
  kc K + tlen T + c = kc K' + rl W' + tlen T' + 2.
Proof.
  intro H. destruct T; cbn [endT] in H;
    try (inversion H; subst; cbn [kc rl rtl tlen tc length]; lia);
    (destruct K as [|t K]; [discriminate|]; destruct (3 <=? t) eqn:H3;
     [ apply Nat.leb_le in H3; inversion H; subst; cbn [kc tlen tc length]; rewrite rl_app, rl_rep; cbn [rl rtl]; lia
     | destruct (t =? 2) eqn:H2; [|discriminate]; apply Nat.eqb_eq in H2; subst;
       destruct K as [|s K]; [discriminate|]; inversion H; subst; cbn [kc rl rtl tlen tc length]; lia ]).
Qed.
Theorem roundT_cells X T Y T' c : roundT X T = Some (Y, T', c) -> rl X + tlen T + c = rl Y + tlen T' + 3.
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [roundT] in H; try discriminate.
  destruct (sweepE [3] W) as [K W' | K |] eqn:Hs; [| |discriminate].
  - destruct (walk K W') as [Y'|] eqn:Hw; [|discriminate]. inversion H; subst.
    destruct (sweepE_turn W [3] K W' 0inf 0inf Hs) as [_ HS].
    pose proof (proj1 (sweepE_cells_aux (length W) W (le_n _) [3]) K W' Hs) as H1.
    pose proof (walk_cells _ _ _ Hw HS) as H2. cbn [kc rl rtl] in *. lia.
  - destruct (endT K T) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    destruct (walk K' W') as [Y'|] eqn:Hw; [|discriminate]. inversion H; subst.
    destruct (endT_sound _ _ _ _ _ _ 0inf 0inf He) as [_ HS].
    pose proof (proj2 (sweepE_cells_aux (length W) W (le_n _) [3]) K Hs) as H1.
    pose proof (endT_cells _ _ _ _ _ _ He) as H3.
    pose proof (walk_cells _ _ _ Hw HS) as H2. cbn [kc rl rtl] in *. lia.
Qed.
Definition cdiff (X : list rt) (T : tailT) (Y : list rt) (T' : tailT) : nat := 3 + rl Y + tlen T' - (rl X + tlen T).
Corollary roundT_c X T Y T' c : roundT X T = Some (Y, T', c) -> c = cdiff X T Y T'.
Proof. intro H. apply roundT_cells in H. unfold cdiff. lia. Qed.
Lemma zeros_add a b (r : side) : [S0]^^(a + b) *> r = [S0]^^a *> [S0]^^b *> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
Theorem roundT_steps X T Y T' c l0 n r : roundT X T = Some (Y, T', c) ->
  exists t, 1 <= t /\ cfgR l0 n X (tc T *> [S0]^^c *> r) -[tm]->> t / cfgR l0 (3 + n) Y (tc T' *> r).
Proof.
  intro H. destruct (progress_multistep _ _ _ (roundT_sound _ _ _ _ _ l0 n r H)) as [t Ht].
  exists (S t). split; [lia | exact Ht].
Qed.
Theorem roundT_steps_g X T Y T' c l0 n g r : roundT X T = Some (Y, T', c) ->
  exists t, 1 <= t /\
  cfgR l0 n X (tc T *> [S0]^^(cdiff X T Y T' + g) *> r) -[tm]->> t / cfgR l0 (3 + n) Y (tc T' *> [S0]^^g *> r).
Proof.
  intro H. rewrite <- (roundT_c _ _ _ _ _ H), zeros_add. apply roundT_steps. exact H.
Qed.
Fixpoint iterC (k : nat) (X : list rt) (T : tailT) : option (list rt * tailT * nat) :=
  match k with
  | O => Some (X, T, 0)
  | S k' => match roundT X T with
            | Some (Y, T', c) => match iterC k' Y T' with
                                 | Some (Z, T'', u) => Some (Z, T'', c + u)
                                 | None => None end
            | None => None end
  end.
Theorem iterC_cells k : forall X T Z T' u, iterC k X T = Some (Z, T', u) ->
  rl X + tlen T + u = rl Z + tlen T' + 3 * k.
Proof.
  induction k as [|k IH]; intros X T Z T' u H; cbn [iterC] in H.
  - inversion H; subst. lia.
  - destruct (roundT X T) as [[[Y T1] c]|] eqn:HR; [|discriminate].
    destruct (iterC k Y T1) as [[[Z1 T2] u1]|] eqn:HI; [|discriminate]. inversion H; subst.
    apply roundT_cells in HR. apply IH in HI. lia.
Qed.
Theorem iterC_steps k : forall X T Z T' u l0 n g r, iterC k X T = Some (Z, T', u) ->
  exists t, k <= t /\
  cfgR l0 n X (tc T *> [S0]^^(u + g) *> r) -[tm]->> t / cfgR l0 (3 * k + n) Z (tc T' *> [S0]^^g *> r).
Proof.
  induction k as [|k IH]; intros X T Z T' u l0 n g r H; cbn [iterC] in H.
  - inversion H; subst. exists 0. split; [lia|]. replace (3 * 0 + n) with n by lia. apply multistep_0.
  - destruct (roundT X T) as [[[Y T1] c]|] eqn:HR; [|discriminate].
    destruct (iterC k Y T1) as [[[Z1 T2] u1]|] eqn:HI; [|discriminate]. inversion H; subst.
    destruct (roundT_steps _ _ _ _ _ l0 n ([S0]^^(u1 + g) *> r) HR) as [t1 [Ht1 H1]].
    destruct (IH _ _ _ _ _ l0 (3 + n) g r HI) as [t2 [Ht2 H2]].
    exists (t1 + t2). split; [lia|].
    rewrite <- Nat.add_assoc, zeros_add.
    eapply multistep_trans; [exact H1|].
    replace (3 * S k + n) with (3 * k + (3 + n)) by lia. exact H2.
Qed.
Section Chain.
Variable ph : nat -> list rt * tailT.
Variable mx : nat.
Hypothesis Hstep : forall s, 1 <= s <= mx -> exists c,
    roundT (fst (ph s)) (snd (ph s)) = Some (fst (ph (s - 1)), snd (ph (s - 1)), c).
Lemma chain_iterC k : forall s, s <= mx -> k <= s -> exists u,
    iterC k (fst (ph s)) (snd (ph s)) = Some (fst (ph (s - k)), snd (ph (s - k)), u).
  Proof.
    induction k as [|k IH]; intros s Hs Hk.
    - exists 0. cbn [iterC]. replace (s - 0) with s by lia. destruct (ph s); reflexivity.
    - destruct (Hstep s ltac:(lia)) as [c Hc]. cbn [iterC]. rewrite Hc.
      destruct (IH (s - 1) ltac:(lia) ltac:(lia)) as [u Hu]. rewrite Hu.
      replace (s - 1 - k) with (s - S k) by lia. exists (c + u). reflexivity.
  Qed.
End Chain.
Inductive fam := FE (P : nat) (T : tailT) | FO (P : nat) (T : tailT) | FVE (P : nat) | FVO (P : nat).
Definition famOK (F : fam) : Prop :=
  match F with FE _ T | FO _ T => T = tE \/ T = t1 | FVE P | FVO P => 1 <= P end.
Definition phiF (F : fam) (s : nat) : list nat * tailT :=
  match F with
  | FE P T => (phiE P s, T)
  | FO P T => (phiO P s, T)
  | FVE P => phiVE P s
  | FVO P => phiVO P s
  end.
Definition maxS (F : fam) : nat :=
  match F with FE P _ | FVE P => Lp P - 1 | FO P _ | FVO P => 2 * Lp P end.
Definition encF (F : fam) (s : nat) : list rt * tailT := (enc (fst (phiF F s)), snd (phiF F s)).
Lemma phiF_step F : famOK F -> forall s, 1 <= s <= maxS F -> exists c,
  roundT (fst (encF F s)) (snd (encF F s)) = Some (fst (encF F (s - 1)), snd (encF F (s - 1)), c).
Proof.
  intros HF s Hs. pose proof (Lp_pos match F with FE P _ | FO P _ | FVE P | FVO P => P end).
  destruct F as [P T|P T|P|P]; cbn [famOK maxS] in *; unfold encF, phiF; cbn [fst snd].
  - apply conjE; [exact HF | lia].
  - apply conjO; [exact HF | lia].
  - apply conjVE; [exact HF | lia].
  - apply conjVO; [exact HF | lia].
Qed.
Definition cellsF (F : fam) (s : nat) : nat := rl (fst (encF F s)) + tlen (snd (encF F s)).
Definition usedF (F : fam) (s k : nat) : nat := 3 * k + cellsF F (s - k) - cellsF F s.
Lemma phiF_iterC F s k : famOK F -> s <= maxS F -> k <= s ->
  iterC k (fst (encF F s)) (snd (encF F s)) = Some (fst (encF F (s - k)), snd (encF F (s - k)), usedF F s k).
Proof.
  intros HF Hs Hk. destruct (chain_iterC (encF F) (maxS F) (phiF_step F HF) k s Hs Hk) as [u Hu].
  pose proof (iterC_cells _ _ _ _ _ _ Hu) as HC. rewrite Hu. unfold usedF, cellsF.
  do 2 f_equal. lia.
Qed.
Theorem usedF_eq F s k : famOK F -> s <= maxS F -> k <= s -> cellsF F s + usedF F s k = 3 * k + cellsF F (s - k).
Proof.
  intros HF Hs Hk. pose proof (iterC_cells _ _ _ _ _ _ (phiF_iterC F s k HF Hs Hk)) as HC.
  unfold cellsF. lia.
Qed.
Theorem phi_jump F s k g l0 n r : famOK F -> s <= maxS F -> k <= s ->
  exists t, k <= t /\
  cfgR l0 n (enc (fst (phiF F s))) (tc (snd (phiF F s)) *> [S0]^^(usedF F s k + g) *> r) -[tm]->> t /
  cfgR l0 (3 * k + n) (enc (fst (phiF F (s - k)))) (tc (snd (phiF F (s - k))) *> [S0]^^g *> r).
Proof.
  intros HF Hs Hk. exact (iterC_steps _ _ _ _ _ _ l0 n g r (phiF_iterC F s k HF Hs Hk)).
Qed.
Fixpoint dsum (D : list nat) : nat := match D with [] => 0 | d :: D' => d + dsum D' end.
Lemma rl_enc D : rl (enc D) = dsum D + 3 * length D.
Proof.
  induction D as [|d D IH]; [reflexivity|]. cbn [enc dsum length]. rewrite rl_app, IH.
  destruct d; cbn [dt rl rtl]; [lia|]. rewrite rl_app, rl_rep. cbn [rl rtl]. lia.
Qed.
Lemma cellsF_dsum F s : cellsF F s = dsum (fst (phiF F s)) + 3 * length (fst (phiF F s)) + tlen (snd (phiF F s)).
Proof. unfold cellsF, encF. cbn [fst snd]. rewrite rl_enc. reflexivity. Qed.
Definition endF (F : fam) : list nat * tailT :=
  match F with
  | FE P T => (3 :: dg (blk P (Lp P - 1)) ++ [0], T)
  | FO P T => (1 :: 0 :: dg (blk P (Lp P - 1)) ++ [0], T)
  | FVE P => (vbodyc true [] (blk P (Lp P - 1)), vtail (blk P (Lp P - 1)))
  | FVO P => (1 :: 0 :: dg (removelast (blk P (Lp P - 1))) ++ [phi_ (last (blk P (Lp P - 1)) pA)], snd (phiVO P 0))
  end.
Definition usedEnd (F : fam) : nat :=
  cdiff (enc (fst (phiF F 0))) (snd (phiF F 0)) (enc (fst (endF F))) (snd (endF F)).
Lemma phiF_end F : famOK F -> exists c,
  roundT (enc (fst (phiF F 0))) (snd (phiF F 0)) = Some (enc (fst (endF F)), snd (endF F), c).
Proof.
  intros HF. destruct F as [P T|P T|P|P]; cbn [famOK phiF endF fst snd] in *.
  - apply ovfE. exact HF.
  - exists 0. apply shedO.
  - apply ovfVE. exact HF.
  - apply shedVO.
Qed.
Theorem phi_end_steps F l0 n g r : famOK F ->
  exists t, 1 <= t /\
  cfgR l0 n (enc (fst (phiF F 0))) (tc (snd (phiF F 0)) *> [S0]^^(usedEnd F + g) *> r) -[tm]->> t /
  cfgR l0 (3 + n) (enc (fst (endF F))) (tc (snd (endF F)) *> [S0]^^g *> r).
Proof.
  intros HF. destruct (phiF_end F HF) as [c Hc]. unfold usedEnd. exact (roundT_steps_g _ _ _ _ _ l0 n g r Hc).
Qed.
Theorem phi_life_end F s g l0 n r : famOK F -> s <= maxS F ->
  exists t, S s <= t /\
  cfgR l0 n (enc (fst (phiF F s))) (tc (snd (phiF F s)) *> [S0]^^(usedF F s s + usedEnd F + g) *> r) -[tm]->> t /
  cfgR l0 (3 * S s + n) (enc (fst (endF F))) (tc (snd (endF F)) *> [S0]^^g *> r).
Proof.
  intros HF Hs. destruct (phi_jump F s s (usedEnd F + g) l0 n r HF Hs (le_n _)) as [t1 [Ht1 H1]].
  replace (s - s) with 0 in H1 by lia.
  destruct (phi_end_steps F l0 (3 * s + n) g r HF) as [t2 [Ht2 H2]].
  exists (t1 + t2). split; [lia|]. rewrite <- Nat.add_assoc. eapply multistep_trans; [exact H1|].
  replace (3 * S s + n) with (3 + (3 * s + n)) by lia. exact H2.
Qed.
Local Open Scope N_scope.
Fixpoint LpN (p : nat) : N := match p with O => 1 | S p' => 4 * LpN p' + 1 end.
Fixpoint blkN (p : nat) (rho : N) : list ps :=
  match p with
  | O => []
  | S p' =>
      let l := LpN p' in
      if rho =? 0 then pDp :: blkN p' (l - 1)
      else if rho <=? l then pD :: blkN p' (rho - 1)
      else if rho <=? 2 * l then pC :: blkN p' (rho - l - 1)
      else if rho =? 2 * l + 1 then pBp :: blkN p' (l - 1)
      else if rho <=? 3 * l + 1 then pB :: blkN p' (rho - 2 * l - 2)
      else pA :: blkN p' (rho - 3 * l - 2)
  end.
Fixpoint blkL (ls : list N) (rho : N) : list ps :=
  match ls with
  | [] => []
  | l :: ls' =>
      if rho =? 0 then pDp :: blkL ls' (l - 1)
      else if rho <=? l then pD :: blkL ls' (rho - 1)
      else if rho <=? 2 * l then pC :: blkL ls' (rho - l - 1)
      else if rho =? 2 * l + 1 then pBp :: blkL ls' (l - 1)
      else if rho <=? 3 * l + 1 then pB :: blkL ls' (rho - 2 * l - 2)
      else pA :: blkL ls' (rho - 3 * l - 2)
  end.
Fixpoint lpsL (p : nat) : list N := match p with O => [] | S p' => LpN p' :: lpsL p' end.
Fixpoint lpsAcc (p : nat) : N * list N :=
  match p with O => (1, []) | S p' => let (l, ls) := lpsAcc p' in (4 * l + 1, l :: ls) end.
Definition blkFast (p : nat) (rho : N) : list ps := blkL (snd (lpsAcc p)) rho.
Lemma lpsAcc_eq p : lpsAcc p = (LpN p, lpsL p).
Proof. induction p as [|p IH]; [reflexivity|]. cbn [lpsAcc]. rewrite IH. reflexivity. Qed.
Lemma blkL_eq p : forall rho, blkL (lpsL p) rho = blkN p rho.
Proof. induction p as [|p IH]; intro rho; [reflexivity|]. cbn [lpsL blkL blkN]. rewrite !IH. reflexivity. Qed.
Lemma blkFast_eq p rho : blkFast p rho = blkN p rho.
Proof. unfold blkFast. rewrite lpsAcc_eq. apply blkL_eq. Qed.
Definition phiEN (P : nat) (rho : N) : list nat := (2 :: dg (blkFast P rho) ++ [0])%nat.
Definition phiON (P : nat) (s : N) : list nat :=
  if s =? 0 then (2 :: 2 :: dg (blkFast P (LpN P - 1)) ++ [0])%nat
  else if s <=? LpN P then (2 :: 1 :: dg (blkFast P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkFast P (s - LpN P - 1)) ++ [0])%nat.
Definition phiVEN (P : nat) (rho : N) : list nat * tailT := (vbody [] (blkFast P rho), vtail (blkFast P rho)).
Definition phiVO_hwN (P : nat) (s : N) : list nat * list ps :=
  if s =? 0 then ([2%nat], blkFast P (LpN P - 1))
  else if s <=? LpN P then ([1%nat], blkFast P (s - 1)) else ([0%nat], blkFast P (s - LpN P - 1)).
Definition phiVON (P : nat) (s : N) : list nat * tailT :=
  (vbody (fst (phiVO_hwN P s)) (snd (phiVO_hwN P s)), vtail (snd (phiVO_hwN P s))).
Definition phiFN (F : fam) (s : N) : list nat * tailT :=
  match F with
  | FE P T => (phiEN P s, T)
  | FO P T => (phiON P s, T)
  | FVE P => phiVEN P s
  | FVO P => phiVON P s
  end.
Definition maxSN (F : fam) : N :=
  match F with FE P _ | FVE P => LpN P - 1 | FO P _ | FVO P => 2 * LpN P end.
Definition cellsFN (F : fam) (s : N) : nat := (rl (enc (fst (phiFN F s))) + tlen (snd (phiFN F s)))%nat.
Definition usedFN (F : fam) (s k : N) : N := 3 * k + N.of_nat (cellsFN F (s - k)) - N.of_nat (cellsFN F s).
Lemma LpN_eq p : LpN p = N.of_nat (Lp p).
Proof. induction p as [|p IH]; [reflexivity|]. cbn [LpN Lp]. rewrite IH. lia. Qed.
Lemma blkN_eq p : forall rho, blkN p (N.of_nat rho) = blk p rho.
Proof.
  induction p as [|p IH]; intro rho; [reflexivity|]. cbn [blkN blk]. rewrite LpN_eq.
  set (l := Lp p).
  repeat match goal with
  | |- context [N.eqb ?a ?b] => let E := fresh in destruct (N.eqb_spec a b) as [E|E]
  | |- context [N.leb ?a ?b] => let E := fresh in destruct (N.leb_spec a b) as [E|E]
  | |- context [Nat.eqb ?a ?b] => let E := fresh in destruct (Nat.eqb_spec a b) as [E|E]
  | |- context [Nat.leb ?a ?b] => let E := fresh in destruct (Nat.leb_spec a b) as [E|E]
  end; try lia;
  f_equal; rewrite <- IH; f_equal; lia.
Qed.
Lemma phiFN_eq F s : phiFN F (N.of_nat s) = phiF F s.
Proof.
  destruct F as [P T|P T|P|P]; cbn [phiFN phiF];
    unfold phiEN, phiON, phiVEN, phiVON, phiVO_hwN; rewrite ?blkFast_eq.
  - unfold phiEN, phiE. rewrite blkN_eq. reflexivity.
  - unfold phiON, phiO. rewrite LpN_eq.
    repeat match goal with
    | |- context [N.eqb ?a ?b] => let E := fresh in destruct (N.eqb_spec a b) as [E|E]
    | |- context [N.leb ?a ?b] => let E := fresh in destruct (N.leb_spec a b) as [E|E]
    | |- context [Nat.eqb ?a ?b] => let E := fresh in destruct (Nat.eqb_spec a b) as [E|E]
    | |- context [Nat.leb ?a ?b] => let E := fresh in destruct (Nat.leb_spec a b) as [E|E]
    end; try lia;
    match goal with |- context [blkN P ?a] =>
      let r := fresh in assert (r : exists x, a = N.of_nat x) by (exists (N.to_nat a); lia);
      destruct r as [x Hx]; rewrite Hx, blkN_eq end;
    repeat f_equal; lia.
  - unfold phiVEN, phiVE. rewrite blkN_eq. reflexivity.
  - unfold phiVON, phiVO, phiVO_hwN, phiVO_hw. rewrite LpN_eq.
    repeat match goal with
    | |- context [N.eqb ?a ?b] => let E := fresh in destruct (N.eqb_spec a b) as [E|E]
    | |- context [N.leb ?a ?b] => let E := fresh in destruct (N.leb_spec a b) as [E|E]
    | |- context [Nat.eqb ?a ?b] => let E := fresh in destruct (Nat.eqb_spec a b) as [E|E]
    | |- context [Nat.leb ?a ?b] => let E := fresh in destruct (Nat.leb_spec a b) as [E|E]
    end; try lia; cbn [fst snd];
    match goal with |- context [blkN P ?a] =>
      let r := fresh in assert (r : exists x, a = N.of_nat x) by (exists (N.to_nat a); lia);
      destruct r as [x Hx]; rewrite Hx, blkN_eq end;
    repeat f_equal; lia.
Qed.
Lemma maxSN_eq F : maxSN F = N.of_nat (maxS F).
Proof. destruct F as [P T|P T|P|P]; cbn [maxSN maxS]; rewrite LpN_eq; pose proof (Lp_pos P); lia. Qed.
Lemma cellsFN_eq F s : cellsFN F (N.of_nat s) = cellsF F s.
Proof. unfold cellsFN, cellsF, encF. rewrite phiFN_eq. reflexivity. Qed.
Lemma usedFN_eq F s k : usedFN F (N.of_nat s) (N.of_nat k) = N.of_nat (usedF F s k).
Proof.
  unfold usedFN, usedF. rewrite <- Nat2N.inj_sub, cellsFN_eq, cellsFN_eq. lia.
Qed.
Theorem phi_jump_N F (s k b : N) l0 n r : famOK F -> s <= maxSN F -> k <= s -> usedFN F s k <= b ->
  exists t, (N.to_nat k <= t)%nat /\
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> [S0]^^(N.to_nat b) *> r) -[tm]->> t /
  cfgR l0 (3 * N.to_nat k + n) (enc (fst (phiFN F (s - k))))
       (tc (snd (phiFN F (s - k))) *> [S0]^^(N.to_nat (b - usedFN F s k)) *> r).
Proof.
  intros HF Hs Hk Hb.
  rewrite <- (N2Nat.id s), <- (N2Nat.id k) in *. rewrite <- Nat2N.inj_sub, !phiFN_eq.
  rewrite usedFN_eq in *. rewrite maxSN_eq in Hs.
  replace (N.to_nat b) with (usedF F (N.to_nat s) (N.to_nat k) + N.to_nat (b - N.of_nat (usedF F (N.to_nat s) (N.to_nat k))))%nat by lia.
  rewrite Nat2N.id. apply phi_jump; [exact HF | lia | lia].
Qed.
Definition rt_eqb (x y : rt) : bool :=
  match x, y with Tp, Tp | T0, T0 | T1, T1 => true | _, _ => false end.
Fixpoint rts_eqb (X Y : list rt) : bool :=
  match X, Y with
  | [], [] => true
  | x :: X', y :: Y' => rt_eqb x y && rts_eqb X' Y'
  | _, _ => false
  end.
Definition tail_eqb (T U : tailT) : bool :=
  match T, U with tE, tE | t1, t1 | t11, t11 | t011, t011 | t0011, t0011 => true | _, _ => false end.
Definition famOKb (F : fam) : bool :=
  match F with
  | FE _ T | FO _ T => tail_eqb T tE || tail_eqb T t1
  | FVE P | FVO P => (1 <=? P)%nat
  end.
Lemma rts_eqb_eq X Y : rts_eqb X Y = true -> X = Y.
Proof.
  revert Y. induction X as [|x X IH]; intros [|y Y] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. destruct x, y; cbn in H1; try discriminate; rewrite (IH Y H2); reflexivity.
Qed.
Lemma tail_eqb_eq T U : tail_eqb T U = true -> T = U.
Proof. destruct T, U; cbn; congruence. Qed.
Theorem iterC_steps_b k X T Z T' u (b : N) l0 n r : iterC k X T = Some (Z, T', u) -> N.of_nat u <= b ->
  exists t, (k <= t)%nat /\
  cfgR l0 n X (tc T *> [S0]^^(N.to_nat b) *> r) -[tm]->> t /
  cfgR l0 (3 * k + n) Z (tc T' *> [S0]^^(N.to_nat (b - N.of_nat u)) *> r).
Proof.
  intros H Hb. replace (N.to_nat b) with (u + N.to_nat (b - N.of_nat u))%nat by lia.
  apply iterC_steps. exact H.
Qed.
