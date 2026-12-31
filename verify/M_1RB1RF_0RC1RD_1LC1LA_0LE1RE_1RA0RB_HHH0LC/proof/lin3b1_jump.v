From L3 Require Import r_to_t_count.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3e107_cons.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e107_cons.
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
Lemma kc_app K J : kc (K ++ J) = kc K + kc J.
Proof. induction K as [|x K IH]; [reflexivity|]. cbn [app kc]. rewrite IH. lia. Qed.
Lemma stack_cells K : exists A : list Sym, length A = kc K /\ forall l, ls l K = A *> l.
Proof.
  induction K as [|x K (A & L & E)].
  - exists (@nil Sym). split; reflexivity.
  - exists ([S0] ++ [S1]^^x ++ A). split.
    + rewrite !length_app, len_p1. change Sym with sym in *. rewrite L. reflexivity.
    + intro l. cbn [ls]. rewrite E, !Str_app_assoc. reflexivity.
Qed.
Theorem conserve_CHr K X (A : list Sym) K' X' (B : list Sym) :
  (forall l r, CHr l K X (A *> r) -[tm]->* CHr l K' X' (B *> r)) ->
  kc K' + rl X' + length B = kc K + rl X + length A.
Proof.
  intro H. destruct (stack_cells K) as (L & EL & S), (stack_cells K') as (L' & EL' & S').
  assert (W : forall l r : side, (C, (L *> l, S1, ([S0] ++ flat X ++ A) *> r)) -[tm]->*
                              (C, (L' *> l, S1, ([S0] ++ flat X' ++ B) *> r))).
  { intros l r. specialize (H l r). unfold CHr in H.
    rewrite !rs_flat, S, S' in H. rewrite !Str_app_assoc. exact H. }
  apply conserve in W. rewrite EL, EL', !length_app, !flat_len in W. cbn [length] in W. lia.
Qed.
Theorem conserve_R n X (A : list Sym) n' X' (B : list Sym) :
  (forall l r, cfgR l n X (A *> r) -[tm]->* cfgR l n' X' (B *> r)) ->
  n' + rl X' + length B = n + rl X + length A.
Proof.
  intro H. pose proof (conserve_CHr [O;n] X A [O;n'] X' B H) as E.
  cbn [kc] in E. lia.
Qed.
(* So a round takes as many blanks as the register and its tail grow, and three for its turns. *)
Theorem roundT_cells X T Y T' c : roundT X T = Some (Y, T', c) -> rl X + tlen T + c = rl Y + tlen T' + 3.
Proof.
  intro H. pose proof (conserve_R 0 X (tc T ++ [S0]^^c) (3 + 0) Y (tc T')
    ltac:(intros l r; rewrite Str_app_assoc; exact (progress_evstep _ _ _ (roundT_sound _ _ _ _ _ l 0 r H)))) as Q.
  rewrite length_app, len_p1 in Q. unfold tlen. lia.
Qed.
Definition cdiff (X : list rt) (T : tailT) (Y : list rt) (T' : tailT) : nat := 3 + rl Y + tlen T' - (rl X + tlen T).
Corollary roundT_c X T Y T' c : roundT X T = Some (Y, T', c) -> c = cdiff X T Y T'.
Proof. intro H. apply roundT_cells in H. unfold cdiff. lia. Qed.
Lemma zeros_add {s : Sym} a b (r : side) : [s]^^(a + b) *> r = [s]^^a *> [s]^^b *> r.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.
Fixpoint iterC (k : nat) (X : list rt) (T : tailT) : option (list rt * tailT * nat) :=
  match k with
  | O => Some (X, T, 0)
  | S k' => match roundT X T with
            | Some (Y, T', c) => match iterC k' Y T' with
                                 | Some (Z, T'', u) => Some (Z, T'', c + u)
                                 | None => None end
            | None => None end
  end.
Lemma iterC_S k X T : iterC (S k) X T =
  match roundT X T with
  | Some (Y, T', c) => match iterC k Y T' with Some (Z, T'', u) => Some (Z, T'', c + u) | None => None end
  | None => None end.
Proof. reflexivity. Qed.
Lemma iterC_one X T Y T' c : roundT X T = Some (Y, T', c) -> iterC 1 X T = Some (Y, T', c).
Proof. intro H. cbn [iterC]. rewrite H. cbn. rewrite Nat.add_0_r. reflexivity. Qed.
Lemma iterC_add a : forall b X T Y T' u Z T'' u', iterC a X T = Some (Y, T', u) -> iterC b Y T' = Some (Z, T'', u') ->
  iterC (a + b) X T = Some (Z, T'', u + u').
Proof.
  induction a as [|a IH]; intros b X T Y T' u Z T'' u' H1 H2.
  - cbn in H1. inversion H1; subst. exact H2.
  - rewrite iterC_S in H1. cbn [Nat.add]. rewrite iterC_S.
    destruct (roundT X T) as [[[X1 T1] c1]|]; [|discriminate].
    destruct (iterC a X1 T1) as [[[Y1 T2] u1]|] eqn:E1; [|discriminate]. inversion H1; subst.
    rewrite (IH _ _ _ _ _ _ _ _ _ E1 H2). f_equal. f_equal. lia.
Qed.
Theorem iterC_cells k : forall X T Z T' u, iterC k X T = Some (Z, T', u) ->
  rl X + tlen T + u = rl Z + tlen T' + 3 * k.
Proof.
  induction k as [|k IH]; intros X T Z T' u H; cbn [iterC] in H.
  - inversion H; subst. lia.
  - destruct (roundT X T) as [[[Y T1] c]|] eqn:HR; [|discriminate].
    destruct (iterC k Y T1) as [[[Z1 T2] u1]|] eqn:HI; [|discriminate]. inversion H; subst.
    apply roundT_cells in HR. apply IH in HI. lia.
Qed.
Theorem iterC_plus k : forall X T Z T' u l0 n g r, iterC (S k) X T = Some (Z, T', u) ->
  cfgR l0 n X (tc T *> [S0]^^(u + g) *> r) -[tm]->+ cfgR l0 (3 * S k + n) Z (tc T' *> [S0]^^g *> r).
Proof.
  induction k as [|k IH]; intros X T Z T' u l0 n g r H; rewrite iterC_S in H;
    (destruct (roundT X T) as [[[Y T1] c]|] eqn:HR; [|discriminate]).
  - cbn [iterC] in H. injection H as <- <- <-. rewrite Nat.add_0_r, zeros_add. exact (roundT_sound _ _ _ _ _ l0 n _ HR).
  - destruct (iterC (S k) Y T1) as [[[Z1 T2] u1]|] eqn:HI; [|discriminate]. injection H as <- <- <-.
    rewrite <- Nat.add_assoc, zeros_add. eapply progress_trans; [exact (roundT_sound _ _ _ _ _ l0 n _ HR)|].
    replace (3 * S (S k) + n) with (3 * S k + (3 + n)) by lia. exact (IH _ _ _ _ _ _ _ _ _ HI).
Qed.
Corollary iterC_steps k X T Z T' u l0 n g r : iterC k X T = Some (Z, T', u) ->
  cfgR l0 n X (tc T *> [S0]^^(u + g) *> r) -[tm]->* cfgR l0 (3 * k + n) Z (tc T' *> [S0]^^g *> r).
Proof.
  destruct k as [|k]; intro H; [injection H as <- <- <-; apply evstep_refl|exact (progress_evstep _ _ _ (iterC_plus _ _ _ _ _ _ _ _ _ _ H))].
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
(* A family of registers: the index is odd or not, the level, the ending. *)
Inductive fam := Fam (o : bool) (P : nat) (en : option tailT).
Notation FE P T := (Fam false P (Some T)).
Notation FO P T := (Fam true P (Some T)).
Notation FVE P := (Fam false P None).
Notation FVO P := (Fam true P None).
Definition famOK (F : fam) : Prop :=
  match F with Fam _ _ (Some T) => T = tE \/ T = t1 | Fam _ P None => 1 <= P end.
Definition phiF (F : fam) (s : nat) : list nat * tailT :=
  match F with
  | Fam o P (Some T) => ((if o then phiO else phiE) P s, T)
  | Fam o P None => (if o then phiVO else phiVE) P s
  end.
Lemma phiF_reg o P en s : phiF (Fam o P en) s = regF o P en s.
Proof. destruct o, en; try reflexivity. cbn [phiF]. rewrite phiO_hw. reflexivity. Qed.
Definition maxS (F : fam) : nat := match F with Fam o P _ => if o then 2 * Lp P else Lp P - 1 end.
Definition encF (F : fam) (s : nat) : list rt * tailT := (enc (fst (phiF F s)), snd (phiF F s)).
Lemma phiF_step F : famOK F -> forall s, 1 <= s <= maxS F -> exists c,
  roundT (fst (encF F s)) (snd (encF F s)) = Some (fst (encF F (s - 1)), snd (encF F (s - 1)), c).
Proof.
  destruct F as [o P en]. intros HF s Hs. unfold encF. rewrite !phiF_reg. exact (reg_step o P en s HF Hs).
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
(* A jump of at least one round makes progress. *)
Theorem phi_jump_plus F s k g l0 n r : famOK F -> s <= maxS F -> 1 <= k <= s ->
  cfgR l0 n (enc (fst (phiF F s))) (tc (snd (phiF F s)) *> [S0]^^(usedF F s k + g) *> r) -[tm]->+
  cfgR l0 (3 * k + n) (enc (fst (phiF F (s - k)))) (tc (snd (phiF F (s - k))) *> [S0]^^g *> r).
Proof.
  intros HF Hs Hk. destruct k as [|k]; [lia|].
  exact (iterC_plus _ _ _ _ _ _ l0 n g r (phiF_iterC F s (S k) HF Hs (proj2 Hk))).
Qed.
Theorem phi_jump F s k g l0 n r : famOK F -> s <= maxS F -> k <= s ->
  cfgR l0 n (enc (fst (phiF F s))) (tc (snd (phiF F s)) *> [S0]^^(usedF F s k + g) *> r) -[tm]->*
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
  match F with Fam o P en => regD en (if o then [1; 0] else [3]) (blk P (Lp P - 1)) end.
Definition usedEnd (F : fam) : nat :=
  cdiff (enc (fst (phiF F 0))) (snd (phiF F 0)) (enc (fst (endF F))) (snd (endF F)).
Lemma usedEnd_O P T : usedEnd (FO P T) = 0.
Proof. unfold usedEnd. symmetry. exact (roundT_c _ _ _ _ _ (shedO P T)). Qed.
Lemma phiF_end F : famOK F -> exists c,
  roundT (enc (fst (phiF F 0))) (snd (phiF F 0)) = Some (enc (fst (endF F)), snd (endF F), c).
Proof.
  destruct F as [o P en]. intro HF. rewrite phiF_reg. exact (reg_end o P en HF).
Qed.
Theorem phi_life_end F s g l0 n r : famOK F -> s <= maxS F ->
  cfgR l0 n (enc (fst (phiF F s))) (tc (snd (phiF F s)) *> [S0]^^(usedF F s s + usedEnd F + g) *> r) -[tm]->+
  cfgR l0 (3 * S s + n) (enc (fst (endF F))) (tc (snd (endF F)) *> [S0]^^g *> r).
Proof.
  intros HF Hs. pose proof (phi_jump F s s (usedEnd F + g) l0 n r HF Hs (le_n _)) as H.
  rewrite Nat.sub_diag in H. rewrite <- Nat.add_assoc. eapply evstep_progress_trans; [exact H|].
  destruct (phiF_end F HF) as [c Hc]. unfold usedEnd. rewrite <- (roundT_c _ _ _ _ _ Hc), zeros_add.
  replace (3 * S s + n) with (3 + (3 * s + n)) by lia. exact (roundT_sound _ _ _ _ _ l0 _ _ Hc).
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
Definition phiEN (P : nat) (rho : N) : list nat := (2 :: dg (blkN P rho) ++ [0])%nat.
(* The first digit and the word of the odd register s, from l = Lp P and
   the words b of length P. *)
Definition oddhw (l : N) (b : N -> list ps) (s : N) : list nat * list ps :=
  if s =? 0 then ([2%nat], b (l - 1))
  else if s <=? l then ([1%nat], b (s - 1)) else ([0%nat], b (s - l - 1)).
Definition phiVO_hwN (P : nat) (s : N) : list nat * list ps := oddhw (LpN P) (blkN P) s.
Definition phiON (P : nat) (s : N) : list nat :=
  let h := phiVO_hwN P s in (2 :: fst h ++ dg (snd h) ++ [0])%nat.
Definition phiVEN (P : nat) (rho : N) : list nat * tailT := (vbody [] (blkN P rho), vtail (blkN P rho)).
Definition phiVON (P : nat) (s : N) : list nat * tailT :=
  (vbody (fst (phiVO_hwN P s)) (snd (phiVO_hwN P s)), vtail (snd (phiVO_hwN P s))).
Definition phiFN (F : fam) (s : N) : list nat * tailT :=
  match F with
  | Fam o P (Some T) => ((if o then phiON else phiEN) P s, T)
  | Fam o P None => (if o then phiVON else phiVEN) P s
  end.
Definition maxSN (F : fam) : N := match F with Fam o P _ => if o then 2 * LpN P else LpN P - 1 end.
Definition cellsFN (F : fam) (s : N) : nat := (rl (enc (fst (phiFN F s))) + tlen (snd (phiFN F s)))%nat.
Definition usedFN (F : fam) (s k : N) : N := 3 * k + N.of_nat (cellsFN F (s - k)) - N.of_nat (cellsFN F s).
Lemma LpN_eq p : LpN p = N.of_nat (Lp p).
Proof. induction p as [|p IH]; [reflexivity|]. cbn [LpN Lp]. rewrite IH. lia. Qed.
Lemma blkN_eq p : forall rho, blkN p (N.of_nat rho) = blk p rho.
Proof.
  induction p as [|p IH]; intro rho; [reflexivity|]. cbn [blkN blk]. rewrite LpN_eq.
  repeat match goal with
  | |- context [N.eqb ?a ?b] => let E := fresh in destruct (N.eqb_spec a b) as [E|E]
  | |- context [N.leb ?a ?b] => let E := fresh in destruct (N.leb_spec a b) as [E|E]
  | |- context [Nat.eqb ?a ?b] => let E := fresh in destruct (Nat.eqb_spec a b) as [E|E]
  | |- context [Nat.leb ?a ?b] => let E := fresh in destruct (Nat.leb_spec a b) as [E|E]
  end; try lia;
  f_equal; rewrite <- IH; f_equal; lia.
Qed.
Lemma phiEN_eq P s : phiEN P (N.of_nat s) = phiE P s.
Proof. unfold phiEN. rewrite blkN_eq. reflexivity. Qed.
Lemma phiVO_hwN_eq P s : phiVO_hwN P (N.of_nat s) = phiVO_hw P s.
Proof.
  unfold phiVO_hwN, oddhw, phiVO_hw. rewrite LpN_eq. pose proof (Lp_pos P).
  destruct (N.eqb_spec (N.of_nat s) 0), (Nat.eqb_spec s 0); try lia;
    [|destruct (N.leb_spec (N.of_nat s) (N.of_nat (Lp P))), (Nat.leb_spec s (Lp P)); try lia];
    rewrite <- blkN_eq; do 2 f_equal; lia.
Qed.
Lemma phiON_eq P s : phiON P (N.of_nat s) = phiO P s.
Proof. unfold phiON. rewrite phiVO_hwN_eq. symmetry. apply phiO_hw. Qed.
Lemma phiFN_eq F s : phiFN F (N.of_nat s) = phiF F s.
Proof.
  destruct F as [[] P [T|]]; cbn [phiFN phiF]; rewrite ?phiEN_eq, ?phiON_eq; try reflexivity.
  - unfold phiVON. rewrite phiVO_hwN_eq. reflexivity.
  - unfold phiVEN. rewrite blkN_eq. reflexivity.
Qed.
Lemma maxSN_eq F : maxSN F = N.of_nat (maxS F).
Proof. destruct F as [[] P en]; cbn [maxSN maxS]; rewrite LpN_eq; pose proof (Lp_pos P); lia. Qed.
Lemma cellsFN_eq F s : cellsFN F (N.of_nat s) = cellsF F s.
Proof. unfold cellsFN, cellsF, encF. rewrite phiFN_eq. reflexivity. Qed.
Lemma usedFN_eq F s k : usedFN F (N.of_nat s) (N.of_nat k) = N.of_nat (usedF F s k).
Proof.
  unfold usedFN, usedF. rewrite <- Nat2N.inj_sub, cellsFN_eq, cellsFN_eq. lia.
Qed.
Theorem phi_jump_N F (s k b : N) l0 n r : famOK F -> s <= maxSN F -> k <= s -> usedFN F s k <= b ->
  cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> [S0]^^(N.to_nat b) *> r) -[tm]->*
  cfgR l0 (3 * N.to_nat k + n) (enc (fst (phiFN F (s - k))))
       (tc (snd (phiFN F (s - k))) *> [S0]^^(N.to_nat (b - usedFN F s k)) *> r).
Proof.
  intros HF Hs Hk Hb.
  rewrite <- (N2Nat.id s), <- (N2Nat.id k) in *. rewrite <- Nat2N.inj_sub, !phiFN_eq.
  rewrite usedFN_eq in *. rewrite maxSN_eq in Hs.
  replace (N.to_nat b) with (usedF F (N.to_nat s) (N.to_nat k) + N.to_nat (b - N.of_nat (usedF F (N.to_nat s) (N.to_nat k))))%nat by lia.
  rewrite Nat2N.id. apply phi_jump; [exact HF | lia | lia].
Qed.
Definition tail_eqb (T U : tailT) : bool :=
  match T, U with tE, tE | t1, t1 | t11, t11 | t011, t011 | t0011, t0011 => true | _, _ => false end.
Definition famOKb (F : fam) : bool :=
  match F with
  | Fam _ _ (Some T) => tail_eqb T tE || tail_eqb T t1
  | Fam _ P None => (1 <=? P)%nat
  end.
Lemma tail_eqb_eq T U : tail_eqb T U = true -> T = U.
Proof. destruct T, U; cbn; congruence. Qed.
