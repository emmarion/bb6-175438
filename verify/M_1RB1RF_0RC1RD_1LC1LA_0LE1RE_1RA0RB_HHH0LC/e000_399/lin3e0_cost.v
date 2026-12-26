From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import List Arith Lia NArith.
Import ListNotations.
Ltac st1 := eapply multistep_S; [first [eapply step_left; reflexivity | eapply step_right; reflexivity] | cbn].
Lemma c_sw0n : forall l r, l {{B}}> [1;1;1] *> r -[tm]->> 3 / l <* <[1;1;0] {{B}}> r.
Proof. intros l r. cbn. repeat st1. destruct r; apply multistep_0. Qed.
Lemma c_sw1n : forall l r, l {{B}}> [0;1;1;1] *> r -[tm]->> 6 / l <* <[1;1;1;0] {{B}}> r.
Proof. intros l r. cbn. repeat st1. destruct r; apply multistep_0. Qed.
Lemma c_holen : forall l r, l <* <[0] {{C}}> [1;0] *> r -[tm]->> 5 / l <* <[1;0] {{B}}> [0] *> r.
Proof. intros l r. cbn. repeat st1. apply multistep_0. Qed.
Lemma c_turnn : forall l r, l <* <[1;1;1;0] {{B}}> [0;0] *> r -[tm]->> 10 / l {{C}}> [1;0;0;1;1;1] *> r.
Proof. intros l r. cbn. repeat st1. apply multistep_0. Qed.
Definition LBs (c c' : Q * tape) (k : nat) : Prop := exists t, k <= t /\ c -[tm]->> t / c'.
Lemma LBs_ev c c' : c -[tm]->* c' -> LBs c c' 0.
Proof. intro H. destruct (with_counter H) as [t Ht]. exists t. split; [lia|exact Ht]. Qed.
Lemma LBs_ms c c' n : c -[tm]->> n / c' -> LBs c c' n.
Proof. intro H. exists n. split; [lia|exact H]. Qed.
Lemma LBs_trans c1 c2 c3 a b : LBs c1 c2 a -> LBs c2 c3 b -> LBs c1 c3 (a + b).
Proof.
  intros (t1 & H1 & E1) (t2 & H2 & E2). exists (t1 + t2). split; [lia|].
  eapply multistep_trans; eassumption.
Qed.
Lemma LBs_weak c c' a b : LBs c c' a -> b <= a -> LBs c c' b.
Proof. intros (t & H & E) Hb. exists t. split; [lia|exact E]. Qed.
Lemma LBs_prog c c' : c -[tm]->+ c' -> LBs c c' 1.
Proof. intro H. destruct (progress_multistep _ _ _ H) as [t Ht]. exists (S t). split; [lia|exact Ht]. Qed.
Lemma st_T0n l L R r : LBs (CBr l L (T0 :: R) r) (CBr l (2 :: L) R r) 3.
Proof. unfold CBr. cbn [rs rc]. apply LBs_ms, (c_sw0n (ls l L) (rs R r)). Qed.
Lemma st_T1n l L R r : LBs (CBr l L (T1 :: R) r) (CBr l (3 :: L) R r) 3.
Proof. unfold CBr. cbn [rs rc]. eapply LBs_weak; [apply LBs_ms, (c_sw1n (ls l L) (rs R r))|lia]. Qed.
Lemma st_holen l L t R r : LBs (CHr l (t :: L) R r) (CBr l (S t :: L) (Tp :: R) r) 5.
Proof. unfold CHr, CBr. cbn [rs rc]. apply LBs_ms, (c_holen (ls l L <* [1]^^t) (rs R r)). Qed.
Lemma st_turnn l L m X r : X <> [] -> nz X = true ->
  LBs (CBr l ((3 + m) :: L) (Tp :: X) r) (CHr l L (repeat Tp m ++ T1 :: tl0 X) r) 10.
Proof.
  intros H0 H. unfold CBr, CHr. cbn [rs rc]. rewrite (rs_tl0r X r H0 H), rs_repP. cbn [rs rc].
  replace 10 with (10 + O) by reflexivity. eapply LBs_trans.
  - apply LBs_ms, (c_turnn (ls l L <* [1]^^m) (rs (tl0 X) r)).
  - apply LBs_ev, (desc m (ls l L) ([0;1;1;1] *> rs (tl0 X) r)).
Qed.
Lemma walk_lb K : forall W Y l r, walk K W = Some Y -> sPO W ->
  LBs (CHr l K W r) (CHr l [] Y r) (15 * length K).
Proof.
  induction K as [|t K IH]; intros W Y l r H HS; cbn [walk] in H.
  - inversion H; subst. exists O. split; [cbn; lia|apply multistep_0].
  - destruct (2 <=? t) eqn:Ht; [|discriminate]. rewrite (sPO_nz W HS) in H. cbn in H.
    apply Nat.leb_le in Ht.
    replace (15 * length (t :: K)) with (5 + (10 + 15 * length K)) by (cbn [length]; lia).
    eapply LBs_trans; [apply st_holen|].
    replace (S t) with (3 + (t - 2)) by lia.
    eapply LBs_trans; [apply st_turnn; [apply sPO_ne | apply sPO_nz]; exact HS|].
    apply IH; [exact H | apply rep_sPO].
Qed.
Fixpoint npre (W : list rt) : nat := match W with T0 :: W' | T1 :: W' => S (npre W') | _ => 0 end.
Fixpoint pstack (W : list rt) : list nat :=
  match W with T0 :: W' => pstack W' ++ [2] | T1 :: W' => pstack W' ++ [3] | _ => [] end.
Fixpoint dpre (W : list rt) : list rt := match W with T0 :: W' | T1 :: W' => dpre W' | _ => W end.
Lemma pstack_len W : length (pstack W) = npre W.
Proof. induction W as [|[] W IH]; cbn [pstack npre]; rewrite ?length_app, ?IH; cbn; lia. Qed.
Lemma pre_push W : forall K l r, LBs (CBr l K W r) (CBr l (pstack W ++ K) (dpre W) r) (3 * npre W).
Proof.
  induction W as [|[] W IH]; intros K l r; cbn [pstack dpre npre];
    try (exists O; split; [lia|apply multistep_0]).
  - replace (3 * S (npre W)) with (3 + 3 * npre W) by lia. eapply LBs_trans; [apply st_T0n|].
    rewrite <- app_assoc. apply IH.
  - replace (3 * S (npre W)) with (3 + 3 * npre W) by lia. eapply LBs_trans; [apply st_T1n|].
    rewrite <- app_assoc. apply IH.
Qed.
Lemma sweepE_pre W : forall K, sweepE K W = sweepE (pstack W ++ K) (dpre W).
Proof.
  induction W as [|[] W IH]; intro K; cbn [pstack dpre]; try reflexivity.
  - cbn [sweepE]. rewrite IH, <- app_assoc. reflexivity.
  - cbn [sweepE]. rewrite IH, <- app_assoc. reflexivity.
Qed.
Lemma sweepE_len_aux n : forall W, length W <= n -> forall K,
  (forall K' W', sweepE K W = Turn K' W' -> length K <= S (length K')) /\
  (forall K', sweepE K W = End K' -> length K <= length K').
Proof.
  induction n as [|n IH]; intros W Hlen K.
  - destruct W; [|cbn in Hlen; lia]. cbn [sweepE]. split; intros; [discriminate|]. inversion H; subst; lia.
  - destruct W as [|x W].
    + cbn [sweepE]. split; intros; [discriminate|]. inversion H; subst; lia.
    + assert (IHW : forall K, (forall K' W', sweepE K W = Turn K' W' -> length K <= S (length K')) /\
                              (forall K', sweepE K W = End K' -> length K <= length K'))
        by (intro; apply IH; cbn in Hlen; lia).
      destruct x.
      * destruct W as [|y W]; [cbn [sweepE]; split; intros; discriminate|].
        assert (IHW2 : forall K, (forall K' W', sweepE K W = Turn K' W' -> length K <= S (length K')) /\
                              (forall K', sweepE K W = End K' -> length K <= length K'))
          by (intro; apply IH; cbn in Hlen; lia).
        destruct y; cbn [sweepE].
        -- destruct K as [|t K]; [split; intros; discriminate|].
           destruct (3 <=? t).
           ++ split; [intros K' W' H | intros K' H; discriminate]. inversion H; subst. cbn; lia.
           ++ destruct (t =? 2); [|split; intros; discriminate].
              destruct K as [|s K]; [split; intros; discriminate|].
              destruct (IHW2 (3 :: S s :: K)) as [IT IE]. cbn [length] in *.
              split; [intros K' W' H; specialize (IT _ _ H) | intros K' H; specialize (IE _ H)]; lia.
        -- destruct (IHW2 (3 :: K)) as [IT IE]. cbn [length] in *.
           split; [intros K' W' H; specialize (IT _ _ H) | intros K' H; specialize (IE _ H)]; lia.
        -- destruct K as [|t K]; [split; intros; discriminate|].
           destruct (3 <=? t).
           ++ split; [intros K' W' H | intros K' H; discriminate]. inversion H; subst. cbn; lia.
           ++ destruct (t =? 2); [|split; intros; discriminate].
              destruct K as [|s K]; [split; intros; discriminate|].
              destruct (IHW2 (2 :: 3 :: S s :: K)) as [IT IE]. cbn [length] in *.
              split; [intros K' W' H; specialize (IT _ _ H) | intros K' H; specialize (IE _ H)]; lia.
      * cbn [sweepE]. destruct (IHW (2 :: K)) as [IT IE]. cbn [length] in *.
        split; [intros K' W' H; specialize (IT _ _ H) | intros K' H; specialize (IE _ H)]; lia.
      * cbn [sweepE]. destruct (IHW (3 :: K)) as [IT IE]. cbn [length] in *.
        split; [intros K' W' H; specialize (IT _ _ H) | intros K' H; specialize (IE _ H)]; lia.
Qed.
Lemma endT_len K T K' W' T' c : endT K T = Some (K', W', T', c) -> length K <= S (length K').
Proof.
  destruct T; cbn [endT]; intro H;
    try (inversion H; subst; lia);
    (destruct K as [|t K]; [discriminate|]; destruct (3 <=? t);
     [inversion H; subst; cbn; lia|];
     destruct (t =? 2); [|discriminate]; destruct K as [|s K]; [discriminate|];
     inversion H; subst; cbn; lia).
Qed.
Definition rcost (X : list rt) : nat := 1 + 18 * npre (tl (tl X)).
Theorem roundT_lb X T Y T' c l0 n r : roundT X T = Some (Y, T', c) ->
  LBs (cfgR l0 n X (tc T *> [0]^^c *> r)) (cfgR l0 (3 + n) Y (tc T' *> r)) (rcost X).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [roundT] in H; try discriminate.
  unfold rcost. cbn [tl].
  set (l := base l0 (3 + n)).
  destruct (sweepE [3] W) as [K W' | K |] eqn:Hs; [| |discriminate].
  - destruct (walk K W') as [Y'|] eqn:Hw; [|discriminate]. inversion H; subst.
    set (r' := tc T' *> [0]^^0 *> r).
    pose proof Hs as Hs'. rewrite sweepE_pre in Hs'.
    destruct (sweepE_turn _ _ _ _ l r' Hs') as [H1 H2].
    destruct (sweepE_len_aux _ (dpre W) (le_n _) (pstack W ++ [3])) as [HL _].
    specialize (HL _ _ Hs'). rewrite length_app, pstack_len in HL. cbn [length] in HL.
    pose proof (walk_lb _ _ _ l (tc T' *> r) Hw H2) as H3.
    eapply LBs_weak.
    + eapply LBs_trans; [apply LBs_prog, st_gadgetr|].
      eapply LBs_trans; [apply (pre_push W [3] l r')|].
      eapply LBs_trans; [apply LBs_ev, H1|]. exact H3.
    + lia.
  - destruct (endT K T) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    destruct (walk K' W') as [Y'|] eqn:Hw; [|discriminate]. inversion H; subst.
    set (r' := tc T *> [0]^^c *> r).
    pose proof Hs as Hs'. rewrite sweepE_pre in Hs'.
    pose proof (sweepE_end _ _ _ l r' Hs') as H1.
    destruct (sweepE_len_aux _ (dpre W) (le_n _) (pstack W ++ [3])) as [_ HL].
    specialize (HL _ Hs'). rewrite length_app, pstack_len in HL. cbn [length] in HL.
    pose proof (endT_len _ _ _ _ _ _ He) as HL2.
    destruct (endT_sound _ _ _ _ _ _ l r He) as [H2 H3].
    pose proof (walk_lb _ _ _ l (tc T' *> r) Hw H3) as H4.
    eapply LBs_weak.
    + eapply LBs_trans; [apply LBs_prog, st_gadgetr|].
      eapply LBs_trans; [apply (pre_push W [3] l r')|].
      eapply LBs_trans; [apply LBs_ev, H1|].
      eapply LBs_trans; [apply LBs_ev, H2|]. exact H4.
    + lia.
Qed.
Fixpoint costC (k : nat) (X : list rt) (T : tailT) : nat :=
  match k with
  | O => O
  | S k' => match roundT X T with Some (Y, T', _) => rcost X + costC k' Y T' | None => O end
  end.
Theorem iterC_lb k : forall X T Z T' u l0 n g r, iterC k X T = Some (Z, T', u) ->
  LBs (cfgR l0 n X (tc T *> [0]^^(u + g) *> r)) (cfgR l0 (3 * k + n) Z (tc T' *> [0]^^g *> r)) (costC k X T).
Proof.
  induction k as [|k IH]; intros X T Z T' u l0 n g r H; cbn [iterC costC] in *.
  - inversion H; subst. exists O. split; [lia|]. replace (3 * O + n) with n by lia. apply multistep_0.
  - destruct (roundT X T) as [[[Y T1] c]|] eqn:HR; [|discriminate].
    destruct (iterC k Y T1) as [[[Z1 T2] u1]|] eqn:HI; [|discriminate]. inversion H; subst.
    pose proof (roundT_lb _ _ _ _ _ l0 n ([0]^^(u1 + g) *> r) HR) as H1.
    pose proof (IH _ _ _ _ _ l0 (3 + n) g r HI) as H2.
    rewrite <- Nat.add_assoc, zeros_add.
    eapply LBs_trans; [exact H1|].
    replace (3 * S k + n) with (3 * k + (3 + n)) by lia. exact H2.
Qed.
Fixpoint sumdown (f : nat -> nat) (s k : nat) : nat :=
  match k with O => O | S k' => f s + sumdown f (s - 1) k' end.
Lemma costC_phi F : famOK F -> forall k s, s <= maxS F -> k <= s ->
  costC k (fst (encF F s)) (snd (encF F s)) = sumdown (fun x => rcost (fst (encF F x))) s k.
Proof.
  intros HF k. induction k as [|k IH]; intros s Hs Hk; [reflexivity|].
  cbn [costC sumdown]. destruct (phiF_step F HF s ltac:(lia)) as [c Hc]. rewrite Hc.
  rewrite IH by lia. reflexivity.
Qed.
Theorem phi_jump_lb F s k g l0 n r : famOK F -> s <= maxS F -> k <= s ->
  LBs (cfgR l0 n (enc (fst (phiF F s))) (tc (snd (phiF F s)) *> [0]^^(usedF F s k + g) *> r))
      (cfgR l0 (3 * k + n) (enc (fst (phiF F (s - k)))) (tc (snd (phiF F (s - k))) *> [0]^^g *> r))
      (sumdown (fun x => rcost (fst (encF F x))) s k).
Proof.
  intros HF Hs Hk. rewrite <- (costC_phi F HF k s Hs Hk).
  exact (iterC_lb _ _ _ _ _ _ l0 n g r (phiF_iterC F s k HF Hs Hk)).
Qed.
Fixpoint fidx (w : list ps) : nat :=
  match w with [] => O | x :: w' => match x with pBp | pDp => O | _ => S (fidx w') end end.
Fixpoint lead (D : list nat) : nat :=
  match D with [] => O | d :: D' => if d <=? 1 then S (lead D') else O end.
Lemma npre_enc D : npre (enc D) = lead D.
Proof.
  induction D as [|d D IH]; [reflexivity|].
  destruct d as [|[|d]]; cbn [enc dt repeat app npre lead]; [rewrite IH; reflexivity|rewrite IH; reflexivity|].
  reflexivity.
Qed.
Lemma lead_dg w z : 2 * fidx w <= lead (dg w ++ z).
Proof.
  induction w as [|x w IH]; [cbn; lia|].
  destruct x; cbn [fidx dg pdig app lead Nat.leb]; lia.
Qed.
Lemma fidx_removelast w d : d <= fidx w -> d + 1 <= length w -> d <= fidx (removelast w).
Proof.
  revert d. induction w as [|x w IH]; intros d H1 H2; [cbn in *; lia|].
  destruct w as [|y w']; [cbn in *; lia|].
  change (removelast (x :: y :: w')) with (x :: removelast (y :: w')).
  destruct d as [|d]; [lia|].
  destruct x; cbn [fidx] in *; try lia; apply le_n_S, IH; cbn [length] in *; lia.
Qed.
Definition famP (F : fam) : nat := match F with FE P _ | FO P _ | FVE P | FVO P => P end.
Definition oddw (P s : nat) : nat := if s <=? Lp P then s - 1 else s - Lp P - 1.
Definition goodF (F : fam) (d s : nat) : bool :=
  match F with
  | FE P _ | FVE P => d <=? fidx (blk P s)
  | FO P _ | FVO P => if s =? 0 then false else d <=? fidx (blk P (oddw P s))
  end.
Lemma rcost_enc2 D : rcost (enc (2 :: D)) = 1 + 18 * lead D.
Proof. unfold rcost. cbn [enc dt repeat app tl]. rewrite npre_enc. reflexivity. Qed.
Lemma rcost_good F d s : famOK F -> d + 1 <= famP F -> goodF F d s = true ->
  1 + 36 * d <= rcost (fst (encF F s)).
Proof.
  intros HF HP HG. unfold encF, phiF. destruct F as [P T|P T|P|P]; cbn [famP goodF fst] in *.
  - apply Nat.leb_le in HG. unfold phiE. rewrite rcost_enc2.
    pose proof (lead_dg (blk P s) [O]). lia.
  - destruct (s =? 0) eqn:E0; [discriminate|]. apply Nat.leb_le in HG. unfold phiO, oddw in *. rewrite E0.
    destruct (s <=? Lp P); rewrite rcost_enc2; cbn [lead Nat.leb];
      pose proof (lead_dg (blk P (s - 1)) [O]); pose proof (lead_dg (blk P (s - Lp P - 1)) [O]); lia.
  - apply Nat.leb_le in HG. unfold phiVE, vbody. cbn [fst app]. rewrite rcost_enc2.
    pose proof (lead_dg (removelast (blk P s)) [phi_ (last (blk P s) pA)]).
    pose proof (fidx_removelast (blk P s) d HG ltac:(rewrite blk_len; lia)). lia.
  - destruct (s =? 0) eqn:E0; [discriminate|]. apply Nat.leb_le in HG.
    unfold phiVO, phiVO_hw, vbody, oddw in *. rewrite E0.
    destruct (s <=? Lp P); cbn [fst snd app]; rewrite rcost_enc2; cbn [lead Nat.leb];
      [pose proof (lead_dg (removelast (blk P (s - 1))) [phi_ (last (blk P (s - 1)) pA)]);
       pose proof (fidx_removelast (blk P (s - 1)) d HG ltac:(rewrite blk_len; lia))
      |pose proof (lead_dg (removelast (blk P (s - Lp P - 1))) [phi_ (last (blk P (s - Lp P - 1)) pA)]);
       pose proof (fidx_removelast (blk P (s - Lp P - 1)) d HG ltac:(rewrite blk_len; lia))]; lia.
Qed.
Fixpoint Spre (f : nat -> nat) (N : nat) : nat := match N with O => O | S N' => Spre f N' + f N' end.
Lemma Spre_le f g N : (forall j, j < N -> f j <= g j) -> Spre f N <= Spre g N.
Proof. induction N as [|N IH]; intro H; cbn [Spre]; [lia|]. assert (f N <= g N) by (apply H; lia). assert (Spre f N <= Spre g N) by (apply IH; intros; apply H; lia). lia. Qed.
Lemma Spre_add f g N : Spre (fun j => f j + g j) N = Spre f N + Spre g N.
Proof. induction N as [|N IH]; cbn [Spre]; lia. Qed.
Lemma Spre_mono f N M : N <= M -> Spre f N <= Spre f M.
Proof. intro H. induction H; cbn [Spre]; lia. Qed.
Definition shiftz (a : nat) (g : nat -> nat) (j : nat) : nat := if a <=? j then g (j - a) else O.
Lemma Spre_shiftz a g N : Spre (shiftz a g) N = Spre g (N - a).
Proof.
  induction N as [|N IH]; [reflexivity|]. cbn [Spre]. rewrite IH. unfold shiftz.
  destruct (Nat.leb_spec a N).
  - replace (S N - a) with (S (N - a)) by lia. cbn [Spre]. reflexivity.
  - replace (S N - a) with (N - a) by lia. lia.
Qed.
Lemma Spre_shiftz_le a g N : Spre (shiftz a g) N <= Spre g N.
Proof. rewrite Spre_shiftz. apply Spre_mono. lia. Qed.
Definition ind (c j : nat) : nat := if j =? c then 1 else O.
Lemma Spre_ind c N : Spre (ind c) N <= 1.
Proof.
  induction N as [|N IH]; cbn [Spre]; [lia|]. unfold ind at 2.
  destruct (Nat.eqb_spec N c); [|lia].
  subst. assert (Spre (ind c) c = O); [|lia].
  clear IH. assert (forall M, M <= c -> Spre (ind c) M = O) as HM; [|apply HM; lia].
  induction M as [|M IHM]; intro HMc; [reflexivity|]. cbn [Spre]. rewrite IHM by lia.
  unfold ind. destruct (Nat.eqb_spec M c); lia.
Qed.
Definition bad (d : nat) (w : list ps) : nat := if fidx w <? d then 1 else O.
Fixpoint Bu (d : nat) : nat := match d with O => O | S d' => 2 + 4 * Bu d' end.
Lemma bad_pt d p rho : let l := Lp p in let g := fun x => bad d (blk p x) in
  bad (S d) (blk (S p) rho) <=
  ind 0 rho + ind (2 * l + 1) rho + shiftz 1 g rho + shiftz (l + 1) g rho + shiftz (2 * l + 2) g rho + shiftz (3 * l + 2) g rho.
Proof.
  intros l g. pose proof (Lp_pos p) as Hl.
  assert (Hb : forall x w, x <> pBp -> x <> pDp -> bad (S d) (x :: w) = bad d w).
  { intros x w H1 H2. unfold bad. destruct x; try congruence; cbn [fidx]; reflexivity. }
  unfold ind, shiftz.
  destruct (Nat.eqb_spec rho 0) as [->|H0].
  { rewrite blkS_0. unfold bad. cbn [fidx Nat.ltb Nat.leb Nat.eqb]. lia. }
  destruct (Nat.leb_spec rho l) as [HD|HD].
  { rewrite (blkS_D p rho ltac:(unfold l in *; lia)), Hb by discriminate.
    destruct (Nat.leb_spec 1 rho); [|lia]. unfold g. lia. }
  destruct (Nat.leb_spec rho (2 * l)) as [HC|HC].
  { rewrite (blkS_C p rho ltac:(unfold l in *; lia)), Hb by discriminate.
    destruct (Nat.leb_spec (l + 1) rho); [|lia]. replace (rho - Lp p - 1) with (rho - (l + 1)) by (unfold l; lia).
    unfold g. lia. }
  destruct (Nat.eqb_spec rho (2 * l + 1)) as [HP|HP].
  { assert (bad (S d) (blk (S p) rho) <= 1) by (unfold bad; destruct (_ <? _); lia). lia. }
  destruct (Nat.leb_spec rho (3 * l + 1)) as [HB|HB].
  { rewrite (blkS_B p rho ltac:(unfold l in *; lia)), Hb by discriminate.
    destruct (Nat.leb_spec (2 * l + 2) rho); [|lia].
    replace (rho - 2 * Lp p - 2) with (rho - (2 * l + 2)) by (unfold l; lia). unfold g. lia. }
  rewrite (blkS_A p rho ltac:(unfold l in *; lia)), Hb by discriminate.
  destruct (Nat.leb_spec (3 * l + 2) rho); [|lia].
  replace (rho - 3 * Lp p - 2) with (rho - (3 * l + 2)) by (unfold l; lia). unfold g. lia.
Qed.
Theorem bad_count d : forall p N, d <= p -> Spre (fun x => bad d (blk p x)) N <= Bu d.
Proof.
  induction d as [|d IH]; intros p N Hp.
  - assert (Spre (fun x => bad 0 (blk p x)) N = O) as ->; [|cbn; lia].
    induction N as [|N IHN]; [reflexivity|]. cbn [Spre]. rewrite IHN. unfold bad.
    destruct (fidx (blk p N) <? 0) eqn:E; [apply Nat.ltb_lt in E; lia|reflexivity].
  - destruct p as [|p]; [lia|].
    set (l := Lp p). set (g := fun x => bad d (blk p x)).
    eapply Nat.le_trans; [apply Spre_le; intros j _; apply (bad_pt d p j)|].
    fold l g. rewrite !Spre_add.
    pose proof (Spre_ind 0 N). pose proof (Spre_ind (2 * l + 1) N).
    pose proof (Spre_shiftz_le 1 g N). pose proof (Spre_shiftz_le (l + 1) g N).
    pose proof (Spre_shiftz_le (2 * l + 2) g N). pose proof (Spre_shiftz_le (3 * l + 2) g N).
    pose proof (IH p N ltac:(lia)). fold g in H5. cbn [Bu]. lia.
Qed.
Lemma Bu_pow d : 3 * Bu d + 2 = 2 * 4 ^ d.
Proof. induction d as [|d IH]; [reflexivity|]. cbn [Bu]. rewrite Nat.pow_succ_r'. lia. Qed.
Definition badF (F : fam) (d s : nat) : nat := if goodF F d s then O else 1.
Lemma badF_count F d N : d <= famP F -> Spre (badF F d) N <= 2 * Bu d + 1.
Proof.
  intro HP. destruct F as [P T|P T|P|P]; cbn [famP] in HP.
  - match goal with |- Spre (badF ?F _) _ <= _ => assert (Spre (badF F d) N <= Spre (fun x => bad d (blk P x)) N) end; [|pose proof (bad_count d P N HP); lia].
        apply Spre_le. intros j _.
    unfold badF, goodF, bad. destruct (Nat.leb_spec d (fidx (blk P j))), (Nat.ltb_spec (fidx (blk P j)) d); lia.
  - set (g := fun x => bad d (blk P x)).
    eapply Nat.le_trans.
    + apply Spre_le with (g := fun j => ind 0 j + (shiftz 1 g j + shiftz (Lp P + 1) g j)). intros j _.
      unfold badF, goodF, ind, shiftz, oddw, g, bad.
      destruct (Nat.eqb_spec j 0); [lia|].
      destruct (Nat.leb_spec 1 j); [|lia].
      destruct (Nat.leb_spec j (Lp P)).
      * destruct (Nat.leb_spec d (fidx (blk P (j - 1)))), (Nat.ltb_spec (fidx (blk P (j - 1))) d); lia.
      * destruct (Nat.leb_spec (Lp P + 1) j); [|lia]. replace (j - Lp P - 1) with (j - (Lp P + 1)) by lia.
        destruct (Nat.leb_spec d (fidx (blk P (j - (Lp P + 1))))),
                 (Nat.ltb_spec (fidx (blk P (j - (Lp P + 1)))) d); lia.
    + rewrite !Spre_add. pose proof (Spre_ind 0 N).
      pose proof (Spre_shiftz_le 1 g N). pose proof (Spre_shiftz_le (Lp P + 1) g N).
      pose proof (bad_count d P N HP). fold g in H2. lia.
  - match goal with |- Spre (badF ?F _) _ <= _ => assert (Spre (badF F d) N <= Spre (fun x => bad d (blk P x)) N) end; [|pose proof (bad_count d P N HP); lia].
        apply Spre_le. intros j _.
    unfold badF, goodF, bad. destruct (Nat.leb_spec d (fidx (blk P j))), (Nat.ltb_spec (fidx (blk P j)) d); lia.
  - set (g := fun x => bad d (blk P x)).
    eapply Nat.le_trans.
    + apply Spre_le with (g := fun j => ind 0 j + (shiftz 1 g j + shiftz (Lp P + 1) g j)). intros j _.
      unfold badF, goodF, ind, shiftz, oddw, g, bad.
      destruct (Nat.eqb_spec j 0); [lia|].
      destruct (Nat.leb_spec 1 j); [|lia].
      destruct (Nat.leb_spec j (Lp P)).
      * destruct (Nat.leb_spec d (fidx (blk P (j - 1)))), (Nat.ltb_spec (fidx (blk P (j - 1))) d); lia.
      * destruct (Nat.leb_spec (Lp P + 1) j); [|lia]. replace (j - Lp P - 1) with (j - (Lp P + 1)) by lia.
        destruct (Nat.leb_spec d (fidx (blk P (j - (Lp P + 1))))),
                 (Nat.ltb_spec (fidx (blk P (j - (Lp P + 1)))) d); lia.
    + rewrite !Spre_add. pose proof (Spre_ind 0 N).
      pose proof (Spre_shiftz_le 1 g N). pose proof (Spre_shiftz_le (Lp P + 1) g N).
      pose proof (bad_count d P N HP). fold g in H2. lia.
Qed.
Lemma sumdown_Spre f s k : k <= S s -> sumdown f s k + Spre f (S s - k) = Spre f (S s).
Proof.
  revert s. induction k as [|k IH]; intros s Hk; cbn [sumdown]; [replace (S s - 0) with (S s) by lia; lia|].
  destruct s as [|s].
  - destruct k; [|lia]. cbn. lia.
  - specialize (IH s ltac:(lia)). replace (S s - 1) with s by lia. replace (S (S s) - S k) with (S s - k) by lia.
    cbn [Spre] in *. lia.
Qed.
Lemma sumdown_lb f b c s k : (forall x, c <= f x + c * b x) -> c * k <= sumdown f s k + c * sumdown b s k.
Proof.
  intro Hf. revert s. induction k as [|k IH]; intros s; cbn [sumdown]; [lia|].
  pose proof (Hf s). specialize (IH (s - 1)). nia.
Qed.
Lemma rcost_ge1 X : 1 <= rcost X.
Proof. unfold rcost. lia. Qed.
Definition jlb (d k : nat) : nat := Nat.max k (36 * d * (k - 2 * 4 ^ d)).
Theorem phi_jump_cost F s k d g l0 n r : famOK F -> s <= maxS F -> k <= s -> d + 1 <= famP F ->
  LBs (cfgR l0 n (enc (fst (phiF F s))) (tc (snd (phiF F s)) *> [0]^^(usedF F s k + g) *> r))
      (cfgR l0 (3 * k + n) (enc (fst (phiF F (s - k)))) (tc (snd (phiF F (s - k))) *> [0]^^g *> r))
      (jlb d k).
Proof.
  intros HF Hs Hk Hd. eapply LBs_weak; [apply phi_jump_lb; assumption|].
  set (f := fun x => rcost (fst (encF F x))).
  assert (H1 : k <= sumdown f s k).
  { clear. revert s. induction k as [|k IH]; intro s; cbn [sumdown]; [lia|].
    specialize (IH (s - 1)). pose proof (rcost_ge1 (fst (encF F s))). unfold f at 1. lia. }
  assert (H2 : (36 * d) * k <= sumdown f s k + (36 * d) * sumdown (badF F d) s k).
  { apply sumdown_lb. intro x. unfold badF. destruct (goodF F d x) eqn:E; [|lia].
    pose proof (rcost_good F d x HF Hd E). unfold f. lia. }
  assert (H3 : sumdown (badF F d) s k <= 2 * 4 ^ d).
  { pose proof (sumdown_Spre (badF F d) s k ltac:(lia)).
    pose proof (badF_count F d (S s) ltac:(lia)). pose proof (Bu_pow d). lia. }
  unfold jlb. apply Nat.max_lub; [exact H1|]. nia.
Qed.
Definition jlbN (d k : N) : N := N.max k (36 * d * (k - 2 * 4 ^ d)).
Lemma jlbN_eq d k : N.to_nat (jlbN d k) = jlb (N.to_nat d) (N.to_nat k).
Proof.
  unfold jlbN, jlb. rewrite N2Nat.inj_max, !N2Nat.inj_mul, N2Nat.inj_sub, N2Nat.inj_mul, N2Nat.inj_pow.
  reflexivity.
Qed.
Theorem phi_jump_N_cost F (s k b d : N) l0 n r : famOK F -> (s <= maxSN F)%N -> (k <= s)%N ->
  (usedFN F s k <= b)%N -> N.to_nat d + 1 <= famP F ->
  LBs (cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> [S0]^^(N.to_nat b) *> r))
      (cfgR l0 (3 * N.to_nat k + n) (enc (fst (phiFN F (s - k))))
            (tc (snd (phiFN F (s - k))) *> [S0]^^(N.to_nat (b - usedFN F s k)) *> r))
      (N.to_nat (jlbN d k)).
Proof.
  intros HF Hs Hk Hb Hd. rewrite jlbN_eq.
  rewrite <- (N2Nat.id s), <- (N2Nat.id k) in *. rewrite <- Nat2N.inj_sub, !phiFN_eq.
  rewrite usedFN_eq in *. rewrite maxSN_eq in Hs. rewrite !Nat2N.id.
  replace (N.to_nat b) with (usedF F (N.to_nat s) (N.to_nat k) + N.to_nat (b - N.of_nat (usedF F (N.to_nat s) (N.to_nat k))))%nat by lia.
  apply phi_jump_cost; [exact HF | lia | lia | exact Hd].
Qed.
