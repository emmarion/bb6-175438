From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e0_cost.
From Coq Require Import List Arith Lia NArith.
Import ListNotations.
Fixpoint npre1 (W : list rt) : nat := match W with T0 :: W' => npre1 W' | T1 :: W' => S (npre1 W') | _ => 0 end.
Lemma st_T1n6 l L R r : LBs (CBr l L (T1 :: R) r) (CBr l (3 :: L) R r) 6.
Proof. unfold CBr. cbn [rs rc]. apply LBs_ms, (c_sw1n (ls l L) (rs R r)). Qed.
Lemma pre_push2 W : forall K l r, LBs (CBr l K W r) (CBr l (pstack W ++ K) (dpre W) r) (3 * npre W + 3 * npre1 W).
Proof.
  induction W as [|[] W IH]; intros K l r; cbn [pstack dpre npre npre1];
    try (exists O; split; [lia|apply multistep_0]).
  - replace (3 * S (npre W) + 3 * npre1 W) with (3 + (3 * npre W + 3 * npre1 W)) by lia.
    eapply LBs_trans; [apply st_T0n|]. rewrite <- app_assoc. apply IH.
  - replace (3 * S (npre W) + 3 * S (npre1 W)) with (6 + (3 * npre W + 3 * npre1 W)) by lia.
    eapply LBs_trans; [apply st_T1n6|]. rewrite <- app_assoc. apply IH.
Qed.
Definition rcost2 (X : list rt) : nat := rcost X + 3 * npre1 (tl (tl X)).
Theorem roundT_lb2 X T Y T' c l0 n r : roundT X T = Some (Y, T', c) ->
  LBs (cfgR l0 n X (tc T *> [0]^^c *> r)) (cfgR l0 (3 + n) Y (tc T' *> r)) (rcost2 X).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [roundT] in H; try discriminate.
  unfold rcost2, rcost. cbn [tl].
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
      eapply LBs_trans; [apply (pre_push2 W [3] l r')|].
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
      eapply LBs_trans; [apply (pre_push2 W [3] l r')|].
      eapply LBs_trans; [apply LBs_ev, H1|].
      eapply LBs_trans; [apply LBs_ev, H2|]. exact H4.
    + lia.
Qed.
Fixpoint costC2 (k : nat) (X : list rt) (T : tailT) : nat :=
  match k with
  | O => O
  | S k' => match roundT X T with Some (Y, T', _) => rcost2 X + costC2 k' Y T' | None => O end
  end.
Theorem iterC_lb2 k : forall X T Z T' u l0 n g r, iterC k X T = Some (Z, T', u) ->
  LBs (cfgR l0 n X (tc T *> [0]^^(u + g) *> r)) (cfgR l0 (3 * k + n) Z (tc T' *> [0]^^g *> r)) (costC2 k X T).
Proof.
  induction k as [|k IH]; intros X T Z T' u l0 n g r H; cbn [iterC costC2] in *.
  - inversion H; subst. exists O. split; [lia|]. replace (3 * O + n) with n by lia. apply multistep_0.
  - destruct (roundT X T) as [[[Y T1] c]|] eqn:HR; [|discriminate].
    destruct (iterC k Y T1) as [[[Z1 T2] u1]|] eqn:HI; [|discriminate]. inversion H; subst.
    pose proof (roundT_lb2 _ _ _ _ _ l0 n ([0]^^(u1 + g) *> r) HR) as H1.
    pose proof (IH _ _ _ _ _ l0 (3 + n) g r HI) as H2.
    rewrite <- Nat.add_assoc, zeros_add.
    eapply LBs_trans; [exact H1|].
    replace (3 * S k + n) with (3 * k + (3 + n)) by lia. exact H2.
Qed.
Lemma costC2_phi F : famOK F -> forall k s, s <= maxS F -> k <= s ->
  costC2 k (fst (encF F s)) (snd (encF F s)) = sumdown (fun x => rcost2 (fst (encF F x))) s k.
Proof.
  intros HF k. induction k as [|k IH]; intros s Hs Hk; [reflexivity|].
  cbn [costC2 sumdown]. destruct (phiF_step F HF s ltac:(lia)) as [c Hc]. rewrite Hc.
  rewrite IH by lia. reflexivity.
Qed.
Theorem phi_jump_lb2 F s k g l0 n r : famOK F -> s <= maxS F -> k <= s ->
  LBs (cfgR l0 n (enc (fst (phiF F s))) (tc (snd (phiF F s)) *> [0]^^(usedF F s k + g) *> r))
      (cfgR l0 (3 * k + n) (enc (fst (phiF F (s - k)))) (tc (snd (phiF F (s - k))) *> [0]^^g *> r))
      (sumdown (fun x => rcost2 (fst (encF F x))) s k).
Proof.
  intros HF Hs Hk. rewrite <- (costC2_phi F HF k s Hs Hk).
  exact (iterC_lb2 _ _ _ _ _ _ l0 n g r (phiF_iterC F s k HF Hs Hk)).
Qed.
Local Open Scope nat_scope.
Definition ones (x : ps) : nat := match x with pA => 1 | pB => 2 | pD => 1 | _ => 0 end.
Definition oj (j : nat) (w : list ps) : nat := ones (nth j w pC).
Lemma ones_le x : ones x <= 2. Proof. destruct x; cbn; lia. Qed.
Definition win (a l : nat) (g : nat -> nat) (x : nat) : nat := if andb (a <=? x) (x <? a + l) then g (x - a) else O.
Lemma Spre_win a l g N : Spre (win a l g) N = Spre g (Nat.min l (N - a)).
Proof.
  induction N as [|N IH]; [cbn [Spre]; rewrite Nat.sub_0_l, Nat.min_0_r; reflexivity|].
  cbn [Spre]. rewrite IH. unfold win.
  destruct (Nat.leb_spec a N), (Nat.ltb_spec N (a + l)); cbn [andb].
  - assert (E : Nat.min l (S N - a) = S (Nat.min l (N - a))) by lia. rewrite E. cbn [Spre].
    assert (E2 : Nat.min l (N - a) = N - a) by lia. rewrite E2. reflexivity.
  - assert (E : Nat.min l (S N - a) = Nat.min l (N - a)) by lia. rewrite E. lia.
  - assert (E : Nat.min l (S N - a) = Nat.min l (N - a)) by lia. rewrite E. lia.
  - assert (E : Nat.min l (S N - a) = Nat.min l (N - a)) by lia. rewrite E. lia.
Qed.
Definition pt (c v x : nat) : nat := if x =? c then v else O.
Lemma Spre_pt c v N : Spre (pt c v) N = if c <? N then v else O.
Proof.
  induction N as [|N IH]; [reflexivity|]. cbn [Spre]. rewrite IH. unfold pt.
  destruct (Nat.ltb_spec c N), (Nat.eqb_spec N c), (Nat.ltb_spec c (S N)); lia.
Qed.
Lemma Spre_const1 N : Spre (fun _ => 1) N = N.
Proof. induction N; cbn [Spre]; lia. Qed.
Lemma Spre_ext f g N : (forall x, f x = g x) -> Spre f N = Spre g N.
Proof. intro H. induction N; cbn [Spre]; [reflexivity|]. rewrite IHN, H. reflexivity. Qed.
Lemma Spre_scale c f N : Spre (fun x => c * f x) N = c * Spre f N.
Proof. induction N; cbn [Spre]; lia. Qed.
Ltac tests := repeat match goal with
  | |- context [?a <=? ?b] => destruct (Nat.leb_spec a b)
  | |- context [?a <? ?b] => destruct (Nat.ltb_spec a b)
  | |- context [?a =? ?b] => destruct (Nat.eqb_spec a b)
  end; cbn [andb]; try lia.
Lemma oj0_dec q x : let l := Lp q in
  oj 0 (blk (S q) x) = win 1 l (fun _ => 1) x + 2 * win (2 * l + 2) l (fun _ => 1) x + shiftz (3 * l + 2) (fun _ => 1) x.
Proof.
  intro l. subst l. pose proof (Lp_pos q) as Hl. unfold win, shiftz, oj.
  destruct (Nat.eqb_spec x 0) as [->|H0]; [rewrite blkS_0; cbn [nth ones]; tests|].
  destruct (Nat.leb_spec x (Lp q)) as [HD|HD].
  { rewrite (blkS_D q x ltac:(lia)). cbn [nth ones]. tests. }
  destruct (Nat.leb_spec x (2 * Lp q)) as [HC|HC].
  { rewrite (blkS_C q x ltac:(lia)). cbn [nth ones]. tests. }
  destruct (Nat.eqb_spec x (2 * Lp q + 1)) as [HP|HP].
  { rewrite (blkS_b q x ltac:(lia)). cbn [nth ones]. tests. }
  destruct (Nat.leb_spec x (3 * Lp q + 1)) as [HB|HB].
  { rewrite (blkS_B q x ltac:(lia)). cbn [nth ones]. tests. }
  rewrite (blkS_A q x ltac:(lia)). cbn [nth ones]. tests.
Qed.
Lemma ojS_dec j q x : let l := Lp q in let g := fun y => oj j (blk q y) in
  oj (S j) (blk (S q) x) = pt 0 (g (l - 1)) x + win 1 l g x + win (l + 1) l g x + pt (2 * l + 1) (g (l - 1)) x
                           + win (2 * l + 2) l g x + shiftz (3 * l + 2) g x.
Proof.
  intros l g. subst l g. pose proof (Lp_pos q) as Hl. unfold win, shiftz, pt, oj.
  destruct (Nat.eqb_spec x 0) as [->|H0]; [rewrite blkS_0; cbn [nth]; tests|].
  destruct (Nat.leb_spec x (Lp q)) as [HD|HD].
  { rewrite (blkS_D q x ltac:(lia)). cbn [nth]. tests. }
  destruct (Nat.leb_spec x (2 * Lp q)) as [HC|HC].
  { rewrite (blkS_C q x ltac:(lia)). cbn [nth]. tests.
    replace (x - Lp q - 1) with (x - (Lp q + 1)) by lia. lia. }
  destruct (Nat.eqb_spec x (2 * Lp q + 1)) as [HP|HP].
  { rewrite (blkS_b q x ltac:(lia)). cbn [nth]. tests. }
  destruct (Nat.leb_spec x (3 * Lp q + 1)) as [HB|HB].
  { rewrite (blkS_B q x ltac:(lia)). cbn [nth]. tests.
    replace (x - 2 * Lp q - 2) with (x - (2 * Lp q + 2)) by lia. lia. }
  rewrite (blkS_A q x ltac:(lia)). cbn [nth]. tests.
  replace (x - 3 * Lp q - 2) with (x - (3 * Lp q + 2)) by lia. lia.
Qed.
Fixpoint Gd (j : nat) : nat := match j with O => 2 | S j' => 4 * Gd j' + 2 end.
Fixpoint Ed (j p : nat) : nat := match j with O => Lp (p - 1) + 2 | S j' => Ed j' (p - 1) + 3 * Gd j' + 2 end.
Definition SO (j p N : nat) : nat := Spre (fun x => oj j (blk p x)) N.
Lemma SO0 q N : let l := Lp q in
  SO 0 (S q) N = Nat.min l (N - 1) + 2 * Nat.min l (N - (2 * l + 2)) + (N - (3 * l + 2)).
Proof.
  intro l. unfold SO. rewrite (Spre_ext _ _ N (oj0_dec q)). fold l.
  rewrite !Spre_add, Spre_scale, !Spre_win, Spre_shiftz, !Spre_const1. reflexivity.
Qed.
Lemma SOS j q N : let l := Lp q in let v := oj j (blk q (l - 1)) in
  SO (S j) (S q) N = (if 0 <? N then v else 0) + SO j q (Nat.min l (N - 1)) + SO j q (Nat.min l (N - (l + 1)))
    + (if 2 * l + 1 <? N then v else 0) + SO j q (Nat.min l (N - (2 * l + 2))) + SO j q (N - (3 * l + 2)).
Proof.
  intros l v. unfold SO. rewrite (Spre_ext _ _ N (ojS_dec j q)). fold l.
  rewrite !Spre_add, !Spre_pt, !Spre_win, Spre_shiftz. reflexivity.
Qed.
Lemma SO_last j q : 1 <= Lp q -> SO j q (Lp q - 1) + oj j (blk q (Lp q - 1)) = SO j q (Lp q).
Proof. intro H. unfold SO. replace (Lp q) with (S (Lp q - 1)) at 3 by lia. cbn [Spre]. reflexivity. Qed.
Theorem one_bounds j : forall p, j < p ->
  (forall N, N <= SO j p N + Ed j p /\ SO j p N <= N + Ed j p) /\
  (Lp p <= SO j p (Lp p) + Gd j /\ SO j p (Lp p) <= Lp p + Gd j).
Proof.
  induction j as [|j IH]; intros p Hp; destruct p as [|q]; [lia| |lia|].
  - pose proof (Lp_pos q) as Hl. cbn [Ed Gd]. replace (S q - 1) with q by lia.
    split; [intro N; rewrite SO0; lia|]. cbn [Lp]. rewrite SO0. lia.
  - pose proof (Lp_pos q) as Hl. destruct (IH q ltac:(lia)) as [HP [HF1 HF2]].
    cbn [Ed Gd]. replace (S q - 1) with q by lia.
    set (l := Lp q) in *. set (v := oj j (blk q (l - 1))).
    assert (Hv : v <= 2) by apply ones_le.
    pose proof (SO_last j q Hl) as HL. fold l v in HL.
    assert (H0 : SO j q 0 = 0) by reflexivity.
    assert (key : forall N, N <= SO (S j) (S q) N + (Ed j q + 3 * Gd j + 2) /\
                            SO (S j) (S q) N <= N + (Ed j q + 3 * Gd j + 2)).
    { intro N. rewrite SOS. fold l v.
      destruct (Nat.leb_spec N (l + 1)).
      - replace (Nat.min l (N - (l + 1))) with 0 by lia. replace (Nat.min l (N - (2 * l + 2))) with 0 by lia.
        replace (N - (3 * l + 2)) with 0 by lia. replace (Nat.min l (N - 1)) with (N - 1) by lia.
        destruct (HP (N - 1)). rewrite H0.
        destruct (Nat.ltb_spec 0 N), (Nat.ltb_spec (2 * l + 1) N); lia.
      - destruct (Nat.leb_spec N (2 * l + 1)).
        + replace (Nat.min l (N - 1)) with l by lia. replace (Nat.min l (N - (2 * l + 2))) with 0 by lia.
          replace (N - (3 * l + 2)) with 0 by lia. replace (Nat.min l (N - (l + 1))) with (N - (l + 1)) by lia.
          destruct (HP (N - (l + 1))). rewrite H0.
          destruct (Nat.ltb_spec 0 N), (Nat.ltb_spec (2 * l + 1) N); lia.
        + destruct (Nat.leb_spec N (3 * l + 2)).
          * replace (Nat.min l (N - 1)) with l by lia. replace (Nat.min l (N - (l + 1))) with l by lia.
            replace (N - (3 * l + 2)) with 0 by lia. replace (Nat.min l (N - (2 * l + 2))) with (N - (2 * l + 2)) by lia.
            destruct (HP (N - (2 * l + 2))). rewrite H0.
            destruct (Nat.ltb_spec 0 N), (Nat.ltb_spec (2 * l + 1) N); lia.
          * replace (Nat.min l (N - 1)) with l by lia. replace (Nat.min l (N - (l + 1))) with l by lia.
            replace (Nat.min l (N - (2 * l + 2))) with l by lia.
            destruct (HP (N - (3 * l + 2))).
            destruct (Nat.ltb_spec 0 N), (Nat.ltb_spec (2 * l + 1) N); lia. }
    split; [exact key|].
    cbn [Lp]. fold l. rewrite SOS. fold l v.
    replace (Nat.min l (4 * l + 1 - 1)) with l by lia. replace (Nat.min l (4 * l + 1 - (l + 1))) with l by lia.
    replace (Nat.min l (4 * l + 1 - (2 * l + 2))) with l by lia. replace (4 * l + 1 - (3 * l + 2)) with (l - 1) by lia.
    destruct (Nat.ltb_spec 0 (4 * l + 1)), (Nat.ltb_spec (2 * l + 1) (4 * l + 1)); lia.
Qed.
Lemma one_window j p s k : j < p -> k <= S s -> k <= sumdown (fun x => oj j (blk p x)) s k + 2 * Ed j p.
Proof.
  intros Hj Hk. pose proof (sumdown_Spre (fun x => oj j (blk p x)) s k Hk) as H.
  destruct (one_bounds j p Hj) as [HB _]. destruct (HB (S s)) as [H1 _]. destruct (HB (S s - k)) as [_ H2].
  unfold SO in *. lia.
Qed.
Fixpoint sjf (d : nat) (f : nat -> nat) : nat := match d with O => 0 | S d' => f 0 + sjf d' (fun j => f (S j)) end.
Lemma sjf_le d : forall f g, (forall j, j < d -> f j <= g j) -> sjf d f <= sjf d g.
Proof. induction d as [|d IH]; intros f g H; cbn [sjf]; [lia|]. pose proof (H 0 ltac:(lia)). pose proof (IH (fun j => f (S j)) (fun j => g (S j)) ltac:(intros; apply H; lia)). lia. Qed.
Lemma sjf_add d : forall f g, sjf d (fun j => f j + g j) = sjf d f + sjf d g.
Proof. induction d as [|d IH]; intros f g; cbn [sjf]; [lia|]. rewrite (IH (fun j => f (S j)) (fun j => g (S j))). lia. Qed.
Lemma sjf_const d c : sjf d (fun _ => c) = d * c.
Proof. induction d as [|d IH]; cbn [sjf]; [lia|]. rewrite IH. lia. Qed.
Lemma sjf_scale d : forall c f, sjf d (fun j => c * f j) = c * sjf d f.
Proof. induction d as [|d IH]; intros c f; cbn [sjf]; [lia|]. rewrite (IH c (fun j => f (S j))). lia. Qed.
Lemma sjf_lb d a : forall f g, (forall j, j < d -> a <= f j + g j) -> d * a <= sjf d f + sjf d g.
Proof. intros f g H. rewrite <- sjf_add, <- sjf_const. apply sjf_le. exact H. Qed.
Lemma sumdown_sjf d : forall h s k, sumdown (fun x => sjf d (fun j => h j x)) s k = sjf d (fun j => sumdown (h j) s k).
Proof.
  induction d as [|d IH]; intros h s k; cbn [sjf].
  - induction k as [|k IHk] in s |- *; cbn [sumdown]; [reflexivity|]. rewrite IHk. reflexivity.
  - rewrite <- (IH (fun j => h (S j))).
    induction k as [|k IHk] in s |- *; cbn [sumdown]; [reflexivity|]. rewrite IHk. lia.
Qed.
Lemma sumdown_le f g s k : (forall x, f x <= g x) -> sumdown f s k <= sumdown g s k.
Proof. intro H. revert s. induction k as [|k IH]; intro s; cbn [sumdown]; [lia|]. specialize (H s). specialize (IH (s - 1)). lia. Qed.
Lemma sumdown_add f g s k : sumdown (fun x => f x + g x) s k = sumdown f s k + sumdown g s k.
Proof. revert s. induction k as [|k IH]; intro s; cbn [sumdown]; [lia|]. rewrite IH. lia. Qed.
Lemma sumdown_scale c f s k : sumdown (fun x => c * f x) s k = c * sumdown f s k.
Proof. revert s. induction k as [|k IH]; intro s; cbn [sumdown]; [lia|]. rewrite IH. lia. Qed.
Lemma sumdown_const c s k : sumdown (fun _ => c) s k = k * c.
Proof. revert s. induction k as [|k IH]; intro s; cbn [sumdown]; [lia|]. rewrite IH. lia. Qed.
Fixpoint lead1 (D : list nat) : nat :=
  match D with [] => 0 | d :: D' => if d <=? 1 then d + lead1 D' else 0 end.
Lemma npre1_enc D : npre1 (enc D) = lead1 D.
Proof.
  induction D as [|d D IH]; [reflexivity|].
  destruct d as [|[|d]]; cbn [enc dt repeat app npre1 lead1 Nat.leb]; [rewrite IH; reflexivity|rewrite IH; reflexivity|].
  reflexivity.
Qed.
Lemma npre1_tl2 D : npre1 (tl (tl (enc (2 :: D)))) = lead1 D.
Proof. cbn [enc dt repeat app tl]. apply npre1_enc. Qed.
Lemma lead1_dg w z : forall d, d <= fidx w -> sjf d (fun j => oj j w) <= lead1 (dg w ++ z).
Proof.
  induction w as [|x w IH]; intros d Hd; [cbn in Hd; replace d with 0 by lia; cbn; lia|].
  destruct d as [|d]; [cbn; lia|].
  destruct x; cbn [fidx] in Hd; try lia; unfold oj in *; cbn [sjf dg pdig app lead1 Nat.leb nth ones];
    specialize (IH d ltac:(lia)); lia.
Qed.
Lemma sjf_oj_le d w : sjf d (fun j => oj j w) <= 2 * d.
Proof. replace (2 * d) with (d * 2) by lia. rewrite <- sjf_const. apply sjf_le. intros. apply ones_le. Qed.
Lemma sjf_removelast d w : d + 1 <= length w -> sjf d (fun j => oj j (removelast w)) = sjf d (fun j => oj j w).
Proof.
  intro H. revert w H. induction d as [|d IH]; intros w H; [reflexivity|].
  destruct w as [|x w]; [cbn in H; lia|]. destruct w as [|y w']; [cbn in H; lia|].
  change (removelast (x :: y :: w')) with (x :: removelast (y :: w')). cbn [sjf].
  unfold oj at 1 3. cbn [nth]. f_equal.
  change (sjf d (fun j => oj j (removelast (y :: w'))) = sjf d (fun j => oj j (y :: w'))).
  apply IH. cbn [length] in *. lia.
Qed.
Definition hF (F : fam) (j x : nat) : nat :=
  match F with
  | FE P _ | FVE P => oj j (blk P x)
  | FO P _ | FVO P => if x =? 0 then 0 else oj j (blk P (oddw P x))
  end.
Lemma rcost2_state F d x : famOK F -> d + 1 <= famP F ->
  1 + 36 * d + 3 * sjf d (fun j => hF F j x) <= rcost2 (fst (encF F x)) + 42 * d * badF F d x.
Proof.
  intros HF HP. pose proof (sjf_oj_le d) as Hs.
  unfold badF. destruct (goodF F d x) eqn:HG.
  2: { assert (sjf d (fun j => hF F j x) <= 2 * d).
       { replace (2 * d) with (d * 2) by lia. rewrite <- sjf_const. apply sjf_le. intros. unfold hF. destruct F; try destruct (x =? 0); try lia; apply ones_le. }
       unfold rcost2. pose proof (rcost_ge1 (fst (encF F x))). lia. }
  pose proof (rcost_good F d x HF HP HG) as H1. unfold rcost2.
  assert (H2 : sjf d (fun j => hF F j x) <= npre1 (tl (tl (fst (encF F x))))); [|lia].
  unfold encF, phiF. destruct F as [P T|P T|P|P]; cbn [famP goodF fst hF] in *.
  - apply Nat.leb_le in HG. unfold phiE. rewrite npre1_tl2. apply lead1_dg. exact HG.
  - destruct (x =? 0) eqn:E0; [discriminate|]. apply Nat.leb_le in HG. unfold phiO, oddw in *. rewrite E0.
    destruct (x <=? Lp P); rewrite npre1_tl2; cbn [lead1 Nat.leb];
      pose proof (lead1_dg _ [O] d HG); lia.
  - apply Nat.leb_le in HG. unfold phiVE, vbody. cbn [fst]. rewrite npre1_tl2. cbn [app].
    pose proof (fidx_removelast (blk P x) d HG ltac:(rewrite blk_len; lia)) as HR.
    pose proof (lead1_dg (removelast (blk P x)) [phi_ (last (blk P x) pA)] d HR).
    rewrite sjf_removelast in H by (rewrite blk_len; lia). lia.
  - destruct (x =? 0) eqn:E0; [discriminate|]. apply Nat.leb_le in HG.
    unfold phiVO, phiVO_hw, vbody, oddw in *. rewrite E0.
    destruct (x <=? Lp P); cbn [fst snd]; rewrite npre1_tl2; cbn [app lead1 Nat.leb];
      [pose proof (fidx_removelast (blk P (x - 1)) d HG ltac:(rewrite blk_len; lia)) as HR;
       pose proof (lead1_dg (removelast (blk P (x - 1))) [phi_ (last (blk P (x - 1)) pA)] d HR);
       rewrite sjf_removelast in H by (rewrite blk_len; lia)
      |pose proof (fidx_removelast (blk P (x - Lp P - 1)) d HG ltac:(rewrite blk_len; lia)) as HR;
       pose proof (lead1_dg (removelast (blk P (x - Lp P - 1))) [phi_ (last (blk P (x - Lp P - 1)) pA)] d HR);
       rewrite sjf_removelast in H by (rewrite blk_len; lia)]; lia.
Qed.
Lemma hO_dec j P x : let L := Lp P in let g := fun y => oj j (blk P y) in
  (if x =? 0 then 0 else oj j (blk P (oddw P x))) = win 1 L g x + shiftz (L + 1) g x.
Proof.
  intros L g. subst L g. unfold win, shiftz, oddw. tests.
  replace (x - (Lp P + 1)) with (x - Lp P - 1) by lia. reflexivity.
Qed.
Lemma sumdown_ext f g s k : (forall x, f x = g x) -> sumdown f s k = sumdown g s k.
Proof. intro H. revert s. induction k as [|k IH]; intro s; cbn [sumdown]; [reflexivity|]. rewrite H, IH. reflexivity. Qed.
Lemma hO_window j P s k : j < P -> k <= S s ->
  k <= sumdown (fun x => if x =? 0 then 0 else oj j (blk P (oddw P x))) s k + (1 + 4 * Ed j P).
Proof.
  intros Hj Hk.
  pose proof (sumdown_Spre (fun x => if x =? 0 then 0 else oj j (blk P (oddw P x))) s k Hk) as H.
  rewrite !(Spre_ext _ _ _ (hO_dec j P)) in H. rewrite !Spre_add, !Spre_win, !Spre_shiftz in H.
  destruct (one_bounds j P Hj) as [HB _]. unfold SO in HB.
  destruct (HB (Nat.min (Lp P) (S s - 1))) as [H1 _]. destruct (HB (S s - (Lp P + 1))) as [H2 _].
  destruct (HB (Nat.min (Lp P) (S s - k - 1))) as [_ H3]. destruct (HB (S s - k - (Lp P + 1))) as [_ H4]. lia.
Qed.
Lemma hF_window F j s k : j < famP F -> k <= S s ->
  k <= sumdown (hF F j) s k + (1 + 4 * Ed j (famP F)).
Proof.
  intros Hj Hk. destruct F as [P T|P T|P|P]; cbn [famP] in *.
  - rewrite (sumdown_ext _ (fun x => oj j (blk P x))) by reflexivity. pose proof (one_window j P s k Hj Hk); lia.
  - rewrite (sumdown_ext _ (fun x => if x =? 0 then 0 else oj j (blk P (oddw P x)))) by reflexivity. apply hO_window; assumption.
  - rewrite (sumdown_ext _ (fun x => oj j (blk P x))) by reflexivity. pose proof (one_window j P s k Hj Hk); lia.
  - rewrite (sumdown_ext _ (fun x => if x =? 0 then 0 else oj j (blk P (oddw P x)))) by reflexivity. apply hO_window; assumption.
Qed.
Lemma Gd_le j : Gd j + 2 <= 4 ^ (j + 1).
Proof.
  induction j as [|j IH]; cbn [Gd]; [cbn; lia|].
  replace (4 ^ (S j + 1)) with (4 * 4 ^ (j + 1)) by (rewrite <- Nat.pow_succ_r'; f_equal; lia). lia.
Qed.
Lemma Ed_le j : forall p, j < p -> Ed j p <= Lp (p - j - 1) + 2 + 4 ^ (j + 1).
Proof.
  induction j as [|j IH]; intros p Hp; cbn [Ed].
  - replace (p - 0 - 1) with (p - 1) by lia. cbn. lia.
  - pose proof (IH (p - 1) ltac:(lia)). pose proof (Gd_le j).
    replace (p - 1 - j - 1) with (p - S j - 1) in H by lia.
    replace (4 ^ (S j + 1)) with (4 * 4 ^ (j + 1)) by (rewrite <- Nat.pow_succ_r'; f_equal; lia). lia.
Qed.
Lemma sjf_ext d : forall f g, (forall j, j < d -> f j = g j) -> sjf d f = sjf d g.
Proof. induction d as [|d IH]; intros f g H; cbn [sjf]; [reflexivity|]. rewrite (H 0 ltac:(lia)). f_equal. apply IH. intros. apply H. lia. Qed.
Lemma sum4 d : forall c, sjf d (fun j => 4 ^ (j + c)) * 3 + 4 ^ c <= 4 ^ (d + c).
Proof.
  induction d as [|d IH]; intro c; cbn [sjf]; [cbn; lia|].
  specialize (IH (S c)).
  assert (E : sjf d (fun j => 4 ^ (S j + c)) = sjf d (fun j => 4 ^ (j + S c))) by (apply sjf_ext; intros; f_equal; lia).
  rewrite E. replace (S d + c) with (d + S c) by lia. replace (0 + c) with c by lia.
  rewrite Nat.pow_succ_r' in IH. lia.
Qed.
Lemma sumLp d : forall P, d <= P -> sjf d (fun j => Lp (P - j - 1)) + 1 <= Lp P.
Proof.
  induction d as [|d IH]; intros P HP; cbn [sjf]; [pose proof (Lp_pos P); lia|].
  destruct P as [|P]; [lia|]. specialize (IH P ltac:(lia)).
  assert (E : sjf d (fun j => Lp (S P - S j - 1)) = sjf d (fun j => Lp (P - j - 1))).
  { apply sjf_ext. intros j _. f_equal; lia. }
  rewrite E. replace (S P - 0 - 1) with P by lia. cbn [Lp]. lia.
Qed.
Definition TEb (d P : nat) : nat := 9 * d + 4 * Lp P + 4 ^ (d + 2).
Lemma TE_le d P : d <= P -> sjf d (fun j => 1 + 4 * Ed j P) <= TEb d P.
Proof.
  intro HdP.
  eapply Nat.le_trans.
  - apply (sjf_le d _ (fun j => 9 + 4 * Lp (P - j - 1) + 4 ^ (j + 2))). intros j Hj.
    pose proof (Ed_le j P ltac:(lia)).
    replace (4 ^ (j + 2)) with (4 * 4 ^ (j + 1)) by (rewrite <- Nat.pow_succ_r'; f_equal; lia). lia.
  - rewrite !sjf_add, sjf_const, sjf_scale. pose proof (sumLp d P HdP). pose proof (sum4 d 2).
    unfold TEb. lia.
Qed.
Definition jlb2 (d k P : nat) : nat := Nat.max k (39 * d * k - (3 * TEb d P + 84 * d * 4 ^ d)).
Theorem phi_jump_cost2 F s k d g l0 n r : famOK F -> s <= maxS F -> k <= s -> d + 1 <= famP F ->
  LBs (cfgR l0 n (enc (fst (phiF F s))) (tc (snd (phiF F s)) *> [S0]^^(usedF F s k + g) *> r))
      (cfgR l0 (3 * k + n) (enc (fst (phiF F (s - k)))) (tc (snd (phiF F (s - k))) *> [S0]^^g *> r))
      (jlb2 d k (famP F)).
Proof.
  intros HF Hs Hk Hd. eapply LBs_weak; [apply phi_jump_lb2; assumption|].
  set (f2 := fun x => rcost2 (fst (encF F x))).
  assert (H1 : k <= sumdown f2 s k).
  { clear. revert s. induction k as [|k IH]; intro s; cbn [sumdown]; [lia|].
    specialize (IH (s - 1)). pose proof (rcost_ge1 (fst (encF F s))). unfold f2 at 1, rcost2. lia. }
  assert (H2 : sumdown (fun x => (1 + 36 * d) + 3 * sjf d (fun j => hF F j x)) s k <=
               sumdown (fun x => f2 x + 42 * d * badF F d x) s k).
  { apply sumdown_le. intro x. pose proof (rcost2_state F d x HF Hd). unfold f2. lia. }
  assert (E : sumdown (fun x => sjf d (fun j => hF F j x)) s k = sjf d (fun j => sumdown (hF F j) s k))
    by exact (sumdown_sjf d (fun j x => hF F j x) s k).
  assert (E2 : sumdown (fun x => (1 + 36 * d) + 3 * sjf d (fun j => hF F j x)) s k =
                k * (1 + 36 * d) + 3 * sjf d (fun j => sumdown (hF F j) s k)).
  { rewrite sumdown_add, sumdown_const. f_equal. rewrite <- E.
    exact (sumdown_scale 3 (fun x => sjf d (fun j => hF F j x)) s k). }
  assert (E3 : sumdown (fun x => f2 x + 42 * d * badF F d x) s k = sumdown f2 s k + 42 * d * sumdown (badF F d) s k).
  { rewrite sumdown_add. f_equal. exact (sumdown_scale (42 * d) (badF F d) s k). }
  rewrite E2, E3 in H2.
  assert (Hw : d * k <= sjf d (fun j => sumdown (hF F j) s k) + sjf d (fun j => 1 + 4 * Ed j (famP F))).
  { apply sjf_lb. intros j Hj. apply hF_window; lia. }
  assert (HB : sumdown (badF F d) s k <= 2 * 4 ^ d).
  { pose proof (sumdown_Spre (badF F d) s k ltac:(lia)).
    pose proof (badF_count F d (S s) ltac:(lia)). pose proof (Bu_pow d). lia. }
  pose proof (TE_le d (famP F) ltac:(lia)) as HT.
  unfold jlb2. apply Nat.max_lub; [exact H1|]. nia.
Qed.
Definition TEbN (d : N) (P : nat) : N := 9 * d + 4 * LpN P + 4 ^ (d + 2).
Definition jlb2N (d k : N) (P : nat) : N := N.max k (39 * d * k - (3 * TEbN d P + 84 * d * 4 ^ d)).
Lemma jlb2N_eq d k P : N.to_nat (jlb2N d k P) = jlb2 (N.to_nat d) (N.to_nat k) P.
Proof.
  unfold jlb2N, jlb2, TEbN, TEb.
  rewrite LpN_eq.
  repeat (rewrite ?N2Nat.inj_max, ?N2Nat.inj_sub, ?N2Nat.inj_add, ?N2Nat.inj_mul, ?N2Nat.inj_pow, ?Nat2N.id).
  reflexivity.
Qed.
Theorem phi_jump_N_cost2 F (s k b d : N) l0 n r : famOK F -> (s <= maxSN F)%N -> (k <= s)%N ->
  (usedFN F s k <= b)%N -> N.to_nat d + 1 <= famP F ->
  LBs (cfgR l0 n (enc (fst (phiFN F s))) (tc (snd (phiFN F s)) *> [S0]^^(N.to_nat b) *> r))
      (cfgR l0 (3 * N.to_nat k + n) (enc (fst (phiFN F (s - k))))
            (tc (snd (phiFN F (s - k))) *> [S0]^^(N.to_nat (b - usedFN F s k)) *> r))
      (N.to_nat (jlb2N d k (famP F))).
Proof.
  intros HF Hs Hk Hb Hd. rewrite jlb2N_eq.
  rewrite <- (N2Nat.id s), <- (N2Nat.id k) in *. rewrite <- Nat2N.inj_sub, !phiFN_eq.
  rewrite usedFN_eq in *. rewrite maxSN_eq in Hs. rewrite !Nat2N.id.
  replace (N.to_nat b) with (usedF F (N.to_nat s) (N.to_nat k) + N.to_nat (b - N.of_nat (usedF F (N.to_nat s) (N.to_nat k))))%nat by lia.
  apply phi_jump_cost2; [exact HF | lia | lia | exact Hd].
Qed.
