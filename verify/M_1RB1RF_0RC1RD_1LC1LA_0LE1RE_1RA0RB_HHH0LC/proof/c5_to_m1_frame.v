(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List ZArith Lia.
From Coq Require Streams.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import r_to_t_count.
From L3 Require lin3b2_sim lin3c1_entry.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3c5_res.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry.
Local Open Scope nat_scope.
Definition rest (K : list nat) (W : list rt) (T : tailT) : option (list rt * tailT * nat) :=
  match sweepE K W with
  | Turn K' W' => match walk K' W' with Some Y => Some (Y, T, 0%nat) | None => None end
  | End K' => match endT K' T with
              | Some (K'', W', T', c) => match walk K'' W' with Some Y => Some (Y, T', c) | None => None end
              | None => None
              end
  | Fail => None
  end.
Lemma rest_ext K W K' W' T : sweepE K W = sweepE K' W' -> rest K W T = rest K' W' T.
Proof. intro H. unfold rest. rewrite H. reflexivity. Qed.
Lemma roundT_head H Y T : Forall (fun x => x <= 1) H ->
  roundT (enc (2 :: H ++ Y)) T = rest (stk (1 :: H)) (enc Y) T.
Proof.
  intro HH. change (enc (2 :: H ++ Y)) with (Tp :: T1 :: enc (H ++ Y)).
  change (roundT (Tp :: T1 :: enc (H ++ Y)) T) with (rest [3] (enc (H ++ Y)) T).
  apply rest_ext. rewrite enc_app. change [3] with (stk [1]). rewrite sw01 by exact HH. reflexivity.
Qed.
Lemma inc_head_app X Y : X <> [] -> inc_head (X ++ Y) = inc_head X ++ Y.
Proof. destruct X; [congruence|reflexivity]. Qed.
Lemma app_ne {A} (X Y : list A) : X <> [] -> X ++ Y <> [].
Proof. intros H Hn. apply app_eq_nil in Hn. destruct Hn. contradiction. Qed.
Theorem finish D w T : D <> [] -> T = tE \/ T = t1 ->
  rest (stk D) (enc (dg w ++ [0])) T =
  let '(w', c, e) := rnd w in Some (enc (inc_head (addLast c D ++ dg w' ++ [0])), T, if e then 4 else 0).
Proof.
  intros HD HT. rewrite enc_app.
  assert (HV : forall c, addLast c D <> []) by (intro c; apply addLast_ne; exact HD).
  destruct (bfree_or_split w) as [Hb | (u & v & -> & Hu)].
  - pose proof (rndc_carry w Hb) as Hc. unfold rnd. unfold rest.
    rewrite (sw_pairs w D _) by (exact HD || exact Hb).
    destruct (rndc false w) as [[w1 c1] e1]. destruct (rndc true w) as [[w2 c2] e2].
    destruct Hc as [-> Hc].
    set (V := addLast c1 D ++ dg w1).
    assert (HVn : V <> []) by (unfold V; apply app_ne; apply HV).
    cbn [enc dt sweepE].
    destruct (exists_last HVn) as [V' [v0 HV0]].
    assert (HV1 : V' ++ [S v0] = addLast c2 D ++ dg w2)
      by (rewrite <- Hc; fold V; rewrite HV0, addLast_snoc; reflexivity).
    rewrite HV0, stk_snoc.
    assert (HE : endT (2 :: (v0 + 2) :: stk V') T = Some (stk (V' ++ [S v0]), [T1], T, 4)).
    { rewrite stk_snoc. destruct HT as [-> | ->]; cbn [endT]; replace (S (v0 + 2)) with (S v0 + 2) by lia; reflexivity. }
    rewrite app_nil_r. cbn [sweepE]. rewrite HE.
    rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate).
    cbn [tl0]. rewrite HV1.
    rewrite (app_assoc (addLast c2 D)), (inc_head_app (addLast c2 D ++ dg w2)) by (apply app_ne; apply HV).
    rewrite enc_app. reflexivity.
  - unfold rnd. rewrite rndc_split by exact Hu. unfold rest.
    rewrite dg_app, enc_app, <- app_assoc.
    rewrite (sw_pairs u D _) by (exact HD || exact Hu).
    destruct (rndc false u) as [[u1 c1] e1].
    set (V := addLast c1 D ++ dg u1).
    assert (HVn : V <> []) by (unfold V; apply app_ne; apply HV).
    cbn [dg pdig enc dt repeat app sweepE].
    replace (3 <=? 3) with true by reflexivity. cbn [Nat.sub repeat app].
    rewrite walk_stk by (try exact HVn; reflexivity).
    cbn [tl0]. f_equal. f_equal. f_equal.
    unfold V. rewrite dg_app. cbn [dg pdig].
    rewrite <- !app_assoc. rewrite (inc_head_app (addLast c1 D)) by apply HV.
    rewrite inc_head_app by (apply HV).
    rewrite !enc_app. cbn [enc dt app repeat]. rewrite ?enc_app. cbn [enc dt app repeat]. rewrite <- !app_assoc. reflexivity.
Qed.
Theorem turn_gen D w R T : D <> [] -> In pBp w ->
  rest (stk D) (enc (dg w) ++ R) T =
  let '(w', c, _) := rnd w in Some (enc (inc_head (addLast c D ++ dg w')) ++ R, T, 0).
Proof.
  intros HD Hin.
  assert (HV : forall c, addLast c D <> []) by (intro c; apply addLast_ne; exact HD).
  destruct (bfree_or_split w) as [Hb | (u & v & -> & Hu)]; [contradiction|].
  unfold rnd. rewrite rndc_split by exact Hu. unfold rest.
  rewrite dg_app, enc_app, <- app_assoc.
  rewrite (sw_pairs u D _) by (exact HD || exact Hu).
  destruct (rndc false u) as [[u1 c1] e1].
  set (V := addLast c1 D ++ dg u1).
  assert (HVn : V <> []) by (unfold V; apply app_ne; apply HV).
  cbn [dg pdig enc dt repeat app sweepE].
  replace (3 <=? 3) with true by reflexivity. cbn [Nat.sub repeat app].
  rewrite walk_stk by (try exact HVn; reflexivity).
  cbn [tl0]. f_equal. f_equal.
  unfold V. rewrite dg_app. cbn [dg pdig].
  rewrite (app_assoc (addLast c1 D)), (inc_head_app (addLast c1 D ++ dg u1)) by (apply app_ne; apply HV).
  rewrite !enc_app. cbn [enc dt app repeat]. rewrite <- !app_assoc. reflexivity.
Qed.
Definition Jb (H : list nat) (v : list ps) (x : nat) (s : list ps) : list nat := 2 :: H ++ dg v ++ [x] ++ dg s ++ [0].
Lemma enc_inc_addLast c H Y : enc (inc_head (addLast c (1 :: H) ++ Y)) = enc (addLast c (2 :: H) ++ Y).
Proof. rewrite inc_head_addLast. reflexivity. Qed.
Lemma ne_1H c H : addLast c (1 :: H) <> [].
Proof. apply addLast_ne. discriminate. Qed.
Theorem RA H v x s : Forall (fun d => d <= 1) H -> In pBp v ->
  roundT (enc (Jb H v x s)) tE = Some (enc (addLast (cr v) (2 :: H) ++ dg (r1 v) ++ [x] ++ dg s ++ [0]), tE, 0).
Proof.
  intros HH Hb. unfold Jb. rewrite roundT_head by exact HH. rewrite enc_app.
  rewrite turn_gen by (discriminate || exact Hb). unfold cr, r1.
  destruct (rnd v) as [[v' c] e]. cbn [fst snd]. rewrite enc_inc_addLast, <- enc_app, <- app_assoc. reflexivity.
Qed.
Lemma sweep_v H v R : ~ In pBp v ->
  sweepE (stk (1 :: H)) (enc (dg v ++ R)) =
  sweepE (stk (addLast (snd (fst (rndc false v))) (1 :: H) ++ dg (fst (fst (rndc false v))))) (enc R).
Proof.
  intro Hb. rewrite enc_app. rewrite (sw_pairs v (1 :: H)) by (discriminate || exact Hb).
  destruct (rndc false v) as [[v1 c1] e1]. reflexivity.
Qed.
Theorem RB1 H v x s : Forall (fun d => d <= 1) H -> ~ In pBp v -> x <= 1 ->
  exists c, roundT (enc (Jb H v x s)) tE =
    Some (enc (addLast (snd (fst (rndc false v))) (2 :: H) ++ dg (fst (fst (rndc false v))) ++
               [x + (if cr s then 1 else 0)] ++ dg (r1 s) ++ [0]), tE, c).
Proof.
  intros HH Hb Hx. unfold Jb. rewrite roundT_head by exact HH.
  rewrite (rest_ext _ _ _ _ _ (sweep_v H v _ Hb)).
  set (D := addLast (snd (fst (rndc false v))) (1 :: H) ++ dg (fst (fst (rndc false v)))).
  assert (HD : D <> []) by (apply app_ne; apply ne_1H).
  assert (E1 : sweepE (stk D) (enc ([x] ++ dg s ++ [0])) = sweepE (stk (D ++ [x])) (enc (dg s ++ [0])))
    by (rewrite enc_app; apply (sw01 [x]); constructor; [exact Hx | constructor]).
  rewrite (rest_ext _ _ _ _ _ E1).
  rewrite finish by (try (apply app_ne; exact HD); left; reflexivity).
  unfold cr, r1. destruct (rnd s) as [[s' cs] es]. cbn [fst snd].
  eexists. f_equal. f_equal. f_equal.
  rewrite addLast_snoc. unfold D. rewrite <- !app_assoc. rewrite inc_head_addLast.
  destruct cs; cbn [app]; repeat f_equal; lia.
Qed.
Definition bd (p : ps) : bool := match p with pBp | pDp => true | _ => false end.
Definition mkp (a b : nat) : ps :=
  match a, b with 0, 0 => pC | 0, 1 => pD | 0, _ => pDp | _, 0 => pA | _, 1 => pB | _, _ => pBp end.
Lemma dg_01 v : (forall p, In p v -> bd p = false) -> Forall (fun d => d <= 1) (dg v).
Proof.
  induction v as [|x v IH]; intro Hv; [constructor|]. cbn [dg]. apply Forall_app. split.
  - specialize (Hv x (or_introl eq_refl)). destruct x; cbn in Hv |- *; try discriminate; repeat constructor.
  - apply IH. intros p Hp. apply Hv. right. exact Hp.
Qed.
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
End lin3c5_res.

Module lin3d18_reent.
Import lin3r_round lin3t_round.
Local Open Scope nat_scope.
Lemma endT_t1 K : endT K t1 = match endT K tE with Some (K', W', _, c) => Some (K', W', t1, c) | None => None end /\
  (forall K' W' T' c, endT K tE = Some (K', W', T', c) -> T' = tE).
Proof.
  split.
  - destruct K as [|t K]; [reflexivity|]. cbn [endT].
    destruct (3 <=? t); [reflexivity|]. destruct (t =? 2); [|reflexivity]. destruct K; reflexivity.
  - intros K' W' T' c H. destruct K as [|t K]; [discriminate|]. cbn [endT] in H.
    destruct (3 <=? t); [inversion H; reflexivity|]. destruct (t =? 2); [|discriminate].
    destruct K; [discriminate|]. inversion H; reflexivity.
Qed.
Theorem roundT_t1_tE X Y T' c : roundT X tE = Some (Y, T', c) -> T' = tE /\ roundT X t1 = Some (Y, t1, c).
Proof.
  intro H.
  destruct X as [|[] [|[] W]]; cbn [roundT] in H |- *; try discriminate.
  destruct (sweepE [3] W) as [K W' | K |].
  - destruct (walk K W'); inversion H; subst. auto.
  - destruct (endT_t1 K) as [E1 E2]. rewrite E1.
    destruct (endT K tE) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    pose proof (E2 _ _ _ _ eq_refl) as ->.
    destruct (walk K' W'); inversion H; subst. auto.
  - discriminate.
Qed.
End lin3d18_reent.

Module lin3d20_phase.
Import lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c5_res lin3d18_reent.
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
End lin3d20_phase.

Module lin3m1_frame.
Import lin3r_round lin3t_round lin3b1_jump lin3b2_sim Streams.
Definition rd (t : tape) (z : Z) : Sym :=
  match t with (l, s, r) =>
    if Z.ltb 0 z then Str_nth (Z.to_nat (z - 1)) r
    else if Z.ltb z 0 then Str_nth (Z.to_nat (- z - 1)) l else s end.
Lemma Str_nth_S {A} n (a : A) s : Str_nth (S n) (Cons a s) = Str_nth n s.
Proof. reflexivity. Qed.
Lemma Str_nth_tl_S {A} n (s : Stream A) : Str_nth (S n) s = Str_nth n (tl s).
Proof. destruct s. reflexivity. Qed.
Lemma rd_step tm c c' : c -[tm]-> c' ->
  exists d, (d = 1 \/ d = -1)%Z /\ forall z, z <> 0%Z -> rd (snd c') (z - d) = rd (snd c) z.
Proof.
  intro H. destruct H as [q q' s s' l r Ht | q q' s s' l r Ht].
  - exists (-1)%Z. split; [right; reflexivity|]. intros z Hz. cbn [snd move_left rd].
    destruct (Z.ltb_spec 0 z) as [H1|H1].
    + rewrite (proj2 (Z.ltb_lt 0 (z - -1))) by lia.
      replace (Z.to_nat (z - -1 - 1)) with (S (Z.to_nat (z - 1))) by lia. apply Str_nth_S.
    + destruct (Z.ltb_spec z 0) as [H2|H2]; [|lia].
      destruct (Z.eq_dec z (-1)) as [->|E].
      * cbn. reflexivity.
      * rewrite (proj2 (Z.ltb_ge 0 (z - -1))) by lia. rewrite (proj2 (Z.ltb_lt (z - -1) 0)) by lia.
        replace (Z.to_nat (- z - 1)) with (S (Z.to_nat (- (z - -1) - 1))) by lia.
        rewrite Str_nth_tl_S. reflexivity.
  - exists 1%Z. split; [left; reflexivity|]. intros z Hz. cbn [snd move_right rd].
    destruct (Z.ltb_spec 0 z) as [H1|H1].
    + destruct (Z.eq_dec z 1) as [->|E].
      * cbn. reflexivity.
      * rewrite (proj2 (Z.ltb_lt 0 (z - 1))) by lia.
        replace (Z.to_nat (z - 1)) with (S (Z.to_nat (z - 1 - 1))) by lia.
        rewrite Str_nth_tl_S. reflexivity.
    + destruct (Z.ltb_spec z 0) as [H2|H2]; [|lia].
      rewrite (proj2 (Z.ltb_ge 0 (z - 1))) by lia. rewrite (proj2 (Z.ltb_lt (z - 1) 0)) by lia.
      replace (Z.to_nat (- (z - 1) - 1)) with (S (Z.to_nat (- z - 1))) by lia. apply Str_nth_S.
Qed.
Lemma rd_far tm n c c' : c -[tm]->> n / c' ->
  exists D, (Z.abs D <= Z.of_nat n)%Z /\
    forall z, (Z.of_nat n <= Z.abs z)%Z -> rd (snd c') (z - D) = rd (snd c) z.
Proof.
  induction 1 as [c | n c c1 c' Hs Hm IH].
  - exists 0%Z. split; [lia|]. intros z _. f_equal. lia.
  - destruct (rd_step _ _ _ Hs) as (d & Hd & Hstep). destruct IH as (D & HD & Hfar).
    exists (d + D)%Z. split; [lia|]. intros z Hz.
    replace (z - (d + D))%Z with ((z - d) - D)%Z by lia.
    rewrite Hfar by lia. apply Hstep. lia.
Qed.
Definition aper (s : side) : Prop :=
  forall k J, 0 < k -> exists j, J <= j /\ Str_nth j s <> Str_nth (j + k) s.
Lemma per_zero s (kz : Z) J : aper s ->
  (forall j, J <= j -> (0 <= Z.of_nat j + kz)%Z -> Str_nth j s = Str_nth (Z.to_nat (Z.of_nat j + kz)) s) ->
  kz = 0%Z.
Proof.
  intros Ha H. destruct (Z.lt_trichotomy kz 0) as [Hn|[E|Hp]]; [|exact E|].
  - exfalso. set (k := Z.to_nat (- kz)).
    destruct (Ha k (J + k) ltac:(unfold k; lia)) as (j & Hj & Hne). apply Hne.
    rewrite (H (j + k)) by (unfold k in *; lia). f_equal. unfold k in *. lia.
  - exfalso. set (k := Z.to_nat kz).
    destruct (Ha k J ltac:(unfold k; lia)) as (j & Hj & Hne). apply Hne.
    rewrite (H j) by lia. f_equal. unfold k. lia.
Qed.
Lemma Str_nth_app (A : list Sym) (s : side) i : length A <= i -> Str_nth i (A *> s) = Str_nth (i - length A) s.
Proof.
  revert i. induction A as [|a A IH]; intros i Hi.
  - cbn. rewrite Nat.sub_0_r. reflexivity.
  - destruct i as [|i]; [cbn in Hi; lia|]. cbn [Str_app]. rewrite Str_nth_S. cbn [length] in Hi |- *.
    apply IH. lia.
Qed.
Theorem frame_rigid_n tm n q q' (A B A' B' : list Sym) h h' l r : aper l -> aper r ->
  (q, (A *> l, h, B *> r)) -[tm]->> n / (q', (A' *> l, h', B' *> r)) ->
  length A + length B = length A' + length B'.
Proof.
  intros Hl Hr Hrun. destruct (rd_far _ _ _ _ Hrun) as (D & HD & Hfar). cbn [snd] in Hfar.
  assert (ER : (Z.of_nat (length B) - D - Z.of_nat (length B') = 0)%Z).
  { apply (per_zero r _ n Hr). intros j Hj Hk.
    pose proof (Hfar (Z.of_nat (j + 1 + length B)) ltac:(lia)) as E. cbn [rd] in E.
    rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat (j + 1 + length B)))) in E by lia.
    rewrite (proj2 (Z.ltb_lt 0 (Z.of_nat (j + 1 + length B) - D))) in E by lia.
    rewrite !Str_nth_app in E by lia.
    replace (Z.to_nat (Z.of_nat (j + 1 + length B) - 1) - length B) with j in E by lia.
    rewrite <- E. f_equal. lia. }
  assert (EL : (Z.of_nat (length A) + D - Z.of_nat (length A') = 0)%Z).
  { apply (per_zero l _ n Hl). intros j Hj Hk.
    pose proof (Hfar (- Z.of_nat (j + 1 + length A))%Z ltac:(lia)) as E. cbn [rd] in E.
    rewrite (proj2 (Z.ltb_ge 0 (- Z.of_nat (j + 1 + length A))%Z)) in E by lia.
    rewrite (proj2 (Z.ltb_lt (- Z.of_nat (j + 1 + length A))%Z 0)) in E by lia.
    rewrite (proj2 (Z.ltb_ge 0 (- Z.of_nat (j + 1 + length A) - D)%Z)) in E by lia.
    rewrite (proj2 (Z.ltb_lt (- Z.of_nat (j + 1 + length A) - D)%Z 0)) in E by lia.
    rewrite !Str_nth_app in E by lia.
    replace (Z.to_nat (- - Z.of_nat (j + 1 + length A) - 1) - length A) with j in E by lia.
    rewrite <- E. f_equal. lia. }
  lia.
Qed.
Theorem frame_rigid tm q q' (A B A' B' : list Sym) h h' l r : aper l -> aper r ->
  (q, (A *> l, h, B *> r)) -[tm]->* (q', (A' *> l, h', B' *> r)) ->
  length A + length B = length A' + length B'.
Proof.
  intros Hl Hr H. destruct (with_counter H) as [n Hn]. exact (frame_rigid_n tm n _ _ _ _ _ _ _ _ _ _ Hl Hr Hn).
Qed.
Definition ispow2 (i : nat) : bool := Nat.eqb i (2 ^ Nat.log2 i).
Definition apf (i : nat) : Sym := if ispow2 i then S1 else S0.
CoFixpoint apFrom (i : nat) : side := Cons (apf i) (apFrom (S i)).
Definition apS : side := apFrom 1.
Lemma apFrom_nth j : forall i, Str_nth j (apFrom i) = apf (i + j).
Proof.
  induction j as [|j IH]; intro i.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite Str_nth_tl_S. change (tl (apFrom i)) with (apFrom (S i)). rewrite IH. f_equal. lia.
Qed.
Lemma ispow2_pow m : ispow2 (2 ^ m) = true.
Proof. unfold ispow2. rewrite Nat.log2_pow2 by lia. apply Nat.eqb_refl. Qed.
Lemma ispow2_between m x : 2 ^ m < x < 2 ^ S m -> ispow2 x = false.
Proof.
  intro H. unfold ispow2. rewrite (Nat.log2_unique x m) by (cbn [Nat.pow] in *; lia).
  apply Nat.eqb_neq. lia.
Qed.
Lemma pow2_ge m : m < 2 ^ m.
Proof. induction m as [|m IH]; cbn [Nat.pow]; lia. Qed.
Theorem aper_apS : aper apS.
Proof.
  intros k J Hk. set (m := J + k). exists (2 ^ m - 1). pose proof (pow2_ge m) as Hm.
  assert (Hpk : 2 ^ m < 2 ^ m + k < 2 ^ S m) by (cbn [Nat.pow]; unfold m in *; lia).
  split; [unfold m in *; lia|].
  unfold apS. rewrite !apFrom_nth. unfold apf.
  replace (1 + (2 ^ m - 1)) with (2 ^ m) by lia. rewrite ispow2_pow.
  replace (1 + (2 ^ m - 1 + k)) with (2 ^ m + k) by lia. rewrite (ispow2_between m) by exact Hpk.
  discriminate.
Qed.
Theorem uniform_width tm q q' (A B A' B' : list Sym) h h' :
  (forall l r, (q, (A *> l, h, B *> r)) -[tm]->* (q', (A' *> l, h', B' *> r))) ->
  length A + length B = length A' + length B'.
Proof. intro H. apply (frame_rigid tm q q' A B A' B' h h' apS apS aper_apS aper_apS (H apS apS)). Qed.
Fixpoint lsw (K : list nat) : list Sym := match K with [] => [] | t :: K' => [S0] ++ [S1]^^t ++ lsw K' end.
Fixpoint Lc (K : list nat) : nat := match K with [] => 0 | t :: K' => S (t + Lc K') end.
Lemma lpow_len1 (n : nat) : length ([S1]^^n) = n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma lpow_len0 (n : nat) : length ([S0]^^n) = n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma ls_lsw l K : ls l K = lsw K *> l.
Proof. induction K as [|t K IH]; [reflexivity|]. cbn [ls lsw]. rewrite !Str_app_assoc, IH. reflexivity. Qed.
Lemma len_lsw K : length (lsw K) = Lc K.
Proof.
  induction K as [|t K IH]; [reflexivity|].
  cbn [lsw Lc]. rewrite <- IH. cbn [app length]. rewrite length_app, lpow_len1. reflexivity.
Qed.
Lemma cfgR_ls l0 K n X w r :
  cfgR (ls l0 K) n X (w *> r) = (C, ((([S0;S0] ++ [S1]^^n) ++ lsw K) *> l0, S1, ([S0] ++ flat X ++ w) *> r)).
Proof.
  rewrite cfgR_eq. unfold base. rewrite ls_lsw. rewrite !Str_app_assoc. reflexivity.
Qed.
Theorem cfgR_width tm K K' n n' X X' (w w' : list Sym) :
  (forall l0 r, cfgR (ls l0 K) n X (w *> r) -[tm]->* cfgR (ls l0 K') n' X' (w' *> r)) ->
  Lc K + n + length (flat X) + length w = Lc K' + n' + length (flat X') + length w'.
Proof.
  intro H.
  assert (H' : forall l r, (C, ((([S0;S0] ++ [S1]^^n) ++ lsw K) *> l, S1, ([S0] ++ flat X ++ w) *> r)) -[tm]->*
                           (C, ((([S0;S0] ++ [S1]^^n') ++ lsw K') *> l, S1, ([S0] ++ flat X' ++ w') *> r))).
  { intros l r. rewrite <- !cfgR_ls. apply H. }
  pose proof (uniform_width tm C C _ _ _ _ S1 S1 H') as E.
  rewrite !length_app, !lpow_len1, !len_lsw in E. cbn [length] in E. lia.
Qed.
Theorem cfgR_width_p tm K K' n n' X X' (w w' : list Sym) :
  (forall l0 r, cfgR (ls l0 K) n X (w *> r) -[tm]->+ cfgR (ls l0 K') n' X' (w' *> r)) ->
  Lc K + n + length (flat X) + length w = Lc K' + n' + length (flat X') + length w'.
Proof. intro H. apply cfgR_width with tm. intros l0 r. apply progress_evstep, H. Qed.
End lin3m1_frame.
