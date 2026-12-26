From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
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
