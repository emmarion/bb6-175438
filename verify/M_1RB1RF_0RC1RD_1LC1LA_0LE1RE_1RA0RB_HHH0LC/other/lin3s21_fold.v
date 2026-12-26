From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3s11_tape lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s19_end lin3s20_junc.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition isLp (g : N) : option nat :=
  let e := N.log2 (g + 2) in
  if ((N.shiftl 1 e =? g + 2) && N.odd e && (3 <=? e))%N then Some (N.to_nat (N.div2 (e - 3))) else None.
Lemma isLp_spec g q : isLp g = Some q -> g = (6 * LpN q)%N.
Proof.
  unfold isLp. set (e := N.log2 (g + 2)).
  destruct ((N.shiftl 1 e =? g + 2) && N.odd e && (3 <=? e))%N eqn:H; [|discriminate].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply N.eqb_eq in H1. apply N.leb_le in H3. rewrite N.shiftl_1_l in H1.
  intro Hq. injection Hq as Hq.
  pose proof (gap_pow q) as G.
  assert (Ee : N.of_nat (2 * q + 3) = e).
  { rewrite <- Hq. rewrite N.div2_spec, N.shiftr_div_pow2. change (2 ^ 1)%N with 2%N.
    destruct (N.odd_spec e) as [Ho _]. specialize (Ho H2). destruct Ho as [m Hm].
    assert (E3 : (e - 3 = 2 * (m - 1))%N) by lia.
    rewrite E3. rewrite (N.mul_comm 2 (m - 1)), N.div_mul by lia. lia. }
  rewrite Ee in G. lia.
Qed.
Definition expT (p M : nat) (Z : list titem) : list titem := map TRun (regRuns p M) ++ Z.
Lemma expT_mat p M Z : matI (expT p M Z) = regRuns p M ++ matI Z.
Proof. unfold expT. apply matI_TRun. Qed.
Definition finT (thr : nat) (Z : list titem) : list titem :=
  match Z with
  | TReg p M :: Z' => if Nat.ltb M thr then expT p M Z' else Z
  | _ => Z
  end.
Lemma finT_mat thr Z : matI (finT thr Z) = matI Z.
Proof.
  destruct Z as [|[r|p M] Z]; try reflexivity. cbn [finT]. destruct (Nat.ltb M thr); [|reflexivity].
  rewrite expT_mat. reflexivity.
Qed.
Definition consM (thr : nat) (g : N) (Z : list titem) : list titem :=
  match isLp g with
  | Some q =>
    match Z with
    | TReg p M :: Z' => if Nat.eqb q (S p) then TReg q (S M) :: Z' else TReg q 1 :: finT thr Z
    | _ => TReg q 1 :: Z
    end
  | None => TRun (S0, g) :: TRun (S1, 6%N) :: finT thr Z
  end.
Lemma consM_mat thr g Z : matI (consM thr g Z) = (S0, g) :: (S1, 6%N) :: matI Z.
Proof.
  unfold consM. destruct (isLp g) as [q|] eqn:E.
  - apply isLp_spec in E. subst g.
    assert (H1 : forall Y, matI (TReg q 1 :: Y) = (S0, (6 * LpN q)%N) :: (S1, 6%N) :: matI Y) by reflexivity.
    destruct Z as [|[r|p M] Z]; [apply H1|apply H1|].
    destruct (Nat.eqb q (S p)) eqn:Eq.
    + apply Nat.eqb_eq in Eq. subst q. reflexivity.
    + rewrite H1, finT_mat. reflexivity.
  - cbn [matI]. rewrite finT_mat. reflexivity.
Qed.
Fixpoint foldR (thr : nat) (X : list run) (Z : list titem) {struct X} : list titem :=
  match X with
  | [] => Z
  | r :: X1 =>
    match r, X1 with
    | (S0, g), (S1, m) :: X2 =>
      if (m =? 6)%N then consM thr g (foldR thr X2 Z) else TRun r :: finT thr (foldR thr X1 Z)
    | _, _ => TRun r :: finT thr (foldR thr X1 Z)
    end
  end.
Theorem foldR_mat thr X Z : matI (foldR thr X Z) = X ++ matI Z.
Proof.
  assert (H : forall n X, (length X <= n)%nat -> matI (foldR thr X Z) = X ++ matI Z).
  { induction n as [|n IH]; intros X0 HL.
    - destruct X0; [reflexivity|cbn in HL; lia].
    - destruct X0 as [|r X1]; [reflexivity|]. cbn [length] in HL.
      assert (D : matI (TRun r :: finT thr (foldR thr X1 Z)) = (r :: X1) ++ matI Z).
      { cbn [matI app]. rewrite finT_mat, IH by lia. reflexivity. }
      destruct r as [[|] g]; cbn [foldR]; [|exact D].
      destruct X1 as [|[[|] m] X2]; try exact D.
      destruct (m =? 6)%N eqn:Em; [|exact D].
      apply N.eqb_eq in Em. subst m. rewrite consM_mat, IH by (cbn [length] in HL; lia). reflexivity. }
  exact (H (length X) X (le_n _)).
Qed.
Definition isSomeN (o : option nat) : bool := match o with Some _ => true | None => false end.
Fixpoint hasT (thr : nat) (prev : N) (len : nat) (X : list run) {struct X} : bool :=
  match X with
  | [] => false
  | r :: X1 =>
    match r, X1 with
    | (S0, g), (S1, m) :: X2 =>
      if (m =? 6)%N then
        let len' := if (Nat.ltb 0 len && (N.log2 prev =? N.log2 g + 2)%N && (4 * g + 6 =? prev)%N)%bool then S len else 1%nat in
        if (Nat.leb thr len' && isSomeN (isLp g))%bool then true else hasT thr g len' X2
      else hasT thr 0 0 X1
    | _, _ => hasT thr 0 0 X1
    end
  end.
Definition foldC (thr : nat) (sc : scfg) : scfg :=
  let '((q, LL, s, RR), Z) := sc in
  if hasT thr 0 0 RR then
    let '(R', Z') := splitRuns (finT thr (foldR thr RR Z)) in ((q, LL, s, R'), Z')
  else sc.
Definition foldL (thr : nat) (x : lscfg) : lscfg := let '(sc, ZL) := x in (foldC thr sc, ZL).
Theorem foldL_den thr x : sdenL (foldL thr x) = sdenL x.
Proof.
  destruct x as [[[[[q LL] s] RR] Z] ZL]. unfold foldL, foldC. destruct (hasT thr 0 0 RR); [|reflexivity].
  pose proof (splitRuns_spec (finT thr (foldR thr RR Z))) as E.
  destruct (splitRuns (finT thr (foldR thr RR Z))) as [R' Z']. cbn [fst snd] in E.
  rewrite finT_mat, foldR_mat in E.
  rewrite !sdenL_eq. rewrite <- !den_app, E. reflexivity.
Qed.
Definition naRun : nat := 24.
Definition naReg : nat := 4.
Fixpoint lenUpTo (k : nat) (X : list run) : nat :=
  match k, X with
  | S k', _ :: X' => S (lenUpTo k' X')
  | _, _ => O
  end.
Fixpoint peelRuns (fuel have : nat) (Z : list titem) : list run * list titem :=
  match fuel with
  | O => ([], Z)
  | S f =>
    match Z with
    | TRun _ :: _ =>
      if Nat.ltb have naRun then
        let '(W, Z2) := splitRuns Z in
        let '(rs2, Z3) := peelRuns f (have + lenUpTo naRun W) Z2 in (W ++ rs2, Z3)
      else ([], Z)
    | TReg _ _ :: _ =>
      if Nat.ltb have naReg then
        match unfold1 Z with
        | Some (rs, Z') => let '(rs2, Z3) := peelRuns f (have + length rs) Z' in (rs ++ rs2, Z3)
        | None => ([], Z)
        end
      else ([], Z)
    | [] => ([], Z)
    end
  end.
Lemma peelRuns_spec fuel : forall have Z, matI Z = fst (peelRuns fuel have Z) ++ matI (snd (peelRuns fuel have Z)).
Proof.
  induction fuel as [|f IH]; intros have Z; [reflexivity|].
  cbn [peelRuns]. destruct Z as [|[r|p M] Z0]; [reflexivity| |].
  - destruct (Nat.ltb have naRun); [|reflexivity].
    pose proof (splitRuns_spec (TRun r :: Z0)) as E. destruct (splitRuns (TRun r :: Z0)) as [W Z2]. cbn [fst snd] in E.
    specialize (IH (have + lenUpTo naRun W)%nat Z2). destruct (peelRuns f (have + lenUpTo naRun W) Z2) as [rs2 Z3].
    cbn [fst snd] in *. rewrite E, IH, app_assoc. reflexivity.
  - destruct (Nat.ltb have naReg); [|reflexivity].
    destruct (unfold1 (TReg p M :: Z0)) as [[rs Z']|] eqn:E; [|reflexivity].
    apply unfold1_spec in E. specialize (IH (have + length rs)%nat Z'). destruct (peelRuns f (have + length rs) Z') as [rs2 Z3].
    cbn [fst snd] in *. rewrite E, IH, app_assoc. reflexivity.
Qed.
Definition peelA (x : lscfg) : option (lscfg * N) :=
  match x with
  | ((c, Z), ZL) =>
    match Z with
    | [] => None
    | _ :: _ =>
      match c with
      | (C, _, S1, RR) =>
        match parse7R RR with
        | Some (_, _, rest) =>
          let have := lenUpTo naRun rest in
          if Nat.ltb have naRun then
            match peelRuns naRun have Z with
            | ([], _) => None
            | (rs, Z') => Some (((appR c rs, Z'), ZL), 0%N)
            end
          else None
        | None => None
        end
      | _ => None
      end
    end
  end.
Lemma peelA_den x y k : peelA x = Some (y, k) -> sdenL y = sdenL x /\ k = 0%N.
Proof.
  destruct x as [[c Z] ZL]. unfold peelA. destruct Z as [|z0 Z0]; [discriminate|].
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate.
  destruct (parse7R RR) as [[[a b] rest]|]; [|discriminate].
  destruct (Nat.ltb (lenUpTo naRun rest) naRun); [|discriminate].
  pose proof (peelRuns_spec naRun (lenUpTo naRun rest) (z0 :: Z0)) as E.
  destruct (peelRuns naRun (lenUpTo naRun rest) (z0 :: Z0)) as [rs Z']. cbn [fst snd] in E.
  destruct rs as [|r rs]; [discriminate|].
  intro H. injection H as <- <-. split; [|reflexivity]. cbn [appR].
  rewrite !sdenL_eq. rewrite E, !den_app. reflexivity.
Qed.
Theorem peelA_sound : LSound peelA.
Proof. intros x y k H. destruct (peelA_den _ _ _ H) as [D ->]. apply LB_same. exact D. Qed.
Definition foldMin : nat := 1024.
Definition moveL24 (lim : N) (x : lscfg) : option (nat * (lscfg * N)) :=
  match peelA x with
  | Some r => Some (340%nat, r)
  | None =>
    match moveL23 lim x with
    | Some (j, (y, k)) => Some (j, (foldL foldMin y, k))
    | None => None
    end
  end.
Theorem moveL24_den lim x j y k : moveL24 lim x = Some (j, (y, k)) ->
  (peelA x = Some (y, k) /\ sdenL y = sdenL x /\ k = 0%N) \/
  exists y0, moveL23 lim x = Some (j, (y0, k)) /\ sdenL y = sdenL y0.
Proof.
  unfold moveL24. destruct (peelA x) as [[y1 k1]|] eqn:EP.
  { intro H. injection H as _ <- <-. left. split; [reflexivity|exact (peelA_den _ _ _ EP)]. }
  destruct (moveL23 lim x) as [[j1 [y1 k1]]|]; [|discriminate].
  intro H. injection H as <- <- <-. right. exists y1. split; [reflexivity|apply foldL_den].
Qed.
Theorem moveL24_sound lim x j y k : moveL24 lim x = Some (j, (y, k)) -> LB (sdenL x) (sdenL y) k.
Proof.
  intro H. destruct (moveL24_den _ _ _ _ _ H) as [(EP & _ & _)|(y0 & E & D)].
  - exact (peelA_sound _ _ _ EP).
  - rewrite D. exact (moveL23_sound _ _ _ _ _ E).
Qed.
