From BusyCoq Require BB62.
From L3 Require lin3e1b_sim8 lin3e1b_sim9 lin3s4_ret2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3b2_sim lin3e0_sim7 lin3s10_lm lin3s2_level0 lin3s3_ret lin3s3_walk lin3s11_tape lin3s11_frame lin3s14_ltape lin3r4_loc.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition lsmac := lscfg -> option (lscfg * N).
Definition LSound (f : lsmac) : Prop := forall c c' k, f c = Some (c', k) -> LB (sdenL c) (sdenL c') k.
Definition setL0 (v : lmv) (L : list run) : lmv :=
  LMV (vn v) L (vDg v) (vT v) (vR v) (vX v) (vdec v) (vphi v) (vP v) (vmem v).
Lemma left_split_app LL n L0 X : left_split LL = Some (n, L0) -> (2 <= length LL)%nat ->
  left_split (LL ++ X) = Some (n, L0 ++ X).
Proof.
  destruct LL as [|[[] a] rest]; cbn [left_split length]; try discriminate; intros H Hl.
  cbn [app left_split]. destruct (N.eqb_spec a 2) as [->|Ha].
  - destruct rest as [|[[] k] rest]; cbn [length] in Hl; [lia| |]; cbn [app]; injection H as <- <-; reflexivity.
  - destruct (N.ltb_spec 2 a); [|discriminate]. injection H as <- <-. reflexivity.
Qed.
Definition len2 (L : list run) : bool := match L with _ :: _ :: _ => true | _ => false end.
Lemma len2_spec L : len2 L = true -> (2 <= length L)%nat.
Proof. destruct L as [|? [|? ?]]; cbn; try discriminate; lia. Qed.
Theorem mklmv_appL q LL s RR v X : mklmv (q, LL, s, RR) = Some v -> len2 LL = true ->
  mklmv (appL (q, LL, s, RR) X) = Some (setL0 v (vL0 v ++ X)).
Proof.
  intros H HL. apply len2_spec in HL. cbn [appL]. destruct q, s; cbn [mklmv] in *; try discriminate.
  destruct (left_split LL) as [[n L0]|] eqn:E; [|discriminate]. rewrite (left_split_app _ _ _ X E HL).
  destruct (parse7 RR) as [[Dg T]|]; [|discriminate].
  destruct (strip _ RR) as [R'|]; [|discriminate]. injection H as <-. reflexivity.
Qed.
Definition appLk (X : list run) (r : rcfg * N) : rcfg * N := (appL (fst r) X, snd r).
Ltac dmatch := repeat match goal with |- context [match ?x with _ => _ end] => destruct x end.
Lemma jump9_appL v X : try_jump9_v (setL0 v (vL0 v ++ X)) = option_map (appLk X) (try_jump9_v v).
Proof. unfold try_jump9_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. cbv zeta. dmatch; reflexivity. Qed.
Lemma round_appL n L0 X Y T R : try_round n (L0 ++ Y) X T R = option_map (appLk Y) (try_round n L0 X T R).
Proof. unfold try_round. dmatch; reflexivity. Qed.
Lemma sweep_appL n L0 X Y T R :
  lin3e1b_sim8.try_sweep n (L0 ++ Y) X T R = option_map (appLk Y) (lin3e1b_sim8.try_sweep n L0 X T R).
Proof.
  unfold lin3e1b_sim8.try_sweep. dmatch; try reflexivity.
  cbn [option_map appLk fst snd]. unfold lin3e1b_sim8.sweep_out, appLk, appL. cbv zeta. cbn [fst snd]. rewrite <- app_assoc. reflexivity.
Qed.
Theorem at_lm9_appL v c c2 X : at_lm9_v (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (at_lm9_v v c).
Proof.
  unfold at_lm9_v. rewrite jump9_appL. destruct (try_jump9_v v); [reflexivity|]. cbn [option_map].
  unfold setL0 at 1 2 3 4 5 6 7 8 9 10. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  rewrite round_appL. destruct (try_round _ _ _ _ _); [reflexivity|]. cbn [option_map].
  unfold setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem]. apply sweep_appL.
Qed.
Definition m9L (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, []), ZL) =>
    let '(_, LL, _, _) := c in
    if len2 LL then
      match mklmv c with
      | Some v => match at_lm9_v v c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
      | None => None
      end
    else None
  | _ => None
  end.
Theorem m9L_sound : LSound m9L.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z as [|z Z]; [|discriminate]. cbn [m9L].
  destruct c as [[[q LL] s] RR]. destruct (len2 LL) eqn:HL; [|discriminate].
  destruct (mklmv (q, LL, s, RR)) as [v|] eqn:Hv; [|discriminate].
  destruct (at_lm9_v v (q, LL, s, RR)) as [[c1 k1]|] eqn:Ea; [|discriminate].
  intro H. injection H as <- <- <- <-.
  cbn [sdenL]. rewrite !sden_nil.
  pose proof (mklmv_appL _ _ _ _ _ (matL ZL) Hv HL) as Hv2.
  pose proof (at_lm9_appL v (q, LL, s, RR) (appL (q, LL, s, RR) (matL ZL)) (matL ZL)) as E.
  rewrite Ea in E. cbn [option_map appLk fst snd] in E.
  rewrite (at_lm9_v_eq _ _ Hv2) in E. exact (lin3e1b_sim9.at_lm9_sound _ _ _ E).
Qed.
Lemma takeW_app nr : forall LL cs rest X, takeW nr LL = (cs, rest) -> rest <> [] -> takeW nr (LL ++ X) = (cs, rest ++ X).
Proof.
  induction nr as [|nr IH]; intros LL cs rest X H Hr.
  - destruct LL as [|[b n] L']; cbn [takeW] in H; [injection H as _ <-; congruence|].
    cbn [app takeW]. destruct (3 <=? n)%N; injection H as <- <-; reflexivity.
  - destruct LL as [|[b n] L']; cbn [takeW] in H; [injection H as _ <-; congruence|].
    cbn [app takeW]. destruct (n <=? BW)%N.
    + destruct (takeW nr L') as [cs0 rest0] eqn:E. injection H as <- <-.
      rewrite (IH _ _ _ X E Hr). reflexivity.
    + destruct (3 <=? n)%N; injection H as <- <-; reflexivity.
Qed.
Lemma pushn1_nonempty b L : L <> [] -> pushn b 1 L <> [].
Proof. destruct L as [|[b' k] L]; [congruence|]. intros _. cbn. destruct (sym_eqb b b'); discriminate. Qed.
Lemma pushL_app cs : forall L X, L <> [] -> pushL cs (L ++ X) = pushL cs L ++ X /\ pushL cs L <> [].
Proof.
  induction cs as [|b cs IH]; intros L X HL; [split; [reflexivity|exact HL]|].
  cbn [pushL fold_right]. fold (pushL cs (L ++ X)). fold (pushL cs L).
  destruct (IH L X HL) as [E HN]. rewrite E. split; [apply pushn_app, HN|apply pushn1_nonempty, HN].
Qed.
Definition locL0 (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  let '(lw, Lr) := takeW NRW LL in
  match Lr with
  | [] => None
  | _ :: _ =>
    let '(rw, Rr) := takeW NRW RR in
    match lsearch LFUEL (q, lw, s, rw) 0 None with
    | Some (S n) =>
      match wsteps (S n) (q, lw, s, rw) with
      | Some (q', lw', s', rw') => Some ((q', pushL lw' Lr, s', pushL rw' Rr), N.of_nat (S n))
      | None => None
      end
    | _ => None
    end
  end.
Theorem locL0_sound c c' k X : locL0 c = Some (c', k) -> LB (denote (appL c X)) (denote (appL c' X)) k.
Proof.
  destruct c as [[[q LL] s] RR]. unfold locL0.
  destruct (takeW NRW LL) as [lw Lr] eqn:EL. destruct Lr as [|r0 Lr0]; [discriminate|].
  destruct (takeW NRW RR) as [rw Rr] eqn:ER.
  destruct (lsearch LFUEL (q, lw, s, rw) 0 None) as [[|n]|]; try discriminate.
  destruct (wsteps (S n) (q, lw, s, rw)) as [[[[q' lw'] s'] rw']|] eqn:Ew; [|discriminate].
  intro H. injection H as <- <-.
  pose proof (takeW_app _ _ _ _ X EL ltac:(discriminate)) as EL2.
  pose proof (wsteps_sound (den ((r0 :: Lr0) ++ X) 0inf) (den Rr 0inf) _ _ _ Ew) as Hm.
  exists (S n). split; [lia|]. cbn [appL].
  destruct (pushL_app lw' (r0 :: Lr0) X ltac:(discriminate)) as [EP _].
  rewrite !denote_eq, <- EP, !pushL_den, (takeW_den _ _ _ _ EL2), (takeW_den _ _ _ _ ER). exact Hm.
Qed.
Definition locL (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, []), ZL) => match locL0 c with Some (c', k) => Some (((c', []), ZL), k) | None => None end
  | _ => None
  end.
Theorem locL_sound : LSound locL.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. destruct Z as [|z Z]; [|discriminate]. cbn [locL].
  destruct (locL0 c) as [[c1 k1]|] eqn:E; [|discriminate]. intro H. injection H as <- <- <- <-.
  cbn [sdenL]. rewrite !sden_nil. exact (locL0_sound _ _ _ _ E).
Qed.
Definition walkS (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, Z), ZL) =>
    match c with
    | (C, LL, S1, (S0, a) :: Rr) =>
      if (2 <=? a)%N then
        let '(Tk1, Lr1) := parseToks lin3s4_ret2.bigF LL in
        match Lr1, ZL with
        | [], LTok b m :: ZL1 =>
          if Nat.leb 1 m then
            let '(Tk2, Lr2, ZL2) :=
              match ZL1 with
              | LRuns L2 :: ZL2 => let '(T2, R2) := parseToks lin3s4_ret2.bigF L2 in (T2, R2, ZL2)
              | _ => ([], [], ZL1)
              end in
            Some ((((C, Lr2, S1, pushm S0 2 (retV Tk2 [])),
                    TReg (b + m - 1) m :: map TRun (retV Tk1 (pushm S0 (a - 2) Rr)) ++ Z), ZL2), 0%N)
          else None
        | _, _ =>
          match Tk1 with
          | [] => None
          | _ :: _ => Some ((((C, Lr1, S1, pushm S0 2 (retV Tk1 (pushm S0 (a - 2) Rr))), Z), ZL), 0%N)
          end
        end
      else None
    | _ => None
    end
  end.
Lemma matI_TRun W Z : matI (map TRun W ++ Z) = W ++ matI Z.
Proof. induction W as [|r W IH]; [reflexivity|]. cbn [map app matI]. rewrite IH. reflexivity. Qed.
Lemma pushm_app_den b n R Y z : den (pushm b n (R ++ Y)) z = den (pushm b n R) (den Y z).
Proof. rewrite !pushm_den, den_app. reflexivity. Qed.
Lemma Forall_app' (P : nat -> Prop) l1 l2 : Forall P l1 -> Forall P l2 -> Forall P (l1 ++ l2).
Proof. intros H1 H2. apply Forall_app. split; assumption. Qed.
Lemma LB_eq a a' b b' k : a = a' -> b = b' -> LB a' b' k -> LB a b k.
Proof. intros -> ->. exact (fun h => h). Qed.
Lemma walkS_gen Tk1 Lr1 LL a Rr Z ZL : LL = stackN Tk1 ++ Lr1 -> Forall (le 2) (map N.to_nat Tk1) -> Tk1 <> [] ->
  (2 <= a)%N ->
  LB (sdenL (((C, LL, S1, (S0, a) :: Rr), Z), ZL)) (sdenL (((C, Lr1, S1, pushm S0 2 (retV Tk1 (pushm S0 (a - 2) Rr))), Z), ZL)) 0.
Proof.
  intros EL1 HF1 HT Ha.
  eapply LB_eq; [| |apply (walk_gen Tk1 (Lr1 ++ matL ZL) a (Rr ++ matI Z) HT HF1 Ha)].
  - rewrite sdenL_eq, denote_eq, EL1, !den_app. cbn [den]. rewrite !den_app. reflexivity.
  - rewrite sdenL_eq, denote_eq, !den_app, !pushm_den, (retV_den_gen _ (pushm S0 (a - 2) (Rr ++ matI Z))),
      (retV_den_gen _ (pushm S0 (a - 2) Rr)), pushm_app_den. reflexivity.
Qed.
Lemma retV_pushm_app Tk1 a Rr Z :
  den (retV Tk1 (pushm S0 (a - 2) Rr)) (den (matI Z) 0inf) = den (retV Tk1 (pushm S0 (a - 2) (Rr ++ matI Z))) 0inf.
Proof. rewrite (retV_den_gen Tk1 (pushm S0 (a - 2) Rr)), (retV_den_gen Tk1 (pushm S0 (a - 2) (Rr ++ matI Z))), pushm_app_den. reflexivity. Qed.
Lemma right_node_eq Tk1 b m Tk2 V z :
  den (pushm S0 2 (retV Tk2 [])) (den (regRuns (b + m - 1) m) (den (retV Tk1 V) z)) =
  den (pushm S0 2 (retV (Tk1 ++ toksN b m ++ Tk2) V)) z.
Proof.
  rewrite !pushm_den. f_equal. rewrite !retV_app.
  rewrite (retV_den_gen Tk2 (retV (toksN b m) (retV Tk1 V))). f_equal.
  rewrite (retV_den_gen (toksN b m)), retV_toks, regRuns_den. reflexivity.
Qed.
Lemma walkS_node Tk1 b m Tk2 Lr2 ZL2 LL ZL1 a Rr Z : (1 <= m)%nat -> (2 <= a)%N ->
  LL = stackN Tk1 ++ [] -> Forall (le 2) (map N.to_nat Tk1) ->
  matL ZL1 = stackN Tk2 ++ Lr2 ++ matL ZL2 -> Forall (le 2) (map N.to_nat Tk2) ->
  LB (sdenL (((C, LL, S1, (S0, a) :: Rr), Z), LTok b m :: ZL1))
     (sdenL (((C, Lr2, S1, pushm S0 2 (retV Tk2 [])), TReg (b + m - 1) m :: map TRun (retV Tk1 (pushm S0 (a - 2) Rr)) ++ Z), ZL2)) 0.
Proof.
  intros Hm Ha EL1 HF1 EM HF2.
  set (Tk := Tk1 ++ toksN b m ++ Tk2).
  assert (HF : Forall (le 2) (map N.to_nat Tk)).
  { unfold Tk. rewrite !map_app. apply Forall_app'; [exact HF1|]. apply Forall_app'; [apply toksN_ge2|exact HF2]. }
  assert (HT : Tk <> []).
  { unfold Tk. destruct m as [|m]; [lia|]. cbn [toksN]. destruct Tk1; discriminate. }
  eapply LB_eq; [| |apply (walk_gen Tk (Lr2 ++ matL ZL2) a (Rr ++ matI Z) HT HF Ha)].
  - rewrite sdenL_eq, denote_eq, EL1. cbn [matL]. rewrite EM. unfold Tk. rewrite !stackN_app, app_nil_r, !den_app.
    cbn [den]. rewrite !den_app. reflexivity.
  - rewrite sdenL_eq, denote_eq. cbn [matI]. rewrite matI_TRun, !den_app, retV_pushm_app, right_node_eq. reflexivity.
Qed.
Theorem walkS_sound : LSound walkS.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k. cbn [walkS].
  destruct c as [[[q LL] s] RR]. destruct q, s; try discriminate.
  destruct RR as [|[[] a] Rr]; try discriminate.
  destruct (N.leb_spec 2 a) as [Ha|]; [|discriminate].
  destruct (parseToks lin3s4_ret2.bigF LL) as [Tk1 Lr1] eqn:EP1.
  destruct (parseToks_spec _ _ _ _ EP1) as [EL1 HF1].
  assert (Hgen : (match Tk1 with [] => None | _ :: _ => Some ((((C, Lr1, S1, pushm S0 2 (retV Tk1 (pushm S0 (a - 2) Rr))), Z), ZL), 0%N) end
                  = Some ((c', Z', ZL'), k)) -> LB (sdenL (((C, LL, S1, (S0, a) :: Rr), Z), ZL)) (sdenL ((c', Z', ZL'))) k).
  { destruct Tk1 as [|t1 Tk1']; [discriminate|]. intro H. injection H as <- <- <- <-.
    apply (walkS_gen (t1 :: Tk1')); [exact EL1|exact HF1|discriminate|exact Ha]. }
  destruct Lr1 as [|r1 Lr1']; [|exact Hgen].
  destruct ZL as [|[L|b m] ZL1]; try exact Hgen.
  destruct (Nat.leb_spec 1 m) as [Hm|]; [|discriminate].
  assert (Hsplit : exists Tk2 Lr2 ZL2, (match ZL1 with
              | LRuns L2 :: ZL2 => let '(T2, R2) := parseToks lin3s4_ret2.bigF L2 in (T2, R2, ZL2)
              | _ => ([], [], ZL1) end) = (Tk2, Lr2, ZL2) /\ matL ZL1 = stackN Tk2 ++ Lr2 ++ matL ZL2 /\
              Forall (le 2) (map N.to_nat Tk2)).
  { destruct ZL1 as [|[L2|b2 m2] ZL2]; [exists (@nil N), (@nil run), (@nil litem); repeat split; constructor| |].
    - destruct (parseToks lin3s4_ret2.bigF L2) as [T2 R2] eqn:E2. destruct (parseToks_spec _ _ _ _ E2) as [-> HF2].
      exists T2, R2, ZL2. repeat split; [|exact HF2]. cbn [matL]. rewrite app_assoc. reflexivity.
    - exists (@nil N), (@nil run), (LTok b2 m2 :: ZL2). repeat split; constructor. }
  destruct Hsplit as (Tk2 & Lr2 & ZL2 & ES & EM & HF2). rewrite ES.
  intro H. injection H as <- <- <- <-.
  apply (walkS_node Tk1 b m Tk2 Lr2 ZL2); assumption.
Qed.
Definition unfoldL (sc : lscfg) : option (lscfg * N) :=
  match sc with
  | ((c, Z), LTok a (S m) :: ZL) =>
    Some (((appL c (stackN (toksN a 1)), Z), match m with O => ZL | _ => LTok (S a) m :: ZL end), 0%N)
  | ((c, Z), LTok a O :: ZL) => Some (((c, Z), ZL), 0%N)
  | ((c, Z), LRuns Lx :: ZL) => Some (((appL c Lx, Z), ZL), 0%N)
  | _ => None
  end.
Lemma LB_refl x : LB x x 0.
Proof. exists O. split; [lia|apply multistep_0]. Qed.
Lemma LB_same x y : y = x -> LB x y 0.
Proof. intros ->. apply LB_refl. Qed.
Theorem unfoldL_sound : LSound unfoldL.
Proof.
  intros [[c Z] ZL] [[c' Z'] ZL'] k.
  destruct ZL as [|[Lx|a [|m]] ZL]; cbn [unfoldL]; try discriminate; intro H; injection H as <- <- <- <-;
    apply LB_same.
  - cbn [sdenL matL]. rewrite appL_app. reflexivity.
  - reflexivity.
  - destruct m as [|m]; cbn [sdenL matL]; rewrite appL_app; [reflexivity|].
    reflexivity.
Qed.
