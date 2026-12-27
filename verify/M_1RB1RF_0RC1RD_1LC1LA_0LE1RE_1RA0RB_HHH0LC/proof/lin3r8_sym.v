From L3 Require Import b2_to_e25_far2 b2_to_r6_sym.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3r4_loc.
Import lin3r_rules lin3r_round lin3b2_rle lin3r4_loc lin3r2_halt lin3r6_sym.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Inductive item8 :=
  | Kc (b : Sym) (n : N)
  | Kv (b : Sym) (v : nat) (a d : N)
  | Kt (v : nat)
  | Ks (v : nat)
  | Krt (v : nat) (d : N)
  | Krs (v : nat)
  | Kd (v : nat) (a d : N)
  | Kdl (v : nat) (a d : N).
Definition dbw : list Sym := [S0; S1; S1; S1; S1; S1; S1].
Definition dtoks (j : nat) : list nat := concat (repeat [2; 3] j).
Definition xv (e : env) (v : nat) (a d : N) : nat := N.to_nat (ex e v + a - d).
Definition semI8 (e : env) (it : item8) (rest : side) : side :=
  match it with
  | Kc b n => [b]^^(N.to_nat n) *> rest
  | Kv b v a d => [b]^^(xv e v a d) *> rest
  | Kt v => ls rest (map N.to_nat (trainToks (eG e v)))
  | Ks v => ls rest (map N.to_nat (eT e v))
  | Krt v d => imgR (rev (eG e v)) d rest
  | Krs v => imgS (map N.to_nat (eT e v)) rest
  | Kd v a d => dbw^^(xv e v a d) *> rest
  | Kdl v a d => ls rest (dtoks (xv e v a d))
  end.
Definition semL8 (e : env) (I : list item8) (far : side) : side := fold_right (semI8 e) far I.
Definition sc8 := (Q * list item8 * list item8)%type.
Definition sem8 (e : env) (c : sc8) (l r : side) : Q * tape :=
  let '(q, LI, RI) := c in semL8 e LI l {{q}}> semL8 e RI r.
Record bnds8 := mkB8 { cx : list (nat * N); cg : list (nat * N); ct : list nat; cu : list nat }.
Definition wf8 (Bd : bnds8) (e : env) : Prop :=
  wfE (mkB (cx Bd) (cg Bd) (ct Bd ++ cu Bd)) e /\
  Forall (fun v => Forall (fun t => t = 2%N \/ t = 3%N) (eT e v)) (cu Bd).
Definition toB (Bd : bnds8) : bnds := mkB (cx Bd) (cg Bd) (ct Bd ++ cu Bd).
Lemma wf8_x Bd e v b : wf8 Bd e -> lookupB (cx Bd) v = Some b -> (b <= ex e v)%N.
Proof. intros [H _]. exact (wf_x (toB Bd) e v b H). Qed.
Lemma wf8_g Bd e v b : wf8 Bd e -> lookupB (cg Bd) v = Some b -> eG e v <> [] /\ Forall (fun g => (b <= g)%N) (eG e v).
Proof. intros [H _]. exact (wf_g (toB Bd) e v b H). Qed.
Lemma wf8_t Bd e v : wf8 Bd e -> existsb (Nat.eqb v) (ct Bd ++ cu Bd) = true -> Forall (fun t => (2 <= t)%N) (eT e v).
Proof. intros [H _]. exact (wf_t (toB Bd) e v H). Qed.
Lemma wf8_u Bd e v : wf8 Bd e -> existsb (Nat.eqb v) (cu Bd) = true -> Forall (fun t => t = 2%N \/ t = 3%N) (eT e v).
Proof.
  intros [_ H] Hl. apply existsb_exists in Hl. destruct Hl as [w [Hw Ew]].
  apply Nat.eqb_eq in Ew. subst w. rewrite Forall_forall in H. exact (H _ Hw).
Qed.
Lemma imgS_dtoks j : forall r, imgS (dtoks j) r = dbw^^j *> r.
Proof.
  induction j as [|j IH]; intro r; [reflexivity|].
  change (dtoks (S j)) with ([2; 3] ++ dtoks j). rewrite imgS_app, IH.
  change (imgS [2; 3] r) with (dbw *> r).
  change (dbw ^^ S j) with (dbw ++ dbw ^^ j). rewrite <- lpow_shift, Str_app_assoc. reflexivity.
Qed.
Lemma dbw_peek j r : 1 <= j -> dbw^^j *> r = dbw *> dbw^^(j - 1) *> r.
Proof. intro H. destruct j as [|j]; [lia|]. cbn [lpow]. rewrite <- Str_app_assoc. replace (S j - 1) with j by lia. reflexivity. Qed.
Lemma sweep_img K : Forall (fun t => t = 2 \/ t = 3) K -> forall l r,
  l {{B}}> imgS K r -[tm]->* ls l K {{B}}> r.
Proof.
  induction K as [|t K IH] using rev_ind; intros HF l r; [apply evstep_refl|].
  apply Forall_app in HF as [HF Ht]. inversion Ht as [|x y Ht2 _]; subst.
  rewrite imgS_app, ls_app6. cbn [imgS].
  eapply evstep_trans; [|apply (IH HF)].
  destruct Ht2 as [-> | ->]; cbn [img1 Nat.sub lpow app Str_app].
  - exact (c_sw0 l (imgS K r)).
  - exact (c_sw1 l (imgS K r)).
Qed.
Definition peek8 (Bd : bnds8) (it : item8) : option (list Sym * item8) :=
  match it with
  | Kv b v a d => match lookupB (cx Bd) v with
                  | Some lb => if (d + 3 <=? lb + a)%N then Some ([b; b], Kv b v a (d + 2)) else None
                  | None => None end
  | Krt v d => match lookupB (cg Bd) v with
               | Some lb => if (d + 7 <=? lb)%N then Some ([S0; S0], Krt v (d + 2)) else None
               | None => None end
  | Kd v a d => match lookupB (cx Bd) v with
                | Some lb => if (d + 1 <=? lb + a)%N then Some (dbw, Kd v a (d + 1)) else None
                | None => None end
  | _ => None
  end.
Lemma peek8_sem Bd e it cs it' rest : wf8 Bd e -> peek8 Bd it = Some (cs, it') -> semI8 e it rest = cs *> semI8 e it' rest.
Proof.
  intros Hw Hp. destruct it as [b n|b v a d|v|v|v d|v|v a d|v a d]; cbn [peek8] in Hp; try discriminate.
  - destruct (lookupB (cx Bd) v) as [lb|] eqn:El; [|discriminate].
    destruct (N.leb_spec (d + 3) (lb + a)) as [Hd|]; [|discriminate]. injection Hp as <- <-.
    pose proof (wf8_x Bd e v lb Hw El). cbn [semI8]. unfold xv.
    rewrite (lpow2 b (N.to_nat (ex e v + a - d))) by lia.
    replace (N.to_nat (ex e v + a - d) - 2) with (N.to_nat (ex e v + a - (d + 2))) by lia. reflexivity.
  - destruct (lookupB (cg Bd) v) as [lb|] eqn:El; [|discriminate].
    destruct (N.leb_spec (d + 7) lb) as [Hd|]; [|discriminate]. injection Hp as <- <-.
    destruct (wf8_g Bd e v lb Hw El) as [HG HF]. cbn [semI8].
    apply imgR_peek with lb; [|apply Forall_rev; exact HF|exact Hd].
    intro E. apply HG. apply (f_equal (@rev N)) in E. rewrite rev_involutive in E. exact E.
  - destruct (lookupB (cx Bd) v) as [lb|] eqn:El; [|discriminate].
    destruct (N.leb_spec (d + 1) (lb + a)) as [Hd|]; [|discriminate]. injection Hp as <- <-.
    pose proof (wf8_x Bd e v lb Hw El). cbn [semI8]. unfold xv.
    rewrite (dbw_peek (N.to_nat (ex e v + a - d))) by lia.
    replace (N.to_nat (ex e v + a - d) - 1) with (N.to_nat (ex e v + a - (d + 1))) by lia. reflexivity.
Qed.
Fixpoint takeI8 (Bd : bnds8) (nr : nat) (I : list item8) : list Sym * list item8 :=
  match I with
  | [] => ([], [])
  | Kc b n :: I' =>
    match nr with
    | O => ([], I)
    | S nr' => if (n <=? BW)%N then let '(cs, rest) := takeI8 Bd nr' I' in (repeat b (N.to_nat n) ++ cs, rest)
               else ([b; b], Kc b (n - 2) :: I')
    end
  | it :: I' => match peek8 Bd it with Some (cs, it') => (cs, it' :: I') | None => ([], I) end
  end.
Lemma takeI8_sem Bd e nr : wf8 Bd e -> forall I cs rest far, takeI8 Bd nr I = (cs, rest) ->
  semL8 e I far = cs *> semL8 e rest far.
Proof.
  intro Hw. induction nr as [|nr IH]; intros I cs rest far H.
  - destruct I as [|it I']; cbn [takeI8] in H; [injection H as <- <-; reflexivity|].
    destruct it as [b n|b v a d|v|v|v d|v|v a d|v a d]; try (injection H as <- <-; reflexivity);
      (destruct (peek8 Bd _) as [[cs0 it']|] eqn:Ep; injection H as <- <-; [|reflexivity]);
      cbn [semL8 fold_right]; rewrite (peek8_sem Bd e _ _ _ _ Hw Ep); reflexivity.
  - destruct I as [|it I']; cbn [takeI8] in H; [injection H as <- <-; reflexivity|].
    destruct it as [b n|b v a d|v|v|v d|v|v a d|v a d];
      try (destruct (peek8 Bd _) as [[cs0 it']|] eqn:Ep; injection H as <- <-; [|reflexivity];
           cbn [semL8 fold_right]; rewrite (peek8_sem Bd e _ _ _ _ Hw Ep); reflexivity).
    destruct (N.leb_spec n BW) as [Hb|Hb].
    + destruct (takeI8 Bd nr I') as [cs0 rest0] eqn:E. injection H as <- <-.
      change (semL8 e (Kc b n :: I') far) with ([b]^^(N.to_nat n) *> semL8 e I' far).
      rewrite (IH _ _ _ far E), repeat_lpow_sym, <- Str_app_assoc. reflexivity.
    + injection H as <- <-. cbn [semL8 fold_right semI8].
      unfold BW in Hb. rewrite (lpow2 b (N.to_nat n)) by lia.
      replace (N.to_nat n - 2) with (N.to_nat (n - 2)) by lia. reflexivity.
Qed.
Definition npush8 (Bd : bnds8) (it : item8) (I : list item8) : list item8 :=
  match it with
  | Kc b n => if (n =? 0)%N then I else
              match I with
              | Kc b' m :: I' => if sym_eqb b b' then Kc b (n + m) :: I' else it :: I
              | Kv b' v a d :: I' =>
                if sym_eqb b b' then
                  match lookupB (cx Bd) v with
                  | Some lb => if (d <=? lb + a)%N then Kv b v (a + n) d :: I' else it :: I
                  | None => it :: I
                  end
                else it :: I
              | _ => it :: I
              end
  | _ => it :: I
  end.
Lemma npush8_sem Bd e it I far : wf8 Bd e -> semL8 e (npush8 Bd it I) far = semL8 e (it :: I) far.
Proof.
  intro Hw.
  destruct it as [b n|b v a d|v|v|v d|v|v a d|v a d]; try reflexivity. cbn [npush8].
  destruct (N.eqb_spec n 0) as [->|Hn]; [reflexivity|].
  destruct I as [|[b' m|b' v a d|v|v|v d|v|v a d|v a d] I']; try reflexivity.
  - destruct (sym_eqb b b') eqn:E; [|reflexivity]. apply sym_eqb_true in E. subst b'.
    cbn [semL8 fold_right semI8]. rewrite N2Nat.inj_add, app_lpow_add. reflexivity.
  - destruct (sym_eqb b b') eqn:E; [|reflexivity]. apply sym_eqb_true in E. subst b'.
    destruct (lookupB (cx Bd) v) as [lb|] eqn:El; [|reflexivity].
    destruct (N.leb_spec d (lb + a)) as [Hd|]; [|reflexivity].
    pose proof (wf8_x Bd e v lb Hw El).
    cbn [semL8 fold_right semI8]. unfold xv. rewrite app_lpow_add. f_equal. f_equal. lia.
Qed.
Definition nappI8 (Bd : bnds8) (Ai I : list item8) : list item8 := fold_right (npush8 Bd) I Ai.
Lemma nappI8_sem Bd e Ai I far : wf8 Bd e -> semL8 e (nappI8 Bd Ai I) far = semL8 e (Ai ++ I) far.
Proof.
  intro Hw. induction Ai as [|it Ai IH]; [reflexivity|]. cbn [nappI8 fold_right app]. fold (nappI8 Bd Ai I).
  rewrite (npush8_sem Bd e _ _ _ Hw). cbn [semL8 fold_right]. fold (semL8 e (Ai ++ I) far).
  fold (semL8 e (nappI8 Bd Ai I) far). rewrite IH. reflexivity.
Qed.
Definition cellsI8 (cs : list Sym) : list item8 := map (fun b => Kc b 1) cs.
Lemma cellsI8_sem e cs I far : semL8 e (cellsI8 cs ++ I) far = cs *> semL8 e I far.
Proof. induction cs as [|b cs IH]; [reflexivity|]. cbn [cellsI8 map app semL8 fold_right semI8]. fold (cellsI8 cs).
  fold (semL8 e (cellsI8 cs ++ I) far). rewrite IH. reflexivity. Qed.
Definition wcfg8 := (Q * list Sym * list Sym)%type.
Definition wden8 (l r : side) (c : wcfg8) : Q * tape := let '(q, lw, rw) := c in lw *> l {{q}}> rw *> r.
Definition wstep8 (c : wcfg8) : option wcfg8 :=
  let '(q, lw, rw) := c in
  match rw with
  | [] => None
  | h :: rw' =>
    match tm (q, h) with
    | None => None
    | Some (s', L, q') => match lw with a :: lw' => Some (q', lw', a :: s' :: rw') | [] => None end
    | Some (s', R, q') => Some (q', s' :: lw, rw')
    end
  end.
Lemma wstep8_sound l r c c' : wstep8 c = Some c' -> wden8 l r c -[tm]-> wden8 l r c'.
Proof.
  destruct c as [[q lw] rw]. unfold wstep8.
  destruct rw as [|h rw']; [discriminate|].
  destruct (tm (q, h)) as [[[s' []] q']|] eqn:Ht; intro H; try discriminate.
  - destruct lw as [|a lw']; [discriminate|]. injection H as <-. cbn [wden8].
    exact (step_left (l := a >> lw' *> l) (r := rw' *> r) Ht).
  - injection H as <-. cbn [wden8].
    exact (step_right (l := lw *> l) (r := rw' *> r) Ht).
Qed.
Fixpoint wsteps8 (n : nat) (c : wcfg8) : option wcfg8 :=
  match n with O => Some c | S n' => match wstep8 c with Some c1 => wsteps8 n' c1 | None => None end end.
Lemma wsteps8_sound l r n : forall c c', wsteps8 n c = Some c' -> wden8 l r c -[tm]->> n / wden8 l r c'.
Proof.
  induction n as [|n IH]; intros c c' H; cbn [wsteps8] in H.
  - injection H as <-. apply multistep_0.
  - destruct (wstep8 c) as [c1|] eqn:E; [|discriminate].
    eapply multistep_S; [exact (wstep8_sound l r _ _ E)|exact (IH _ _ H)].
Qed.
Definition winPh8 (Bd : bnds8) (n : nat) (c : sc8) : option sc8 :=
  let '(q, LI, RI) := c in
  let '(lw, Lr) := takeI8 Bd NRW LI in
  let '(rw, Rr) := takeI8 Bd NRW RI in
  match wsteps8 n (q, lw, rw) with
  | Some (q', lw', rw') => Some (q', nappI8 Bd (cellsI8 lw') Lr, nappI8 Bd (cellsI8 rw') Rr)
  | None => None
  end.
Lemma winPh8_sound Bd e n c c' l r : wf8 Bd e -> winPh8 Bd n c = Some c' -> sem8 e c l r -[tm]->> n / sem8 e c' l r.
Proof.
  intros Hw H. destruct c as [[q LI] RI]. unfold winPh8 in H.
  destruct (takeI8 Bd NRW LI) as [lw Lr] eqn:EL. destruct (takeI8 Bd NRW RI) as [rw Rr] eqn:ER.
  destruct (wsteps8 n (q, lw, rw)) as [[[q' lw'] rw']|] eqn:Ew; [|discriminate].
  injection H as <-. cbn [sem8].
  rewrite (takeI8_sem Bd e NRW Hw LI lw Lr l EL), (takeI8_sem Bd e NRW Hw RI rw Rr r ER).
  rewrite !(nappI8_sem Bd e _ _ _ Hw), !cellsI8_sem.
  exact (wsteps8_sound (semL8 e Lr l) (semL8 e Rr r) n _ _ Ew).
Qed.
Definition swPh (Bd : bnds8) (c : sc8) : option sc8 :=
  match c with
  | (B, LI, Krs v :: RI) => if existsb (Nat.eqb v) (cu Bd) then Some (B, Ks v :: LI, RI) else None
  | (B, LI, Kd v a d :: RI) => Some (B, Kdl v a d :: LI, RI)
  | _ => None
  end.
Lemma swPh_sound Bd e c c' l r : wf8 Bd e -> swPh Bd c = Some c' -> sem8 e c l r -[tm]->* sem8 e c' l r.
Proof.
  intros Hw H. destruct c as [[q LI] RI].
  destruct q; try discriminate. destruct RI as [|it RI]; [discriminate|].
  destruct it as [b n|b v a d|v|v|v d|v|v a d|v a d]; cbn [swPh] in H; try discriminate.
  - destruct (existsb (Nat.eqb v) (cu Bd)) eqn:Eu; [|discriminate]. injection H as <-.
    cbn [sem8 semL8 fold_right semI8]. apply sweep_img.
    pose proof (wf8_u Bd e v Hw Eu) as HF. clear -HF. induction (eT e v) as [|t T IH]; [constructor|].
    inversion HF; subst. cbn [map]. constructor; [lia|]. apply IH. assumption.
  - injection H as <-. cbn [sem8 semL8 fold_right semI8].
    rewrite <- imgS_dtoks. apply sweep_img.
    generalize (xv e v a d) as j. intro j. induction j as [|j IH]; [constructor|].
    change (dtoks (S j)) with ([2; 3] ++ dtoks j). apply Forall_app. split; [|exact IH].
    repeat constructor; lia.
Qed.
Inductive tok8 := TC8 (t : N) | TT8 (v : nat) | TS8 (v : nat) | TD8 (v : nat) (a d : N).
Definition tokN8 (e : env) (k : tok8) : list nat :=
  match k with
  | TC8 t => [N.to_nat t]
  | TT8 v => map N.to_nat (trainToks (eG e v))
  | TS8 v => map N.to_nat (eT e v)
  | TD8 v a d => dtoks (xv e v a d)
  end.
Definition toksN8 (e : env) (K : list tok8) : list nat := flat_map (tokN8 e) K.
Fixpoint parseI8 (Bd : bnds8) (fuel : nat) (LI : list item8) : list tok8 * list item8 :=
  match fuel with
  | O => ([], LI)
  | S f =>
    match LI with
    | Kc S0 o :: Kc S1 t :: LI' =>
      if ((o =? 1) && (2 <=? t))%N then let '(K, Lr) := parseI8 Bd f LI' in (TC8 t :: K, Lr) else ([], LI)
    | Kt v :: LI' =>
      match lookupB (cg Bd) v with
      | Some lb => if (2 <=? lb)%N then let '(K, Lr) := parseI8 Bd f LI' in (TT8 v :: K, Lr) else ([], LI)
      | None => ([], LI)
      end
    | Ks v :: LI' =>
      if existsb (Nat.eqb v) (ct Bd ++ cu Bd) then let '(K, Lr) := parseI8 Bd f LI' in (TS8 v :: K, Lr) else ([], LI)
    | Kdl v a d :: LI' => let '(K, Lr) := parseI8 Bd f LI' in (TD8 v a d :: K, Lr)
    | _ => ([], LI)
    end
  end.
Lemma dtoks_ge2 j : Forall (le 2) (dtoks j).
Proof.
  induction j as [|j IH]; [constructor|].
  change (dtoks (S j)) with ([2; 3] ++ dtoks j). apply Forall_app. split; [|exact IH]. repeat constructor; lia.
Qed.
Lemma parseI8_sem Bd e fuel : wf8 Bd e -> forall LI K Lr far, parseI8 Bd fuel LI = (K, Lr) ->
  semL8 e LI far = ls (semL8 e Lr far) (toksN8 e K) /\ Forall (le 2) (toksN8 e K).
Proof.
  intro Hw. induction fuel as [|f IH]; intros LI K Lr far H; cbn [parseI8] in H.
  - injection H as <- <-. split; [reflexivity|constructor].
  - assert (D : forall L0, ([], L0) = (K, Lr) -> L0 = LI -> semL8 e LI far = ls (semL8 e Lr far) (toksN8 e K) /\ Forall (le 2) (toksN8 e K))
      by (intros L0 E ->; injection E as <- <-; split; [reflexivity|constructor]).
    destruct LI as [|it LI']; [apply (D _ H); reflexivity|].
    destruct it as [[] o|b v a d|v|v|v d|v|v a d|v a d]; try (apply (D _ H); reflexivity).
    + destruct LI' as [|[[] t|b v a d|v|v|v d|v|v a d|v a d] LI'']; try (apply (D _ H); reflexivity).
      destruct ((o =? 1) && (2 <=? t))%N eqn:Eb; [|apply (D _ H); reflexivity].
      apply andb_prop in Eb as [E1 E2]. apply N.eqb_eq in E1. apply N.leb_le in E2. subst o.
      destruct (parseI8 Bd f LI'') as [K0 Lr0] eqn:E. injection H as <- <-.
      destruct (IH _ _ _ far E) as [H1 H2].
      unfold toksN8. cbn [flat_map tokN8 app]. fold (toksN8 e K0). split.
      * rewrite ls_cons1, <- H1. reflexivity.
      * constructor; [lia|exact H2].
    + destruct (lookupB (cg Bd) v) as [lb|] eqn:El; [|apply (D _ H); reflexivity].
      destruct (N.leb_spec 2 lb) as [Hl|]; [|apply (D _ H); reflexivity].
      destruct (parseI8 Bd f LI') as [K0 Lr0] eqn:E. injection H as <- <-.
      destruct (IH _ _ _ far E) as [H1 H2]. destruct (wf8_g Bd e v lb Hw El) as [_ HF].
      unfold toksN8. cbn [flat_map tokN8]. fold (toksN8 e K0). split.
      * rewrite ls_app6, <- H1. reflexivity.
      * apply Forall_app. split; [|exact H2].
        clear -HF Hl. induction (eG e v) as [|g G IHG]; [constructor|]. inversion HF; subst.
        cbn [trainToks flat_map app map]. constructor; [cbn; lia|]. constructor; [lia|]. apply IHG. assumption.
    + destruct (existsb (Nat.eqb v) (ct Bd ++ cu Bd)) eqn:Eb; [|apply (D _ H); reflexivity].
      destruct (parseI8 Bd f LI') as [K0 Lr0] eqn:E. injection H as <- <-.
      destruct (IH _ _ _ far E) as [H1 H2]. pose proof (wf8_t Bd e v Hw Eb) as HF.
      unfold toksN8. cbn [flat_map tokN8]. fold (toksN8 e K0). split.
      * rewrite ls_app6, <- H1. reflexivity.
      * apply Forall_app. split; [|exact H2].
        clear -HF. induction (eT e v) as [|g G IHG]; [constructor|]. inversion HF; subst.
        cbn [map]. constructor; [lia|]. apply IHG. assumption.
    + destruct (parseI8 Bd f LI') as [K0 Lr0] eqn:E. injection H as <- <-.
      destruct (IH _ _ _ far E) as [H1 H2].
      unfold toksN8. cbn [flat_map tokN8]. fold (toksN8 e K0). split.
      * rewrite ls_app6, <- H1. reflexivity.
      * apply Forall_app. split; [apply dtoks_ge2|exact H2].
Qed.
Definition imgk8 (k : tok8) : list item8 :=
  match k with
  | TC8 t => [Kc S0 (t - 2); Kc S1 3]
  | TT8 v => [Krt v 0]
  | TS8 v => [Krs v]
  | TD8 v a d => [Kd v a d]
  end.
Fixpoint imgI8 (K : list tok8) (acc : list item8) : list item8 :=
  match K with [] => acc | k :: K' => imgI8 K' (imgk8 k ++ acc) end.
Lemma imgI8_sem e K : forall acc far, semL8 e (imgI8 K acc) far = imgS (toksN8 e K) (semL8 e acc far).
Proof.
  induction K as [|k K IH]; intros acc far; [reflexivity|]. cbn [imgI8].
  rewrite IH. unfold toksN8. cbn [flat_map]. rewrite imgS_app. fold (toksN8 e K). f_equal.
  destruct k as [t|v|v|v a d]; cbn [imgk8 tokN8].
  - cbn [map imgS img1 app semL8 fold_right semI8]. rewrite N2Nat.inj_sub. reflexivity.
  - cbn [app semL8 fold_right semI8]. rewrite imgS_train. reflexivity.
  - reflexivity.
  - cbn [app semL8 fold_right semI8]. rewrite imgS_dtoks. reflexivity.
Qed.
Definition walkOut (Bd : bnds8) (K : list tok8) (a : N) (RI' : list item8) : list item8 :=
  Kc S1 1 :: Kc S0 2 :: imgI8 K (npush8 Bd (Kc S0 (a - 2)) RI').
Arguments walkOut : simpl never.
Definition walkPh8 (Bd : bnds8) (c : sc8) : option sc8 :=
  match c with
  | (C, LI, Kc S1 o :: Kc S0 a :: RI') =>
    if ((o =? 1) && (2 <=? a))%N then
      match parseI8 Bd (length LI) LI with
      | ([], _) => None
      | (K, Lr) => Some (C, Lr, walkOut Bd K a RI')
      end
    else None
  | _ => None
  end.
Lemma walkPh8_sound Bd e c c' l r : wf8 Bd e -> walkPh8 Bd c = Some c' -> sem8 e c l r -[tm]->* sem8 e c' l r.
Proof.
  intros Hw H. destruct c as [[q LI] RI].
  destruct q; try discriminate.
  destruct RI as [|[b o|b v a0 d|v|v|v d|v|v a0 d|v a0 d] RI]; try discriminate. destruct b; try discriminate.
  destruct RI as [|[b a|b v a0 d|v|v|v d|v|v a0 d|v a0 d] RI']; try discriminate. destruct b; try discriminate.
  cbn [walkPh8] in H.
  destruct ((o =? 1) && (2 <=? a))%N eqn:Eb; [|discriminate].
  apply andb_prop in Eb as [E1 E2]. apply N.eqb_eq in E1. apply N.leb_le in E2. subst o.
  destruct (parseI8 Bd (length LI) LI) as [K Lr] eqn:EP. destruct K as [|k0 K0]; [discriminate|].
  injection H as <-. destruct (parseI8_sem Bd e _ Hw LI _ _ l EP) as [H1 H2].
  assert (EA : semL8 e (Kc S1 1 :: Kc S0 a :: RI') r = [S1; S0; S0] *> [S0]^^(N.to_nat (a - 2)) *> semL8 e RI' r).
  { change (semL8 e (Kc S1 1 :: Kc S0 a :: RI') r) with ([S1]^^1 *> [S0]^^(N.to_nat a) *> semL8 e RI' r).
    rewrite (lpow2 S0 (N.to_nat a)) by lia. replace (N.to_nat a - 2) with (N.to_nat (a - 2)) by lia. reflexivity. }
  assert (EB : semL8 e (walkOut Bd (k0 :: K0) a RI') r =
               [S1; S0; S0] *> imgS (toksN8 e (k0 :: K0)) ([S0]^^(N.to_nat (a - 2)) *> semL8 e RI' r)).
  { change (semL8 e (walkOut Bd (k0 :: K0) a RI') r) with
      ([S1]^^1 *> [S0]^^2 *> semL8 e (imgI8 (k0 :: K0) (npush8 Bd (Kc S0 (a - 2)) RI')) r).
    rewrite imgI8_sem, (npush8_sem Bd e _ _ _ Hw). reflexivity. }
  unfold sem8. rewrite EA, EB, H1. cbn [Str_app hd tl].
  exact (walk_sym _ _ _ H2).
Qed.
Inductive phase8 := PW8 (n : nat) | PS8 | PK8.
Fixpoint exec8 (Bd : bnds8) (ps : list phase8) (c : sc8) : option (sc8 * N) :=
  match ps with
  | [] => Some (c, 0%N)
  | PW8 n :: ps' => match winPh8 Bd n c with
                    | Some c1 => match exec8 Bd ps' c1 with Some (c2, k) => Some (c2, (N.of_nat n + k)%N) | None => None end
                    | None => None end
  | PS8 :: ps' => match swPh Bd c with Some c1 => exec8 Bd ps' c1 | None => None end
  | PK8 :: ps' => match walkPh8 Bd c with Some c1 => exec8 Bd ps' c1 | None => None end
  end.
Theorem exec8_sound Bd e ps : forall c c' k l r, wf8 Bd e -> exec8 Bd ps c = Some (c', k) ->
  exists t, (N.to_nat k <= t) /\ sem8 e c l r -[tm]->> t / sem8 e c' l r.
Proof.
  induction ps as [|[n| |] ps IH]; intros c c' k l r Hw H; cbn [exec8] in H.
  - injection H as <- <-. exists O. split; [cbn; lia|apply multistep_0].
  - destruct (winPh8 Bd n c) as [c1|] eqn:E1; [|discriminate].
    destruct (exec8 Bd ps c1) as [[c2 k2]|] eqn:E2; [|discriminate]. injection H as <- <-.
    destruct (IH _ _ _ l r Hw E2) as [t [Ht H2]].
    exists (n + t). split; [lia|]. eapply multistep_trans; [exact (winPh8_sound Bd e n c c1 l r Hw E1)|exact H2].
  - destruct (swPh Bd c) as [c1|] eqn:E1; [|discriminate].
    destruct (IH _ _ _ l r Hw H) as [t [Ht H2]].
    pose proof (swPh_sound Bd e c c1 l r Hw E1) as H1. apply multistep_evstep_iff in H1. destruct H1 as [t1 H1].
    exists (t1 + t). split; [lia|]. eapply multistep_trans; [exact H1|exact H2].
  - destruct (walkPh8 Bd c) as [c1|] eqn:E1; [|discriminate].
    destruct (IH _ _ _ l r Hw H) as [t [Ht H2]].
    pose proof (walkPh8_sound Bd e c c1 l r Hw E1) as H1. apply multistep_evstep_iff in H1. destruct H1 as [t1 H1].
    exists (t1 + t). split; [lia|]. eapply multistep_trans; [exact H1|exact H2].
Qed.
Definition exec8_4 (Bd : bnds8) (ps : list phase8) (c : sc8) : option (sc8 * N) :=
  match exec8 Bd ps c with
  | Some (c', k) => match winPh8 Bd 4 c' with Some _ => Some (c', k) | None => None end
  | None => None
  end.
Theorem exec8_4_sound Bd e ps c c' k l r : wf8 Bd e -> exec8_4 Bd ps c = Some (c', k) ->
  exists t, (N.to_nat k <= t) /\ sem8 e c l r -[tm]->> t / sem8 e c' l r /\
    forall i ci, i <= t -> sem8 e c l r -[tm]->> i / ci -> ~ Dpat ci.
Proof.
  intros Hw H. unfold exec8_4 in H.
  destruct (exec8 Bd ps c) as [[c1 k1]|] eqn:E; [|discriminate].
  destruct (winPh8 Bd 4 c1) as [c2|] eqn:E4; [|discriminate]. injection H as <- <-.
  destruct (exec8_sound Bd e ps c c1 k1 l r Hw E) as [t [Ht Hr]].
  exists t. split; [exact Ht|]. split; [exact Hr|].
  exact (run_noDpat _ _ _ _ Hr (winPh8_sound Bd e 4 c1 c2 l r Hw E4)).
Qed.
