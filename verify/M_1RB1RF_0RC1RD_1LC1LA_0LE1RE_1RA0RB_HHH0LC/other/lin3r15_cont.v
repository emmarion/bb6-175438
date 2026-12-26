From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3r2_halt lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_tab.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Fixpoint cellsR (Lr : list run) : list Sym :=
  match Lr with [] => [] | (b, n) :: Lr' => repeat b (N.to_nat n) ++ cellsR Lr' end.
Lemma lpow1_repeat (b : Sym) k : [b]^^k = repeat b k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat]. rewrite <- IH. reflexivity. Qed.
Lemma den_cells Lr : forall r, den Lr r = cellsR Lr *> r.
Proof.
  induction Lr as [|[b n] Lr IH]; intro r; [reflexivity|].
  cbn [den cellsR]. rewrite IH, Str_app_assoc, lpow1_repeat. reflexivity.
Qed.
Lemma semL8_runsI e Lr J r : semL8 e (runsI Lr ++ J) r = cellsR Lr *> semL8 e J r.
Proof. rewrite runsI_sem, den_cells. reflexivity. Qed.
Fixpoint syms_eqb2 (a b : list Sym) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => sym_eqb x y && syms_eqb2 a' b'
  | _, _ => false
  end.
Lemma syms_eqb2_eq a : forall b, syms_eqb2 a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply sym_eqb_true in H1. subst. f_equal. exact (IH _ H2).
Qed.
Fixpoint cnt (b : Sym) (cs : list Sym) : nat * list Sym :=
  match cs with
  | x :: cs' => if sym_eqb x b then let '(k, r) := cnt b cs' in (S k, r) else (O, cs)
  | [] => (O, [])
  end.
Fixpoint decD (fuel : nat) (cs : list Sym) (acc : list nat) : list nat * tailT * list Sym :=
  match fuel with
  | O => (rev acc, tE, cs)
  | S f =>
    let '(a, r1) := cnt S0 cs in
    let '(j, r2) := cnt S1 r1 in
    if Nat.eqb j 0%nat then (rev acc, tE, cs)
    else if Nat.leb a 8%nat then
      let q := (j / 3)%nat in let rm := (j mod 3)%nat in
      if Nat.eqb q 0%nat then
        (if Nat.eqb j 2%nat && Nat.eqb a 1%nat then (rev acc, t011, r2)
         else if Nat.eqb j 2%nat && Nat.eqb a 2%nat then (rev acc, t0011, r2) else (rev acc, tE, cs))
      else
        let acc' := repeat 0%nat (q - 1) ++ a :: acc in
        if Nat.eqb rm 0%nat then decD f r2 acc'
        else if Nat.eqb rm 1%nat then (rev acc', t1, r2) else (rev acc', t11, r2)
    else (rev acc, tE, cs)
  end.
Fixpoint splitKrs (I : list item8) : option (list item8 * list item8) :=
  match I with
  | [] => None
  | Krs 0 :: I' => Some ([], I')
  | it :: I' => match splitKrs I' with Some (Ai, Bi) => Some (it :: Ai, Bi) | None => None end
  end.
Fixpoint kcPre (I : list item8) : list run * list item8 :=
  match I with
  | Kc b n :: I' => let '(Lr, Rr) := kcPre I' in ((b, n) :: Lr, Rr)
  | _ => ([], I)
  end.
Record rpd := RP { pTop : list nat; pLd : list nat; pTl : tailT; pRI : list item8;
                   pA : N; pDd : N; pLd' : list nat; pTl' : tailT; pRc : list Sym; pRO : list item8 }.
Definition tails : list tailT := [tE; t1; t11; t011; t0011].
Definition rpInAt (c : sc8) (top : list nat) (Bi : list item8) (j : nat) (tl : tailT) : option (list nat * tailT * list item8) :=
  let '(Lr, _) := kcPre (firstn j Bi) in
  let '(Ld, tl', rest) := decD 64 (cellsR Lr) [] in
  if sc8_eqb (tplLM true 0 top Ld tl (skipn j Bi)) c then Some (Ld, tl, skipn j Bi) else None.
Fixpoint rpInJ (c : sc8) (top : list nat) (Bi : list item8) (j : nat) : option (list nat * tailT * list item8) :=
  let try_t := fold_right (fun tl acc => match rpInAt c top Bi j tl with Some r => Some r | None => acc end) None tails in
  match try_t with
  | Some r => Some r
  | None => match j with O => None | S j' => rpInJ c top Bi j' end
  end.
Definition rpIn (c : sc8) : option (list nat * list nat * tailT * list item8) :=
  match c with
  | (C, _, Kc S1 1 :: Rr) =>
    match splitKrs Rr with
    | Some (Ai, Bi) =>
      let '(LA, _) := kcPre Ai in
      match cellsR LA with
      | S0 :: cs => let '(top, _, _) := decD 64 cs [] in
                    match rpInJ c top Bi (length Bi) with Some (Ld, tl, RI) => Some (top, Ld, tl, RI) | None => None end
      | _ => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma rpInAt_spec c top Bi j tl Ld tl' RI : rpInAt c top Bi j tl = Some (Ld, tl', RI) -> c = tplLM true 0 top Ld tl' RI.
Proof.
  unfold rpInAt. destruct (kcPre (firstn j Bi)) as [Lr X]. destruct (decD 64 (cellsR Lr) []) as [[Ld0 t0] r0].
  destruct (sc8_eqb (tplLM true 0 top Ld0 tl (skipn j Bi)) c) eqn:E; [|discriminate].
  intro H. injection H as <- <- <-. symmetry. exact (sc8_eqb_true _ _ E).
Qed.
Lemma foldT_spec c top Bi j ts Ld tl RI :
  fold_right (fun tl0 acc => match rpInAt c top Bi j tl0 with Some r => Some r | None => acc end) None ts
  = Some (Ld, tl, RI) -> c = tplLM true 0 top Ld tl RI.
Proof.
  induction ts as [|t0 ts IHt]; cbn [fold_right]; [discriminate|].
  destruct (rpInAt c top Bi j t0) as [r|] eqn:Er; [|exact IHt].
  intro H. injection H as ->. exact (rpInAt_spec _ _ _ _ _ _ _ _ Er).
Qed.
Lemma rpInJ_spec c top Bi j Ld tl RI : rpInJ c top Bi j = Some (Ld, tl, RI) -> c = tplLM true 0 top Ld tl RI.
Proof.
  revert Ld tl RI. induction j as [|j IH]; intros Ld tl RI; cbn [rpInJ].
  - destruct (fold_right _ None tails) as [r|] eqn:Ef; [|discriminate].
    intro H. injection H as ->. exact (foldT_spec _ _ _ _ _ _ _ _ Ef).
  - destruct (fold_right _ None tails) as [r|] eqn:Ef; [|apply IH].
    intro H. injection H as ->. exact (foldT_spec _ _ _ _ _ _ _ _ Ef).
Qed.
Lemma rpIn_spec c top Ld tl RI : rpIn c = Some (top, Ld, tl, RI) -> c = tplLM true 0 top Ld tl RI.
Proof.
  unfold rpIn. destruct c as [[q LI] RI0]. destruct q; try discriminate.
  destruct RI0 as [|[b n| | | | | | |] Rr]; try discriminate. destruct b; try discriminate.
  destruct n as [|[p|p|]]; try discriminate.
  destruct (splitKrs Rr) as [[Ai Bi]|]; [|discriminate]. destruct (kcPre Ai) as [LA X].
  destruct (cellsR LA) as [|[] cs]; try discriminate.
  destruct (decD 64 cs []) as [[top0 t0] r0].
  destruct (rpInJ _ top0 Bi (length Bi)) as [[[Ld0 tl0] RI1]|] eqn:E; [|discriminate].
  intro H. injection H as <- <- <- <-. exact (rpInJ_spec _ _ _ _ _ _ _ E).
Qed.
Definition rpOutRaw (c : sc8) : option (N * N * list run * list run * list item8) :=
  match c with
  | (C, [Kc S0 2; Kv S1 0 a d], Kc S1 1 :: Rr) =>
    match splitKrs Rr with
    | Some (Ai, Bi) =>
      let '(LA, XA) := kcPre Ai in
      let '(LB, RO) := kcPre Bi in
      match XA with [] => Some (a, d, LA, LB, RO) | _ => None end
    | None => None
    end
  | _ => None
  end.
Definition rpOut (c : sc8) (top : list nat) : option (N * N * list nat * tailT * list Sym * list item8) :=
  match rpOutRaw c with
  | Some (a, d, LA, LB, RO) =>
    let '(Ld', tl', rc) := decD 64 (cellsR LB) [] in
    if sc8_eqb (C, [Kc S0 2; Kv S1 0 a d], Kc S1 1 :: runsI LA ++ Krs 0 :: runsI LB ++ RO) c &&
       syms_eqb2 (cellsR LA) (S0 :: flat (enc top)) && syms_eqb2 (cellsR LB) (flat (enc Ld') ++ tc tl' ++ rc)
    then Some (a, d, Ld', tl', rc, RO) else None
  | None => None
  end.
Lemma rpOut_spec c top a d Ld' tl' rc RO : rpOut c top = Some (a, d, Ld', tl', rc, RO) ->
  exists LA LB, c = (C, [Kc S0 2; Kv S1 0 a d], Kc S1 1 :: runsI LA ++ Krs 0 :: runsI LB ++ RO) /\
    cellsR LA = S0 :: flat (enc top) /\ cellsR LB = flat (enc Ld') ++ tc tl' ++ rc.
Proof.
  unfold rpOut. destruct (rpOutRaw c) as [[[[[a0 d0] LA] LB] RO0]|]; [|discriminate].
  destruct (decD 64 (cellsR LB) []) as [[Ld0 t0] rc0].
  destruct (sc8_eqb _ c && _ && _) eqn:Ec; [|discriminate].
  intro H. injection H as <- <- <- <- <- <-.
  apply andb_prop in Ec as [Ec E2]. apply andb_prop in Ec as [E0 E1].
  exists LA, LB. split; [symmetry; exact (sc8_eqb_true _ _ E0)|]. split; apply syms_eqb2_eq; assumption.
Qed.
Definition rpOf (x : cls) : option rpd :=
  match rpIn (cT x) with
  | Some (top, Ld, tl, RI) =>
    match rpOut (cO x) top with
    | Some (a, d, Ld', tl', rc, RO) => Some (RP top Ld tl RI a d Ld' tl' rc RO)
    | None => None
    end
  | None => None
  end.
Lemma out_sem e a d LA LB RO top U Ld' tl' rc l r :
  eT e 0 = uToks U -> Forall (fun x => x <= 1) U ->
  cellsR LA = S0 :: flat (enc top) -> cellsR LB = flat (enc Ld') ++ tc tl' ++ rc ->
  sem8 e (C, [Kc S0 2; Kv S1 0 a d], Kc S1 1 :: runsI LA ++ Krs 0 :: runsI LB ++ RO) l r =
  cfgR l (xv e 0 a d) (enc (top ++ U ++ Ld')) (tc tl' *> (rc *> semL8 e RO r)).
Proof.
  intros HT HU HA HB. rewrite cfgR_eq. cbn [sem8].
  assert (EL : semL8 e [Kc S0 2; Kv S1 0 a d] l = base l (xv e 0 a d)) by reflexivity.
  rewrite EL. f_equal.
  change (semL8 e (Kc S1 1 :: ?X) r) with ([S1]^^1 *> semL8 e X r).
  rewrite semL8_runsI, HA. change (semL8 e (Krs 0 :: ?X) r) with (imgS (map N.to_nat (eT e 0)) (semL8 e X r)).
  rewrite semL8_runsI, HB, HT, (uimg U HU). cbn [lpow app Str_app hd tl]. f_equal.
  rewrite !enc_app. unfold flat. rewrite !flat_map_app. cbn [Streams.tl Streams.hd].
  rewrite <- !Str_app_assoc, <- !app_assoc. reflexivity.
Qed.
Theorem contact_T tab x p : tabOK tab = true -> In x tab -> rpOf x = Some p ->
  forall e l r U, wf8 (cB x) e -> eT e 0 = uToks U -> Forall (fun d => d <= 1) U ->
  exists t, N.to_nat (cK x) <= t /\
    cfgR l (N.to_nat (ex e 0)) (enc (pTop p ++ U ++ pLd p)) (tc (pTl p) *> semL8 e (pRI p) r) -[tm]->> t /
    cfgR l (xv e 0 (pA p) (pDd p)) (enc (pTop p ++ U ++ pLd' p)) (tc (pTl' p) *> (pRc p *> semL8 e (pRO p) r)) /\
    forall i ci, i <= t ->
      cfgR l (N.to_nat (ex e 0)) (enc (pTop p ++ U ++ pLd p)) (tc (pTl p) *> semL8 e (pRI p) r) -[tm]->> i / ci -> ~ Dpat ci.
Proof.
  intros Ht Hin Hp e l r U Hw HT HU. unfold rpOf in Hp.
  destruct (rpIn (cT x)) as [[[[top Ld] tl] RI]|] eqn:Ei; [|discriminate].
  destruct (rpOut (cO x) top) as [[[[[[a d] Ld'] tl'] rc] RO]|] eqn:Eo; [|discriminate].
  injection Hp as <-. cbn [pTop pLd pTl pRI pA pDd pLd' pTl' pRc pRO].
  apply rpIn_spec in Ei. destruct (rpOut_spec _ _ _ _ _ _ _ _ Eo) as (LA & LB & EO & HA & HB).
  destruct (tab_sound tab x Ht Hin e l r Hw) as (t & Hk & Hr & HD).
  rewrite Ei in Hr, HD.
  change (tplLM true 0 top Ld tl RI) with (tplLM true (ex e 0) top Ld tl RI) in Hr, HD.
  rewrite (tplLM_sem e true (ex e 0) top U Ld tl RI l r eq_refl HT HU) in Hr, HD.
  rewrite EO, (out_sem e a d LA LB RO top U Ld' tl' rc l r HT HU HA HB) in Hr.
  exists t. split; [exact Hk|]. split; [exact Hr|]. exact HD.
Qed.
