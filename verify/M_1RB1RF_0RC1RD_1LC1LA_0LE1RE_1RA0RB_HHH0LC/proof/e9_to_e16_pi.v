(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d25_to_s5_absorb e0_to_e0_fastphi r2_to_r6_sym r_to_t_count.
From L3 Require lin3r8_sym.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3r13_psi.
Import lin3b1_jump.
Definition psi (F : fam) (s : N) : Z := (3 * Z.of_N s - Z.of_nat (cellsFN F s))%Z.
End lin3r13_psi.

Module lin3r8_abs.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3r6_sym lin3r8_sym List Arith Lia NArith Bool
 ListNotations.
Definition uToks (U : list nat) : list N := rev (map (fun d => N.of_nat d + 2)%N U).
Lemma uimg U : Forall (fun d => d <= 1) U -> forall X,
  imgS (map N.to_nat (uToks U)) X = flat (enc U) *> X.
Proof.
  induction U as [|d U IH]; intros HF X; [reflexivity|].
  inversion HF as [|x y Hd HF']; subst. unfold uToks. cbn [map rev]. rewrite map_app, imgS_app.
  fold (uToks U). rewrite IH by exact HF'. cbn [map imgS enc].
  replace (N.to_nat (N.of_nat d + 2)) with (d + 2) by lia.
  unfold flat. rewrite flat_map_app, Str_app_assoc.
  destruct d as [|[|d]]; [reflexivity|reflexivity|lia].
Qed.
Definition runsI (L : list run) : list item8 := map (fun p => Kc (fst p) (snd p)) L.
Lemma runsI_sem e L I far : semL8 e (runsI L ++ I) far = den L (semL8 e I far).
Proof. induction L as [|[b n] L IH]; [reflexivity|]. cbn [runsI map app semL8 fold_right semI8 den fst snd].
  fold (runsI L). fold (semL8 e (runsI L ++ I) far). rewrite IH. reflexivity. Qed.
Definition cntI (cs : bool) (n : N) : item8 := if cs then Kv S1 0 0 0 else Kc S1 n.
Definition tplLM (cs : bool) (n : N) (top Ld : list nat) (T : tailT) (RI' : list item8) : sc8 :=
  (C, [Kc S0 2; cntI cs n],
   Kc S1 1 :: runsI (rle_cells (S0 :: flat (enc top))) ++ Krs 0 :: runsI (rle_cells (flat (enc Ld) ++ tc T)) ++ RI').
Lemma tplLM_sem e cs n top U Ld T RI' l r :
  ex e 0 = n -> eT e 0 = uToks U -> Forall (fun d => d <= 1) U ->
  sem8 e (tplLM cs n top Ld T RI') l r = cfgR l (N.to_nat n) (enc (top ++ U ++ Ld)) (tc T *> semL8 e RI' r).
Proof.
  intros Hx HT HU. unfold tplLM. rewrite cfgR_eq. cbn [sem8].
  assert (EL : semL8 e [Kc S0 2; cntI cs n] l = base l (N.to_nat n)).
  { unfold base. destruct cs; cbn [cntI semL8 fold_right semI8]; unfold xv; [rewrite Hx; f_equal; f_equal; f_equal; lia|reflexivity]. }
  rewrite EL. f_equal.
  change (semL8 e (Kc S1 1 :: ?X) r) with ([S1]^^1 *> semL8 e X r).
  rewrite runsI_sem, rle_cells_den. change (semL8 e (Krs 0 :: ?X) r) with (imgS (map N.to_nat (eT e 0)) (semL8 e X r)).
  rewrite runsI_sem, rle_cells_den, HT, (uimg U HU). cbn [lpow app Str_app hd tl]. f_equal.
  rewrite !enc_app. unfold flat. rewrite !flat_map_app. cbn [Streams.tl Streams.hd]. rewrite <- !Str_app_assoc, <- !app_assoc. reflexivity.
Qed.
End lin3r8_abs.

Module lin3r8_cont.
Import lin3r8_sym.
Definition item8_eqb (x y : item8) : bool :=
  match x, y with
  | Kc b n, Kc b' n' => sym_eqb b b' && N.eqb n n'
  | Kv b v a d, Kv b' v' a' d' => sym_eqb b b' && Nat.eqb v v' && N.eqb a a' && N.eqb d d'
  | Kt v, Kt v' => Nat.eqb v v'
  | Ks v, Ks v' => Nat.eqb v v'
  | Krt v d, Krt v' d' => Nat.eqb v v' && N.eqb d d'
  | Krs v, Krs v' => Nat.eqb v v'
  | Kd v a d, Kd v' a' d' => Nat.eqb v v' && N.eqb a a' && N.eqb d d'
  | Kdl v a d, Kdl v' a' d' => Nat.eqb v v' && N.eqb a a' && N.eqb d d'
  | _, _ => false
  end.
End lin3r8_cont.

Module lin3r8_tab.
Import lin3r_rules lin3b2_rle lin3r2_halt lin3r8_sym lin3r8_cont.
Lemma item8_eqb_true x y : item8_eqb x y = true -> x = y.
Proof.
  destruct x, y; cbn [item8_eqb]; try discriminate; intro H;
    repeat match goal with
           | H : _ && _ = true |- _ => apply andb_prop in H as [? ?]
           | H : sym_eqb _ _ = true |- _ => apply sym_eqb_true in H
           | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
           | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
           end; subst; reflexivity.
Qed.
Fixpoint items8_eqb (I J : list item8) : bool :=
  match I, J with
  | [], [] => true
  | x :: I', y :: J' => item8_eqb x y && items8_eqb I' J'
  | _, _ => false
  end.
Lemma items8_eqb_true I : forall J, items8_eqb I J = true -> I = J.
Proof.
  induction I as [|x I IH]; intros [|y J] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. rewrite (item8_eqb_true _ _ H1), (IH _ H2). reflexivity.
Qed.
Definition sc8_eqb (c d : sc8) : bool :=
  let '(q, L1, R1) := c in let '(q', L2, R2) := d in q_eqb q q' && items8_eqb L1 L2 && items8_eqb R1 R2.
Lemma sc8_eqb_true c d : sc8_eqb c d = true -> c = d.
Proof.
  destruct c as [[q L1] R1], d as [[q' L2] R2]. cbn [sc8_eqb]. intro H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  rewrite (q_eqb_true _ _ H1), (items8_eqb_true _ _ H2), (items8_eqb_true _ _ H3). reflexivity.
Qed.
Record cls := mkC { cW : nat; cW2 : nat; cN : nat; cT : sc8; cB : bnds8; cP : list phase8; cO : sc8; cK : N; cS : nat }.
Definition clsOK (x : cls) : bool :=
  match exec8_4 (cB x) (cP x) (cT x) with
  | Some (o, k) => sc8_eqb o (cO x) && N.eqb k (cK x)
  | None => false
  end.
Definition tabOK (tab : list cls) : bool := forallb clsOK tab.
Lemma clsOK_run x : clsOK x = true -> exec8_4 (cB x) (cP x) (cT x) = Some (cO x, cK x).
Proof.
  unfold clsOK. destruct (exec8_4 (cB x) (cP x) (cT x)) as [[o k]|]; [|discriminate].
  intro H. apply andb_prop in H as [H1 H2]. rewrite (sc8_eqb_true _ _ H1), (proj1 (N.eqb_eq _ _) H2). reflexivity.
Qed.
Theorem tab_sound tab x : tabOK tab = true -> In x tab -> forall e l r, wf8 (cB x) e ->
  exists t, (N.to_nat (cK x) <= t) /\ sem8 e (cT x) l r -[tm]->> t / sem8 e (cO x) l r /\
    forall i ci, i <= t -> sem8 e (cT x) l r -[tm]->> i / ci -> ~ Dpat ci.
Proof.
  intros Ht Hin e l r Hw. unfold tabOK in Ht. rewrite forallb_forall in Ht.
  exact (exec8_4_sound _ _ _ _ _ _ l r Hw (clsOK_run x (Ht x Hin))).
Qed.
End lin3r8_tab.

Module lin3r15_cont.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3r2_halt lin3r6_sym lin3r8_sym lin3r8_abs
 lin3r8_tab List Arith Lia NArith ZArith Bool ListNotations.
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
       sym_list_eqb (cellsR LA) (S0 :: flat (enc top)) && sym_list_eqb (cellsR LB) (flat (enc Ld') ++ tc tl' ++ rc)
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
  exists LA, LB. split; [symmetry; exact (sc8_eqb_true _ _ E0)|]. split; apply sym_list_eqb_eq; assumption.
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
End lin3r15_cont.

Module lin3r16_win.
Import lin3r_rules lin3t_round lin3k_phi lin3r2_halt lin3r6_sym lin3r8_sym lin3r8_abs lin3r8_tab lin3r15_cont.
Definition RowLaw (x : cls) (p : rpd) : Prop :=
  forall e l r U, wf8 (cB x) e -> eT e 0 = uToks U -> Forall (fun d => d <= 1) U ->
  exists t, N.to_nat (cK x) <= t /\
    cfgR l (N.to_nat (ex e 0)) (enc (pTop p ++ U ++ pLd p)) (tc (pTl p) *> semL8 e (pRI p) r) -[tm]->> t /
    cfgR l (xv e 0 (pA p) (pDd p)) (enc (pTop p ++ U ++ pLd' p)) (tc (pTl' p) *> (pRc p *> semL8 e (pRO p) r)) /\
    forall i ci, i <= t ->
      cfgR l (N.to_nat (ex e 0)) (enc (pTop p ++ U ++ pLd p)) (tc (pTl p) *> semL8 e (pRI p) r) -[tm]->> i / ci -> ~ Dpat ci.
Theorem rowLaw tab x p : tabOK tab = true -> In x tab -> rpOf x = Some p -> RowLaw x p.
Proof. intros Ht Hin Hp e l r U. exact (lin3r15_cont.contact_T tab x p Ht Hin Hp e l r U). Qed.
(** the run of a class whose only bounds are 65 on the register and 4096 on the gap *)
Theorem class_run tab x p (k a j : N) l (c g : N) U r I : tabOK tab = true -> In x tab -> rpOf x = Some p ->
  cB x = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat] -> pA p = (pDd p + k)%N -> pRc p = [] -> pRO p = [Kv S0 1 a (a + j)] ->
  (65 <= c)%N -> (4096 <= g)%N -> Forall (fun d => d <= 1) U ->
  semL8 (mkEnv (fun v => match v with O => c | _ => g end) (fun _ => []) (fun _ => uToks U)) (pRI p) r = I ->
  cfgR l (N.to_nat c) (enc (pTop p ++ U ++ pLd p)) (tc (pTl p) *> I) -[tm]->*
  cfgR l (N.to_nat (c + k)) (enc (pTop p ++ U ++ pLd' p)) (tc (pTl' p) *> [S0]^^(N.to_nat (g - j)) *> r).
Proof.
  intros Ht Hin Hp B A C O Hc Hg HU <-. set (e := mkEnv _ _ _).
  assert (T : Forall (fun t => t = 2%N \/ t = 3%N) (uToks U)).
  { unfold uToks. apply Forall_rev, Forall_map. eapply Forall_impl; [|exact HU]. intros d Hd. cbv beta in Hd. destruct d as [|[|d]]; [left|right|lia]; reflexivity. }
  assert (Hw : wf8 (cB x) e).
  { rewrite B. split; [split; [|split]|].
    - cbn [bx]. repeat constructor; cbn; lia.
    - constructor.
    - cbn [bt ct cu app]. constructor; [|constructor]. cbn [eT e]. eapply Forall_impl; [|exact T]. intros t [->| ->]; lia.
    - cbn [cu]. constructor; [|constructor]. exact T. }
  destruct (rowLaw tab x p Ht Hin Hp e l r U Hw eq_refl HU) as (t & _ & R & _). apply multistep_evstep_iff. exists t.
  rewrite A, C, O in R. cbn [semL8 fold_right semI8] in R. unfold xv in R. cbn [ex e] in R.
  replace (c + (pDd p + k) - pDd p)%N with (c + k)%N in R by lia. replace (g + a - (a + j))%N with (g - j)%N in R by lia. exact R.
Qed.
End lin3r16_win.

Module lin3r19_jump.
Import lin3b1_jump lin3r13_psi.
Lemma cells_round_le F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N ->
  (N.of_nat (cellsFN F s) <= 3 * k + N.of_nat (cellsFN F (s - k)))%N.
Proof.
  intros HF Hs Hk.
  rewrite <- (N2Nat.id s), <- (N2Nat.id k) in *. rewrite <- Nat2N.inj_sub, !cellsFN_eq.
  rewrite maxSN_eq in Hs.
  pose proof (usedF_eq F (N.to_nat s) (N.to_nat k) HF ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem psi_mono F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N -> (psi F (s - k) <= psi F s)%Z.
Proof.
  intros HF Hs Hk. pose proof (cells_round_le F s k HF Hs Hk) as H. unfold psi.
  rewrite N2Z.inj_sub by exact Hk. apply N2Z.inj_le in H. rewrite N2Z.inj_add, N2Z.inj_mul, nat_N_Z in H.
  rewrite nat_N_Z in H. lia.
Qed.
Theorem used_psi F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N ->
  Z.of_N (usedFN F s k) = (psi F s - psi F (s - k))%Z.
Proof.
  intros HF Hs Hk. pose proof (cells_round_le F s k HF Hs Hk) as H. unfold usedFN, psi.
  rewrite N2Z.inj_sub by exact H. rewrite N2Z.inj_add, N2Z.inj_mul, !nat_N_Z, N2Z.inj_sub by exact Hk. lia.
Qed.
End lin3r19_jump.

Module lin3r20_round.
Import lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3s7_cells.
Local Open Scope N_scope.
Definition gB (P : nat) (rho : N) : N := cellsW (blkN P rho).
Section Ranges.
Variable P : nat.
Let l := LpN P.
Lemma blkS_0 : blkN (S P) 0 = pDp :: blkN P (LpN P - 1).
Proof. reflexivity. Qed.
Lemma blkS_D rho : 1 <= rho <= LpN P -> blkN (S P) rho = pD :: blkN P (rho - 1).
Proof.
  intro H. cbn [blkN]. destruct (N.eqb_spec rho 0); [lia|]. destruct (N.leb_spec rho (LpN P)); [reflexivity|lia].
Qed.
Lemma blkS_C rho : LpN P + 1 <= rho <= 2 * LpN P -> blkN (S P) rho = pC :: blkN P (rho - LpN P - 1).
Proof.
  intro H. cbn [blkN]. destruct (N.eqb_spec rho 0); [lia|]. destruct (N.leb_spec rho (LpN P)); [lia|].
  destruct (N.leb_spec rho (2 * LpN P)); [reflexivity|lia].
Qed.
Lemma blkS_Bp : blkN (S P) (2 * LpN P + 1) = pBp :: blkN P (LpN P - 1).
Proof.
  pose proof (LpN_pos P). cbn [blkN]. destruct (N.eqb_spec (2 * LpN P + 1) 0); [lia|].
  destruct (N.leb_spec (2 * LpN P + 1) (LpN P)); [lia|]. destruct (N.leb_spec (2 * LpN P + 1) (2 * LpN P)); [lia|].
  destruct (N.eqb_spec (2 * LpN P + 1) (2 * LpN P + 1)); [reflexivity|lia].
Qed.
Lemma blkS_B rho : 2 * LpN P + 2 <= rho <= 3 * LpN P + 1 -> blkN (S P) rho = pB :: blkN P (rho - 2 * LpN P - 2).
Proof.
  intro H. pose proof (LpN_pos P). cbn [blkN]. destruct (N.eqb_spec rho 0); [lia|].
  destruct (N.leb_spec rho (LpN P)); [lia|]. destruct (N.leb_spec rho (2 * LpN P)); [lia|].
  destruct (N.eqb_spec rho (2 * LpN P + 1)); [lia|]. destruct (N.leb_spec rho (3 * LpN P + 1)); [reflexivity|lia].
Qed.
Lemma blkS_A rho : 3 * LpN P + 2 <= rho -> blkN (S P) rho = pA :: blkN P (rho - 3 * LpN P - 2).
Proof.
  intro H. pose proof (LpN_pos P). cbn [blkN]. destruct (N.eqb_spec rho 0); [lia|].
  destruct (N.leb_spec rho (LpN P)); [lia|]. destruct (N.leb_spec rho (2 * LpN P)); [lia|].
  destruct (N.eqb_spec rho (2 * LpN P + 1)); [lia|]. destruct (N.leb_spec rho (3 * LpN P + 1)); [lia|reflexivity].
Qed.
End Ranges.
Lemma dsum_app A B : dsum (A ++ B) = (dsum A + dsum B)%nat.
Proof. induction A as [|d A IH]; cbn [app dsum]; lia. Qed.
Lemma dsum_dg w : N.of_nat (dsum (dg w)) = cellsW w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [dg cellsW]. rewrite dsum_app, Nat2N.inj_add, IH.
  destruct x; cbn; lia.
Qed.
Lemma len_dg w : length (dg w) = (2 * length w)%nat.
Proof. induction w as [|x w IH]; [reflexivity|]. cbn [dg length]. rewrite length_app, IH. destruct x; cbn; lia. Qed.
Definition levF (F : fam) : nat := match F with FE P _ | FO P _ | FVE P | FVO P => P end.
Definition baseF (F : fam) : N :=
  match F with
  | FE P T => 8 + 6 * N.of_nat P + N.of_nat (tlen T)
  | FO P T => 11 + 6 * N.of_nat P + N.of_nat (tlen T)
  | FVE P => 4 + 6 * N.of_nat P
  | FVO P => 7 + 6 * N.of_nat P
  end.
Definition isOdd (F : fam) : bool := match F with FO _ _ | FVO _ => true | _ => false end.
Definition hdF (F : fam) (s : N) : N :=
  if isOdd F then (if s =? 0 then 2 else if s <=? LpN (levF F) then 1 else 0) else 0.
Definition rrF (F : fam) (s : N) : N :=
  if isOdd F then (if s =? 0 then LpN (levF F) - 1 else if s <=? LpN (levF F) then s - 1 else s - LpN (levF F) - 1)
  else s.
Lemma tlen_tailOf x : (phi_ x + tlen (tailOf (plo x)))%nat = (N.to_nat (ccl x) + 2)%nat.
Proof. destruct x; reflexivity. Qed.
Lemma vbody_cells H w : w <> [] ->
  N.of_nat (rl (enc (vbody H w)) + tlen (vtail w)) =
  4 + N.of_nat (dsum H) + 3 * N.of_nat (length H) + 6 * N.of_nat (length w) + cellsW w.
Proof.
  intro Hw. destruct (exists_last Hw) as [u [x Ex]]. subst w.
  unfold vbody, vtail. rewrite removelast_last, last_last, rl_enc.
  cbn [dsum length]. rewrite !dsum_app, !length_app, len_dg. cbn [dsum length].
  rewrite cellsW_app. cbn [cellsW length].
  pose proof (dsum_dg u) as E. pose proof (tlen_tailOf x) as E2.
  lia.
Qed.
Lemma blk_ne P rho : (1 <= P)%nat -> blkN P rho <> [].
Proof. intros HP E. pose proof (blkN_length P rho) as L. rewrite E in L. cbn in L. lia. Qed.
Theorem cells_fam F s : famOK F -> s <= maxSN F ->
  N.of_nat (cellsFN F s) = baseF F + hdF F s + gB (levF F) (rrF F s).
Proof.
  intros HF Hs. unfold cellsFN, gB. destruct F as [P T|P T|P|P]; cbn [phiFN fst snd baseF hdF rrF isOdd levF].
  - unfold phiEN. rewrite blkFast_eq, rl_enc. cbn [dsum length]. rewrite dsum_app, length_app, len_dg, blkN_length.
    cbn [dsum length]. rewrite !Nat2N.inj_add, !Nat2N.inj_mul, dsum_dg. lia.
  - unfold phiON. rewrite !blkFast_eq.
    destruct (N.eqb_spec s 0); [|destruct (N.leb_spec s (LpN P))];
      rewrite rl_enc; cbn [dsum length]; rewrite dsum_app, length_app, len_dg, blkN_length;
      cbn [dsum length]; rewrite !Nat2N.inj_add, !Nat2N.inj_mul, dsum_dg; lia.
  - cbn [famOK] in HF. unfold phiVEN. cbn [fst snd]. rewrite blkFast_eq.
    rewrite (vbody_cells [] _ (blk_ne P s HF)), blkN_length. cbn [dsum length]. lia.
  - cbn [famOK] in HF. unfold phiVON, phiVO_hwN. rewrite !blkFast_eq.
    destruct (N.eqb_spec s 0); [|destruct (N.leb_spec s (LpN P))]; cbn [fst snd];
      rewrite vbody_cells by exact (blk_ne P _ HF); rewrite blkN_length; cbn [dsum length]; lia.
Qed.
Definition offF (F : fam) (s : N) : Z := (Z.of_N s - Z.of_N (rrF F s))%Z.
Theorem psi_fam_T F s : famOK F -> s <= maxSN F -> rrF F s < LpN (levF F) -> fzl (blkN (levF F) (rrF F s)) = true ->
  psi F s = (Z.of_N (Tv (blkN (levF F) (rrF F s))) - 4 * Z.of_N (nfrz (blkN (levF F) (rrF F s)))
             + 3 * offF F s - Z.of_N (baseF F) - Z.of_N (hdF F s) + 2 * Z.of_nat (levF F))%Z.
Proof.
  intros HF Hs Hr Hf. unfold psi, offF. rewrite <- nat_N_Z, cells_fam by assumption. unfold gB.
  destruct (blk_okW _ _ Hr Hf) as [_ Hv].
  pose proof (T_rel (blkN (levF F) (rrF F s))) as ET. rewrite Hv in ET.
  pose proof (cellsW_sD (blkN (levF F) (rrF F s))) as EC. rewrite blkN_length in EC.
  apply (f_equal Z.of_N) in ET. apply (f_equal Z.of_N) in EC.
  rewrite !N2Z.inj_add, !N2Z.inj_mul in ET, EC. rewrite nat_N_Z in EC. rewrite !N2Z.inj_add. lia.
Qed.
Fixpoint lastP (w : list ps) : ps := match w with [] => pBp | [x] => x | _ :: v => lastP v end.
Lemma lastP_cons x v : v <> [] -> lastP (x :: v) = lastP v.
Proof. destruct v; [congruence|reflexivity]. Qed.
Lemma fzl_tail x v : v <> [] -> fzl (x :: v) = true -> nfz x = true /\ fzl v = true.
Proof. destruct v; [congruence|]. cbn [fzl]. intros _ H. apply andb_prop in H. exact H. Qed.
Definition notBp (x : ps) : bool := match x with pBp => false | _ => true end.
Definition c4b (P : nat) (rho : N) : bool :=
  implb (fzl (blkN P rho) && notBp (lastP (blkN P rho))) (N.eqb (gB P (rho - 1) + 3) (gB P rho + 4)).
Lemma c4b_ok P : forallb (fun i => c4b P (N.of_nat i)) (seq 1 (N.to_nat (LpN P) - 1)) = true ->
  forall rho, 1 <= rho < LpN P -> fzl (blkN P rho) = true -> lastP (blkN P rho) <> pBp ->
  gB P (rho - 1) + 3 = gB P rho + 4.
Proof.
  intros H rho Hr Hf Hl. rewrite forallb_forall in H.
  assert (Hi : In (N.to_nat rho) (seq 1 (N.to_nat (LpN P) - 1))) by (apply in_seq; lia).
  specialize (H _ Hi). rewrite N2Nat.id in H. unfold c4b in H. rewrite Hf in H.
  destruct (lastP (blkN P rho)) eqn:E; try (cbn in H; apply N.eqb_eq in H; exact H). congruence.
Qed.
Lemma c4b_1 : forallb (fun i => c4b 1 (N.of_nat i)) (seq 1 (N.to_nat (LpN 1) - 1)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma c4b_2 : forallb (fun i => c4b 2 (N.of_nat i)) (seq 1 (N.to_nat (LpN 2) - 1)) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem cost4_fzl P : forall rho, 1 <= rho < LpN P -> fzl (blkN P rho) = true -> lastP (blkN P rho) <> pBp ->
  gB P (rho - 1) + 3 = gB P rho + 4.
Proof.
  induction P as [|P IH]; intros rho H Hf Hl; [cbn [LpN] in H; lia|].
  destruct P as [|[|P'']]; [exact (c4b_ok 1 c4b_1 rho H Hf Hl)|exact (c4b_ok 2 c4b_2 rho H Hf Hl)|].
  unfold gB in *. set (P := S (S P'')) in *.
  rewrite LpN_S in H.
  assert (Hne : forall r, blkN P r <> []) by (intro r; apply blk_ne; unfold P; lia).
  assert (Z0 : fzl (blkN P 0) = false).
  { unfold P. rewrite blkS_0. pose proof (blk_ne (S P'') (LpN (S P'') - 1) ltac:(lia)) as Ne.
    destruct (blkN (S P'') (LpN (S P'') - 1)); [congruence|reflexivity]. }
  assert (Ztop : forall x r, fzl (x :: blkN P r) = true -> nfz x = true /\ fzl (blkN P r) = true)
    by (intros x r; apply fzl_tail; apply Hne).
  destruct (N.eq_dec rho 1) as [->|H1].
  { rewrite (blkS_D P 1) in Hf by lia. replace (1 - 1) with 0 in Hf by lia. apply Ztop in Hf as [_ Hf]. congruence. }
  destruct (N.le_gt_cases rho (LpN P)) as [H2|H2].
  { rewrite (blkS_D P rho) in Hf, Hl |- * by lia. rewrite (blkS_D P (rho - 1)) by lia. apply Ztop in Hf as [_ Hf]. rewrite lastP_cons in Hl by apply Hne.
    cbn [cellsW ccl]. pose proof (IH (rho - 1) ltac:(lia) Hf Hl) as E. lia. }
  destruct (N.eq_dec rho ((LpN P) + 1)) as [->|H3].
  { rewrite (blkS_C P ((LpN P) + 1)) in Hf by lia. replace ((LpN P) + 1 - (LpN P) - 1) with 0 in Hf by lia. apply Ztop in Hf as [_ Hf]. congruence. }
  destruct (N.le_gt_cases rho (2 * (LpN P))) as [H4|H4].
  { rewrite (blkS_C P rho) in Hf, Hl |- * by lia. rewrite (blkS_C P (rho - 1)) by lia. apply Ztop in Hf as [_ Hf]. rewrite lastP_cons in Hl by apply Hne.
    cbn [cellsW ccl]. pose proof (IH (rho - (LpN P) - 1) ltac:(lia) Hf Hl) as E.
    replace (rho - (LpN P) - 1 - 1) with (rho - 1 - (LpN P) - 1) in E by lia; lia. }
  destruct (N.eq_dec rho (2 * (LpN P) + 1)) as [->|H5'].
  { rewrite blkS_Bp in Hf. apply Ztop in Hf as [Hn _]. discriminate. }
  destruct (N.eq_dec rho (2 * (LpN P) + 2)) as [->|H6].
  { rewrite (blkS_B P (2 * (LpN P) + 2)) in Hf by lia. replace (2 * (LpN P) + 2 - 2 * (LpN P) - 2) with 0 in Hf by lia. apply Ztop in Hf as [_ Hf]. congruence. }
  destruct (N.le_gt_cases rho (3 * (LpN P) + 1)) as [H7|H7].
  { rewrite (blkS_B P rho) in Hf, Hl |- * by lia. rewrite (blkS_B P (rho - 1)) by lia. apply Ztop in Hf as [_ Hf]. rewrite lastP_cons in Hl by apply Hne.
    cbn [cellsW ccl]. pose proof (IH (rho - 2 * (LpN P) - 2) ltac:(lia) Hf Hl) as E.
    replace (rho - 2 * (LpN P) - 2 - 1) with (rho - 1 - 2 * (LpN P) - 2) in E by lia; lia. }
  destruct (N.eq_dec rho (3 * (LpN P) + 2)) as [->|H8].
  { rewrite (blkS_A P (3 * (LpN P) + 2)) in Hf by lia. replace (3 * (LpN P) + 2 - 3 * (LpN P) - 2) with 0 in Hf by lia. apply Ztop in Hf as [_ Hf]. congruence. }
  { rewrite (blkS_A P rho) in Hf, Hl |- * by lia. rewrite (blkS_A P (rho - 1)) by lia. apply Ztop in Hf as [_ Hf]. rewrite lastP_cons in Hl by apply Hne.
    cbn [cellsW ccl]. pose proof (IH (rho - 3 * (LpN P) - 2) ltac:(lia) Hf Hl) as E.
    replace (rho - 3 * (LpN P) - 2 - 1) with (rho - 1 - 3 * (LpN P) - 2) in E by lia; lia. }
Qed.
End lin3r20_round.

Module lin3r20_jumpc.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3s7_cells lin3r20_round.
Local Open Scope N_scope.
Lemma tdg_pairOf d : d < 4 -> tdg (pairOf d) = d.
Proof. intro H. unfold pairOf. destruct (N.eqb_spec d 0); [subst; reflexivity|].
  destruct (N.eqb_spec d 1); [subst; reflexivity|]. destruct (N.eqb_spec d 2); [subst; reflexivity|].
  cbn. lia. Qed.
Lemma lowW_length T h : length (lowW T h) = h.
Proof. induction h as [|h IH]; [reflexivity|]. cbn [lowW length]. rewrite IH. reflexivity. Qed.
Lemma pow4_pos h : 4 ^ h <> 0.
Proof. apply N.pow_nonzero. lia. Qed.
Theorem Tv_lowW T h : Tv (lowW T h) + T mod 4 = T mod 4 ^ N.of_nat (S h).
Proof.
  induction h as [|h IH].
  - cbn [lowW Tv]. rewrite N.add_0_l. cbn. reflexivity.
  - cbn [lowW Tv]. rewrite lowW_length.
    rewrite tdg_pairOf by (apply N.mod_lt; lia).
    rewrite <- N.add_assoc, IH.
    rewrite (pow4_S (S h)).
    rewrite (N.mul_comm 4 (4 ^ N.of_nat (S h))), N.Div0.mod_mul_r. lia.
Qed.
Lemma NF_lowW T h : NF (lowW T h).
Proof.
  induction h as [|h IH]; [constructor|]. cbn [lowW]. constructor; [|exact IH].
  unfold pairOf. repeat match goal with |- context [N.eqb ?a ?b] => destruct (N.eqb a b) end; reflexivity.
Qed.
Lemma mod_mul_div a b c : b <> 0 -> c <> 0 -> (a mod (b * c)) / b mod c = (a / b) mod c.
Proof.
  intros Hb Hc. rewrite N.Div0.mod_mul_r. rewrite (N.mul_comm b), N.div_add by exact Hb.
  rewrite N.div_small by (apply N.mod_lt; exact Hb). rewrite N.add_0_l, N.Div0.mod_mod. reflexivity.
Qed.
Lemma mod_mul_mod a b c : b <> 0 -> c <> 0 -> (a mod (b * c)) mod b = a mod b.
Proof.
  intros Hb Hc. rewrite N.Div0.mod_mul_r. rewrite (N.mul_comm b), N.Div0.mod_add, N.Div0.mod_mod. reflexivity.
Qed.
Lemma lowW_mod T h : lowW T h = lowW (T mod 4 ^ N.of_nat (S h)) h.
Proof.
  revert T. induction h as [|h IH]; intro T; [reflexivity|]. cbn [lowW]. f_equal.
  - f_equal. rewrite (pow4_S (S h)), (N.mul_comm 4 (4 ^ N.of_nat (S h))).
    rewrite mod_mul_div by (try apply pow4_pos; lia). reflexivity.
  - rewrite (IH (T mod 4 ^ N.of_nat (S (S h)))), (IH T). f_equal.
    rewrite (pow4_S (S h)), (N.mul_comm 4 (4 ^ N.of_nat (S h))).
    rewrite mod_mul_mod by (try apply pow4_pos; lia). reflexivity.
Qed.
Theorem window_res h (T1 T2 G1 G2 c1 c2 : Z) :
  (T1 mod 4 ^ Z.of_nat (S h) = T2 mod 4 ^ Z.of_nat (S h))%Z ->
  (G1 mod 4 ^ Z.of_nat (S h) = G2 mod 4 ^ Z.of_nat (S h))%Z ->
  (c1 mod 4 ^ Z.of_nat (S h) = c2 mod 4 ^ Z.of_nat (S h))%Z ->
  ((T1 - 4 * (G1 / 4) + c1) mod 4 ^ Z.of_nat (S h) = (T2 - 4 * (G2 / 4) + c2) mod 4 ^ Z.of_nat (S h))%Z.
Proof.
  intros ET EG Ec. remember (4 ^ Z.of_nat (S h))%Z as m eqn:Em.
  assert (Hq : (m = 4 ^ Z.of_nat h * 4)%Z) by (rewrite Em, Nat2Z.inj_succ, Z.pow_succ_r by apply Nat2Z.is_nonneg; ring).
  assert (Hp : (0 < 4 ^ Z.of_nat h)%Z) by (apply Z.pow_pos_nonneg; [reflexivity|apply Nat2Z.is_nonneg]).
  clear Em. generalize dependent (4 ^ Z.of_nat h)%Z. intros q Hq Hp.
  assert (Hm : (0 < m)%Z) by (rewrite Hq; apply Z.mul_pos_pos; [exact Hp|reflexivity]).
  assert (Hm0 : (m <> 0)%Z) by (intro Q; rewrite Q in Hm; discriminate).
  assert (E4 : (G1 mod 4 = G2 mod 4)%Z).
  { assert (M : forall a, ((a mod m) mod 4 = a mod 4)%Z).
    { intro a. rewrite Hq, (Z.mul_comm q 4), Z.rem_mul_r by (discriminate || exact Hp).
      rewrite (Z.mul_comm 4), Z.mod_add by discriminate. apply Z.mod_mod. discriminate. }
    rewrite <- (M G1), <- (M G2), EG. reflexivity. }
  pose proof (Z.div_mod G1 4 ltac:(discriminate)) as D1. pose proof (Z.div_mod G2 4 ltac:(discriminate)) as D2.
  pose proof (Z.div_mod T1 m Hm0) as A1. pose proof (Z.div_mod T2 m Hm0) as A2.
  pose proof (Z.div_mod G1 m Hm0) as B1. pose proof (Z.div_mod G2 m Hm0) as B2.
  pose proof (Z.div_mod c1 m Hm0) as C1. pose proof (Z.div_mod c2 m Hm0) as C2.
  assert (E : (T1 - 4 * (G1 / 4) + c1 = (T2 - 4 * (G2 / 4) + c2) + (T1 / m - T2 / m - G1 / m + G2 / m + c1 / m - c2 / m) * m)%Z).
  { rewrite ET, EG, Ec, E4 in *. clear ET EG Ec E4 Hq Hp Hm Hm0.
    generalize dependent (T1 / m)%Z. generalize dependent (T2 / m)%Z. generalize dependent (G1 / m)%Z.
    generalize dependent (G2 / m)%Z. generalize dependent (c1 / m)%Z. generalize dependent (c2 / m)%Z.
    generalize dependent (G1 / 4)%Z. generalize dependent (G2 / 4)%Z.
    generalize dependent (T2 mod m)%Z. generalize dependent (G2 mod m)%Z. generalize dependent (c2 mod m)%Z.
    generalize dependent (G2 mod 4)%Z.
    intros. lia. }
  rewrite E, Z.mod_add by exact Hm0. reflexivity.
Qed.
Lemma lastP_app u x : lastP (u ++ [x]) = x.
Proof. induction u as [|z u IH]; [reflexivity|]. cbn [app]. rewrite lastP_cons; [exact IH|]. destruct u; discriminate. Qed.
Lemma last_split w : w <> [] -> w = removelast w ++ [lastP w].
Proof.
  intro H. destruct (exists_last H) as [u [x ->]]. rewrite removelast_last, lastP_app. reflexivity.
Qed.
Definition isDb (x : ps) : bool := match x with pD => true | _ => false end.
Fixpoint okS (w : list ps) : option (N * N) :=
  match w with
  | [] => Some (1, 0)
  | x :: v =>
    match okS v with
    | None => None
    | Some (l, sl) =>
      match x with
      | pDp => match v with [] => Some (4 * l + 1, sl + 3 * l + 1) | _ => None end
      | pBp => match v with [] => Some (4 * l + 1, sl + l) | _ => None end
      | pA => if 1 <=? sl then Some (4 * l + 1, sl - 1) else None
      | pD => Some (4 * l + 1, sl + 3 * l)
      | pC => Some (4 * l + 1, sl + 2 * l)
      | pB => Some (4 * l + 1, sl + l - 1)
      end
    end
  end.
Definition okS1 (x : ps) (v : list ps) (r : option (N * N)) : option (N * N) :=
    match r with
    | None => None
    | Some (l, sl) =>
      match x with
      | pDp => match v with [] => Some (4 * l + 1, sl + 3 * l + 1) | _ => None end
      | pBp => match v with [] => Some (4 * l + 1, sl + l) | _ => None end
      | pA => if 1 <=? sl then Some (4 * l + 1, sl - 1) else None
      | pD => Some (4 * l + 1, sl + 3 * l)
      | pC => Some (4 * l + 1, sl + 2 * l)
      | pB => Some (4 * l + 1, sl + l - 1)
      end
    end.
Lemma okS_cons x v : okS (x :: v) = okS1 x v (okS v).
Proof. reflexivity. Qed.
Lemma Some_pair (a b c d : N) : Some (a, b) = Some (c, d) -> c = a /\ d = b.
Proof. intro H. injection H as E1 E2. split; symmetry; assumption. Qed.
Lemma okS_ok w : forall l sl, okS w = Some (l, sl) -> okW w /\ l = LpN (length w) /\ valW w + sl + 1 = l.
Proof.
  induction w as [|x v IH]; intros l sl H.
  - apply Some_pair in H as [-> ->]. split; [exact I|]. split; reflexivity.
  - rewrite okS_cons in H. unfold okS1 in H. destruct (okS v) as [[l0 sl0]|]; [|discriminate].
    destruct (IH l0 sl0 eq_refl) as (Hok & Hl & Hv). pose proof (LpN_pos (length v)).
    cbn [okW valW length]. rewrite LpN_S, <- Hl.
    destruct x.
    + destruct (N.leb_spec 1 sl0); [|discriminate]. apply Some_pair in H as [-> ->]. cbv [offp].
      split; [split; [exact Hok|lia]|]. split; lia.
    + apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|exact I]|]. split; lia.
    + destruct v; [|discriminate]. apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|reflexivity]|]. split; lia.
    + apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|exact I]|]. split; lia.
    + apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|exact I]|]. split; lia.
    + destruct v; [|discriminate]. apply Some_pair in H as [-> ->]. cbv [offp]. split; [split; [exact Hok|reflexivity]|]. split; lia.
Qed.
Lemma Tv_setLast u : Tv (u ++ [pDp]) = Tv (u ++ [pD]).
Proof. induction u as [|x u IH]; [reflexivity|]. cbn [app Tv]. rewrite IH, !length_app. reflexivity. Qed.
Lemma nfrz_NF w : NF w -> nfrz w = 0.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. cbn [nfrz]. rewrite Hx, IH. reflexivity. Qed.
Lemma nfrz_Dp u : NF u -> nfrz (u ++ [pDp]) = 1.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. cbn [app nfrz]. rewrite Hx, IH. reflexivity. Qed.
Lemma fzl_NF w : NF w -> fzl w = true.
Proof. induction 1 as [|x w Hx _ IH]; [reflexivity|]. destruct w as [|y w]; [reflexivity|].
  change (nfz x && fzl (y :: w) = true). rewrite Hx, IH. reflexivity. Qed.
Lemma fzl_Dp u : NF u -> fzl (u ++ [pDp]) = true.
Proof. intro H. apply fzl_nfb. induction H as [|x w Hx _ IH]; [reflexivity|]. cbn. rewrite Hx, IH. reflexivity. Qed.
Definition offR (F : fam) (h : N) : N := if isOdd F then (if h =? 1 then 1 else LpN (levF F) + 1) else 0.
Definition Kc (F : fam) (h : N) : Z :=
  (3 * Z.of_N (offR F h) - Z.of_N (baseF F) - Z.of_N h + 2 * Z.of_nat (levF F))%Z.
Lemma region_ok F h rr : famOK F -> rr < LpN (levF F) -> 1 <= rr ->
  (isOdd F = false -> h = 0) -> (isOdd F = true -> h = 0 \/ h = 1) ->
  hdF F (rr + offR F h) = h /\ rrF F (rr + offR F h) = rr /\ offF F (rr + offR F h) = Z.of_N (offR F h) /\
  rr + offR F h <= maxSN F.
Proof.
  intros HF Hr H1 He Ho. pose proof (LpN_pos (levF F)).
  unfold offF, hdF, rrF, offR. destruct (isOdd F) eqn:Eo.
  - destruct (Ho eq_refl) as [->| ->]; cbn [N.eqb Pos.eqb].
    + destruct (N.eqb_spec (rr + (LpN (levF F) + 1)) 0); [lia|].
      destruct (N.leb_spec (rr + (LpN (levF F) + 1)) (LpN (levF F))); [lia|].
      destruct F; cbn [isOdd levF maxSN] in *; try discriminate; repeat split; lia.
    + destruct (N.eqb_spec (rr + 1) 0); [lia|]. destruct (N.leb_spec (rr + 1) (LpN (levF F))); [|lia].
      destruct F; cbn [isOdd levF maxSN] in *; try discriminate; repeat split; lia.
  - rewrite (He eq_refl). destruct F; cbn [isOdd levF maxSN] in *; try discriminate; repeat split; lia.
Qed.
Lemma used_one_4 F s : famOK F -> s <= maxSN F -> 1 <= rrF F s -> rrF F s < LpN (levF F) ->
  rrF F (s - 1) = rrF F s - 1 -> hdF F (s - 1) = hdF F s -> 1 <= s ->
  fzl (blkN (levF F) (rrF F s)) = true -> lastP (blkN (levF F) (rrF F s)) <> pBp -> usedFN F s 1 = 4.
Proof.
  intros HF Hs H1 H2 E1 E2 Hs1 Hf Hl. unfold usedFN.
  rewrite (cells_fam F s HF Hs), (cells_fam F (s - 1) HF ltac:(lia)), E1, E2.
  pose proof (cost4_fzl (levF F) (rrF F s) ltac:(lia) Hf Hl). lia.
Qed.
End lin3r20_jumpc.

Module lin3r20_mtab.
Import lin3r8_sym lin3r8_tab.
Definition mx_1 : cls := mkC 7%nat 2%nat 2%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 7%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 80; PW8 13; PK8; PW8 23; PS8; PW8 16; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 10%N 4%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kv S0 1%nat 0%N 4%N]) 155%N 1%nat.
Definition mx_2 : cls := mkC 6%nat 2%nat 2%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 7%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 71; PW8 13; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kv S0 1%nat 0%N 4%N]) 107%N 1%nat.
Definition mx_3 : cls := mkC 6%nat 2%nat 4%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 122%N 1%nat.
Definition mx_4 : cls := mkC 6%nat 2%nat 4%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 114%N 1%nat.
Definition mx_5 : cls := mkC 6%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 19; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S1 3%N]) 96%N 1%nat.
Definition mx_6 : cls := mkC 6%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 69; PW8 65; PK8; PW8 23; PS8; PW8 86; PW8 13; PK8; PW8 23; PS8; PW8 77; PW8 13; PK8; PW8 23; PS8; PW8 16; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kv S0 1%nat 2%N 14%N]) 431%N 1%nat.
Definition mx_7 : cls := mkC 6%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 51; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 108%N 1%nat.
Definition mx_8 : cls := mkC 6%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 51; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 96%N 1%nat.
Definition mx_9 : cls := mkC 6%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 51; PS8; PS8; PW8 66; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 140%N 1%nat.
Definition mx_10 : cls := mkC 6%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 51; PS8; PS8; PW8 58; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 132%N 1%nat.
Definition mx_11 : cls := mkC 6%nat 2%nat 4%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 51; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 119%N 1%nat.
Definition mx_12 : cls := mkC 6%nat 2%nat 4%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 51; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 111%N 1%nat.
Definition mx_13 : cls := mkC 6%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 44; PK8; PW8 23; PS8; PW8 62; PK8; PW8 23; PS8; PW8 58; PK8; PW8 23; PS8; PW8 69; PS8; PS8; PW8 28; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 353%N 1%nat.
Definition mx_14 : cls := mkC 6%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 43; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 120%N 1%nat.
Definition mx_15 : cls := mkC 6%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 108%N 1%nat.
Definition mx_16 : cls := mkC 6%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 51; PS8; PS8; PW8 28; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 102%N 1%nat.
Definition mx_17 : cls := mkC 6%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 44; PK8; PW8 23; PS8; PW8 62; PK8; PW8 23; PS8; PW8 58; PK8; PW8 23; PS8; PW8 69; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 367%N 1%nat.
Definition mx_18 : cls := mkC 6%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 44; PK8; PW8 23; PS8; PW8 62; PK8; PW8 23; PS8; PW8 58; PK8; PW8 23; PS8; PW8 69; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 359%N 1%nat.
Definition mx_19 : cls := mkC 6%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 51; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 116%N 1%nat.
Definition mx_20 : cls := mkC 6%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 51; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 108%N 1%nat.
Definition mx_21 : cls := mkC 6%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 119%N 1%nat.
Definition mx_22 : cls := mkC 6%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 111%N 1%nat.
Definition mx_23 : cls := mkC 5%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 69; PW8 65; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 65; PW8 13; PK8; PW8 23; PS8; PW8 68; PW8 13; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kv S0 1%nat 2%N 14%N]) 401%N 1%nat.
Definition mx_24 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 47; PK8; PW8 23; PS8; PW8 43; PK8; PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 72; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 311%N 1%nat.
Definition mx_25 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 49; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 308%N 1%nat.
Definition mx_26 : cls := mkC 4%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 57; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 125%N 1%nat.
Definition mx_27 : cls := mkC 4%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 57; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 117%N 1%nat.
Definition mx_28 : cls := mkC 4%nat 2%nat 9%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 47; PK8; PW8 23; PS8; PW8 43; PK8; PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 72; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 320%N 1%nat.
Definition mx_29 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 78; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 248%N 1%nat.
Definition mx_30 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 49; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 69; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 355%N 1%nat.
Definition mx_31 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 49; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 61; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 347%N 1%nat.
Definition mx_32 : cls := mkC 4%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 57; PS8; PS8; PW8 19; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S1 3%N]) 99%N 1%nat.
Definition mx_33 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 49; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 317%N 1%nat.
Definition mx_34 : cls := mkC 4%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 49; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 328%N 1%nat.
Definition mx_35 : cls := mkC 4%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 49; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 320%N 1%nat.
Definition mx_36 : cls := mkC 4%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 31; PK8; PW8 23; PS8; PW8 38; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S1 4%N; Kv S0 1%nat 4%N 6%N]) 191%N 2%nat.
Definition mx_37 : cls := mkC 4%nat 2%nat 2%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 43; PW8 12; PK8; PW8 23; PS8; PW8 46; PW8 15; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 10%N 4%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kv S0 1%nat 0%N 8%N]) 162%N 2%nat.
Definition mx_38 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 99%N 1%nat.
Definition mx_39 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 78; PS8; PS8; PW8 43; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 269%N 1%nat.
Definition mx_40 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 78; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 257%N 1%nat.
Definition mx_41 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 47; PK8; PW8 23; PS8; PW8 43; PK8; PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 72; PS8; PS8; PW8 43; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 332%N 1%nat.
Definition mx_42 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 47; PK8; PW8 23; PS8; PW8 43; PK8; PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 72; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 320%N 1%nat.
Definition mx_43 : cls := mkC 4%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 66; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 143%N 1%nat.
Definition mx_44 : cls := mkC 4%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 58; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 135%N 1%nat.
Definition mx_45 : cls := mkC 4%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 122%N 1%nat.
Definition mx_46 : cls := mkC 4%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 114%N 1%nat.
Definition mx_47 : cls := mkC 4%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 78; PS8; PS8; PW8 25; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 251%N 1%nat.
Definition mx_48 : cls := mkC 4%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 78; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 271%N 1%nat.
Definition mx_49 : cls := mkC 4%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 78; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 263%N 1%nat.
Definition mx_50 : cls := mkC 4%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 47; PK8; PW8 23; PS8; PW8 43; PK8; PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 72; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 334%N 1%nat.
Definition mx_51 : cls := mkC 4%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 47; PK8; PW8 23; PS8; PW8 43; PK8; PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 72; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 326%N 1%nat.
Definition mx_52 : cls := mkC 4%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 49; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 25; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 311%N 1%nat.
Definition mx_53 : cls := mkC 4%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 78; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 268%N 1%nat.
Definition mx_54 : cls := mkC 4%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 78; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 260%N 1%nat.
Definition mx_55 : cls := mkC 4%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 47; PK8; PW8 23; PS8; PW8 43; PK8; PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 72; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 331%N 1%nat.
Definition mx_56 : cls := mkC 4%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 47; PK8; PW8 23; PS8; PW8 43; PK8; PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 72; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 323%N 1%nat.
Definition mx_57 : cls := mkC 4%nat 2%nat 10%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 111%N 1%nat.
Definition mx_58 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 57; PS8; PS8; PW8 43; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 123%N 1%nat.
Definition mx_59 : cls := mkC 4%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 57; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 111%N 1%nat.
Definition mx_60 : cls := mkC 4%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 28; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 105%N 1%nat.
Definition mx_61 : cls := mkC 4%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 119%N 1%nat.
Definition mx_62 : cls := mkC 4%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 54; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 111%N 1%nat.
Definition mx_63 : cls := mkC 4%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 57; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 122%N 1%nat.
Definition mx_64 : cls := mkC 4%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 57; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 114%N 1%nat.
Definition mx_65 : cls := mkC 3%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 66; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 275%N 1%nat.
Definition mx_66 : cls := mkC 3%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 66; PS8; PS8; PW8 66; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 319%N 1%nat.
Definition mx_67 : cls := mkC 3%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 66; PS8; PS8; PW8 58; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 311%N 1%nat.
Definition mx_68 : cls := mkC 3%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 66; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 298%N 1%nat.
Definition mx_69 : cls := mkC 3%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 66; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 290%N 1%nat.
Definition mx_70 : cls := mkC 3%nat 2%nat 10%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 66; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 287%N 1%nat.
Definition mx_71 : cls := mkC 3%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 326%N 1%nat.
Definition mx_72 : cls := mkC 3%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 66; PS8; PS8; PW8 25; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 278%N 1%nat.
Definition mx_73 : cls := mkC 3%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 66; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 295%N 1%nat.
Definition mx_74 : cls := mkC 3%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 66; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 287%N 1%nat.
Definition mx_75 : cls := mkC 3%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 66; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 284%N 1%nat.
Definition mx_76 : cls := mkC 3%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 349%N 1%nat.
Definition mx_77 : cls := mkC 3%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 341%N 1%nat.
Definition mx_78 : cls := mkC 3%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 47; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 72; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 320%N 1%nat.
Definition mx_79 : cls := mkC 3%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 43; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 347%N 1%nat.
Definition mx_80 : cls := mkC 3%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 66; PS8; PS8; PW8 40; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 293%N 1%nat.
Definition mx_81 : cls := mkC 3%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 35; PK8; PW8 23; PS8; PW8 53; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 25; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 329%N 1%nat.
Definition mx_82 : cls := mkC 3%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 29; PK8; PW8 23; PS8; PW8 50; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 66; PS8; PS8; PW8 28; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 281%N 1%nat.
Definition mx_83 : cls := mkC 3%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 47; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 72; PS8; PS8; PW8 25; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 323%N 1%nat.
Definition mx_84 : cls := mkC 2%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 209%N 1%nat.
Definition mx_85 : cls := mkC 2%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 44; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 19; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S1 3%N]) 257%N 1%nat.
Definition mx_86 : cls := mkC 2%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 19; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S1 3%N]) 206%N 1%nat.
Definition mx_87 : cls := mkC 2%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 19; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S1 3%N]) 260%N 1%nat.
Definition mx_88 : cls := mkC 2%nat 2%nat 9%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 218%N 1%nat.
Definition mx_89 : cls := mkC 2%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 44; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 283%N 1%nat.
Definition mx_90 : cls := mkC 2%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 44; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 275%N 1%nat.
Definition mx_91 : cls := mkC 2%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 28; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 269%N 1%nat.
Definition mx_92 : cls := mkC 2%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 229%N 1%nat.
Definition mx_93 : cls := mkC 2%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 221%N 1%nat.
Definition mx_94 : cls := mkC 2%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 283%N 1%nat.
Definition mx_95 : cls := mkC 2%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 275%N 1%nat.
Definition mx_96 : cls := mkC 2%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 69; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 256%N 1%nat.
Definition mx_97 : cls := mkC 2%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 61; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 248%N 1%nat.
Definition mx_98 : cls := mkC 2%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 28; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 215%N 1%nat.
Definition mx_99 : cls := mkC 2%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 263%N 1%nat.
Definition mx_100 : cls := mkC 2%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 44; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 260%N 1%nat.
Definition mx_101 : cls := mkC 2%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 66; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 307%N 1%nat.
Definition mx_102 : cls := mkC 2%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 58; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 299%N 1%nat.
Definition mx_103 : cls := mkC 2%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 44; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 40; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 278%N 1%nat.
Definition mx_104 : cls := mkC 2%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 232%N 1%nat.
Definition mx_105 : cls := mkC 2%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 224%N 1%nat.
Definition mx_106 : cls := mkC 2%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 209%N 1%nat.
Definition mx_107 : cls := mkC 2%nat 2%nat 10%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 275%N 1%nat.
Definition mx_108 : cls := mkC 2%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 286%N 1%nat.
Definition mx_109 : cls := mkC 2%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 278%N 1%nat.
Definition mx_110 : cls := mkC 2%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 7%N; Kc S0 2%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 57; PW8 13; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kv S0 1%nat 0%N 4%N]) 93%N 1%nat.
Definition mx_111 : cls := mkC 2%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 1%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 39; PW8 65; PK8; PW8 23; PS8; PW8 16; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 10%N 4%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S1 13%N; Kv S0 1%nat 2%N 6%N]) 166%N 2%nat.
Definition mx_112 : cls := mkC 2%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 263%N 1%nat.
Definition mx_113 : cls := mkC 2%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 40; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 281%N 1%nat.
Definition mx_114 : cls := mkC 2%nat 2%nat 11%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 78; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 265%N 1%nat.
Definition mx_115 : cls := mkC 2%nat 2%nat 11%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 70; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 257%N 1%nat.
Definition mx_116 : cls := mkC 2%nat 2%nat 11%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 55; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 242%N 1%nat.
Definition mx_117 : cls := mkC 2%nat 2%nat 11%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 44; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 78; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 316%N 1%nat.
Definition mx_118 : cls := mkC 2%nat 2%nat 11%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 44; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 70; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 308%N 1%nat.
Definition mx_119 : cls := mkC 2%nat 2%nat 9%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 272%N 1%nat.
Definition mx_120 : cls := mkC 2%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 218%N 1%nat.
Definition mx_121 : cls := mkC 2%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 38; PK8; PW8 23; PS8; PW8 22; PK8; PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 63; PS8; PS8; PW8 43; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 284%N 1%nat.
Definition mx_122 : cls := mkC 2%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 44; PK8; PW8 23; PS8; PW8 28; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 43; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 20%N 8%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 4%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 281%N 1%nat.
Definition mx_123 : cls := mkC 2%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 8%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 20; PK8; PW8 23; PS8; PW8 41; PK8; PW8 23; PS8; PW8 57; PS8; PS8; PW8 25; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 4%N; Kc S0 1%N; Kc S1 3%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 15%N 6%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 3%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 212%N 1%nat.
Definition mx_124 : cls := mkC 1%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 72%N 1%nat.
Definition mx_125 : cls := mkC 1%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 60%N 1%nat.
Definition mx_126 : cls := mkC 1%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 95%N 1%nat.
Definition mx_127 : cls := mkC 1%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 87%N 1%nat.
Definition mx_128 : cls := mkC 1%nat 2%nat 4%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 83%N 1%nat.
Definition mx_129 : cls := mkC 1%nat 2%nat 4%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 75%N 1%nat.
Definition mx_130 : cls := mkC 1%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 19; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S1 3%N]) 69%N 1%nat.
Definition mx_131 : cls := mkC 1%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 92%N 1%nat.
Definition mx_132 : cls := mkC 1%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 84%N 1%nat.
Definition mx_133 : cls := mkC 1%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 80%N 1%nat.
Definition mx_134 : cls := mkC 1%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 72%N 1%nat.
Definition mx_135 : cls := mkC 1%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 40; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 90%N 1%nat.
Definition mx_136 : cls := mkC 1%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 28; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 78%N 1%nat.
Definition mx_137 : cls := mkC 1%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 40; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 78%N 1%nat.
Definition mx_138 : cls := mkC 1%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 28; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 66%N 1%nat.
Definition mx_139 : cls := mkC 1%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 19; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S1 3%N]) 57%N 1%nat.
Definition mx_140 : cls := mkC 1%nat 2%nat 9%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 81%N 1%nat.
Definition mx_141 : cls := mkC 1%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 69; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 119%N 1%nat.
Definition mx_142 : cls := mkC 1%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 61; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 111%N 1%nat.
Definition mx_143 : cls := mkC 1%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 43; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 93%N 1%nat.
Definition mx_144 : cls := mkC 1%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 69%N 1%nat.
Definition mx_145 : cls := mkC 1%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 66; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 116%N 1%nat.
Definition mx_146 : cls := mkC 1%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 58; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 108%N 1%nat.
Definition mx_147 : cls := mkC 1%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 69; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 107%N 1%nat.
Definition mx_148 : cls := mkC 1%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 61; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 99%N 1%nat.
Definition mx_149 : cls := mkC 1%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 43; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 81%N 1%nat.
Definition mx_150 : cls := mkC 1%nat 2%nat 10%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 84%N 1%nat.
Definition mx_151 : cls := mkC 1%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 72%N 1%nat.
Definition mx_152 : cls := mkC 1%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 66; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 104%N 1%nat.
Definition mx_153 : cls := mkC 1%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 58; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 96%N 1%nat.
Definition mx_154 : cls := mkC 1%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 25; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 75%N 1%nat.
Definition mx_155 : cls := mkC 1%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 72%N 1%nat.
Definition mx_156 : cls := mkC 1%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 42; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 289%N 1%nat.
Definition mx_157 : cls := mkC 1%nat 2%nat 5%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 281%N 1%nat.
Definition mx_158 : cls := mkC 1%nat 2%nat 4%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 25; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 63%N 1%nat.
Definition mx_159 : cls := mkC 1%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 43; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 290%N 1%nat.
Definition mx_160 : cls := mkC 1%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 45; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 292%N 1%nat.
Definition mx_161 : cls := mkC 1%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 37; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 284%N 1%nat.
Definition mx_162 : cls := mkC 1%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 8%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 60%N]) 60%N 1%nat.
Definition mx_163 : cls := mkC 1%nat 2%nat 9%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 55; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 93%N 1%nat.
Definition mx_164 : cls := mkC 1%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 81%N 1%nat.
Definition mx_165 : cls := mkC 1%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 278%N 1%nat.
Definition mx_166 : cls := mkC 1%nat 2%nat 8%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 22; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N]) 269%N 1%nat.
Definition mx_167 : cls := mkC 1%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 66; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 313%N 1%nat.
Definition mx_168 : cls := mkC 1%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 58; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 305%N 1%nat.
Definition mx_169 : cls := mkC 1%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 28; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 275%N 1%nat.
Definition mx_170 : cls := mkC 1%nat 2%nat 7%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 19; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S1 3%N]) 266%N 1%nat.
Definition mx_171 : cls := mkC 1%nat 2%nat 6%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 15; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 69%N 1%nat.
Definition mx_172 : cls := mkC 1%nat 2%nat 11%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S1 4%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 27; PS8; PS8; PW8 55; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 5%N 2%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 1%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 105%N 1%nat.
Definition mx_173 : cls := mkC 1%nat 2%nat 11%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 7%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 78; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kc S0 60%N]) 325%N 1%nat.
Definition mx_174 : cls := mkC 1%nat 2%nat 11%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 6%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 70; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S1 3%N; Kc S0 60%N]) 317%N 1%nat.
Definition mx_175 : cls := mkC 1%nat 2%nat 10%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 34; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 281%N 1%nat.
Definition mx_176 : cls := mkC 1%nat 2%nat 9%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 7%N; Kd 1%nat 0%N 0%N; Krs 1%nat; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 2%N; Kc S0 64%N]) (mkB8 [(0%nat, 65%N); (1%nat, 65%N)] [] [] [0%nat; 1%nat]) [PW8 23; PS8; PW8 26; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 23; PK8; PW8 23; PS8; PW8 19; PK8; PW8 23; PS8; PW8 48; PS8; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Kc S0 1%N; Kc S1 2%N; Ks 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kv S1 0%nat 25%N 10%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kd 1%nat 0%N 5%N; Krs 1%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 2%N; Kc S0 60%N]) 278%N 1%nat.
Definition mtab : list cls := [mx_1; mx_2; mx_3; mx_4; mx_5; mx_6; mx_7; mx_8; mx_9; mx_10; mx_11; mx_12; mx_13; mx_14; mx_15; mx_16; mx_17; mx_18; mx_19; mx_20; mx_21; mx_22; mx_23; mx_24; mx_25; mx_26; mx_27; mx_28; mx_29; mx_30; mx_31; mx_32; mx_33; mx_34; mx_35; mx_36; mx_37; mx_38; mx_39; mx_40; mx_41; mx_42; mx_43; mx_44; mx_45; mx_46; mx_47; mx_48; mx_49; mx_50; mx_51; mx_52; mx_53; mx_54; mx_55; mx_56; mx_57; mx_58; mx_59; mx_60; mx_61; mx_62; mx_63; mx_64; mx_65; mx_66; mx_67; mx_68; mx_69; mx_70; mx_71; mx_72; mx_73; mx_74; mx_75; mx_76; mx_77; mx_78; mx_79; mx_80; mx_81; mx_82; mx_83; mx_84; mx_85; mx_86; mx_87; mx_88; mx_89; mx_90; mx_91; mx_92; mx_93; mx_94; mx_95; mx_96; mx_97; mx_98; mx_99; mx_100; mx_101; mx_102; mx_103; mx_104; mx_105; mx_106; mx_107; mx_108; mx_109; mx_110; mx_111; mx_112; mx_113; mx_114; mx_115; mx_116; mx_117; mx_118; mx_119; mx_120; mx_121; mx_122; mx_123; mx_124; mx_125; mx_126; mx_127; mx_128; mx_129; mx_130; mx_131; mx_132; mx_133; mx_134; mx_135; mx_136; mx_137; mx_138; mx_139; mx_140; mx_141; mx_142; mx_143; mx_144; mx_145; mx_146; mx_147; mx_148; mx_149; mx_150; mx_151; mx_152; mx_153; mx_154; mx_155; mx_156; mx_157; mx_158; mx_159; mx_160; mx_161; mx_162; mx_163; mx_164; mx_165; mx_166; mx_167; mx_168; mx_169; mx_170; mx_171; mx_172; mx_173; mx_174; mx_175; mx_176].
Lemma mtab_ok : tabOK mtab = true. Proof. vm_compute. reflexivity. Qed.
End lin3r20_mtab.

Module lin3e9_unit.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3r6_sym lin3r8_sym lin3r8_tab lin3s3_fdesc lin3r15_cont lin3r16_win lin3r20_round lin3r20_jumpc
 lin3r20_mtab lin3s7_blk lin3r13_psi.
Definition c110 : cls := nth 110 mtab (mkC 0 0 0 (C, [], []) (mkB8 [] [] [] []) [] (C, [], []) 0 0).
Definition p110 : rpd :=
  RP [2%nat] [1%nat; 0%nat] t1 [lin3r8_sym.Kc S0 1; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 10 4 [0; 0; 0; 0]%nat t1 [] [Kv S0 1 2 6].
Lemma c110_in : In c110 mtab.
Proof. apply (nth_error_In mtab 110). vm_compute. reflexivity. Qed.
Lemma c110_rp : rpOf c110 = Some p110.
Proof. vm_compute. reflexivity. Qed.
Lemma c110_bnd : cB c110 = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma c110_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1%nat; 0%nat])) (tc t1 *> [S0]^^1 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->*
  cfgR l (N.to_nat (c + 6)) (enc ([2%nat] ++ U ++ [0; 0; 0; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 4)) *> rr).
Proof.
  intros Hc Hx HU. refine (class_run mtab c110 p110 6 2 4 l c x U rr _ mtab_ok c110_in c110_rp c110_bnd eq_refl eq_refl eq_refl Hc Hx HU _).
  cbn [p110 pRI semL8 fold_right semI8]. unfold xv. cbn [ex]. rewrite N.add_0_r, N.sub_0_r. reflexivity.
Qed.
Local Open Scope N_scope.
Definition outP (b : ps) : list ps := match b with pB => [lin3k_phi.pA; pC] | _ => [pC; pC] end.
Definition xdig (b : ps) : nat := match b with pB => 1%nat | _ => 0%nat end.
Lemma dg_le1 w : NF w -> Forall (fun d => (d <= 1)%nat) (dg w).
Proof.
  induction 1 as [|x w Hx Hw IH]; [constructor|]. cbn [dg]. apply Forall_app. split; [|exact IH].
  destruct x; cbn in Hx; try discriminate; repeat constructor; lia.
Qed.
Lemma cellsW_le w : cellsW w <= 3 * N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
Definition regN (hb : bool) : N := if hb then 0 else 1.
Definition stOf (P : nat) (hb : bool) (rho : N) : N := rho + offR (FO P t1) (regN hb).
Definition hdd (hb : bool) : nat := if hb then 0%nat else 1%nat.
Lemma stOf_spec P hb rho : rho < LpN P -> 1 <= rho ->
  hdF (FO P t1) (stOf P hb rho) = regN hb /\ rrF (FO P t1) (stOf P hb rho) = rho /\
  offF (FO P t1) (stOf P hb rho) = Z.of_N (offR (FO P t1) (regN hb)) /\ stOf P hb rho <= 2 * LpN P.
Proof.
  intros Hr H1. unfold stOf.
  apply (region_ok (FO P t1) (regN hb) rho (or_intror eq_refl) Hr H1).
  - cbn. discriminate.
  - intros _. destruct hb; [left|right]; reflexivity.
Qed.
Lemma stOf_phi P hb rho : rho < LpN P -> 1 <= rho ->
  fst (phiFN (FO P t1) (stOf P hb rho)) = (2 :: hdd hb :: dg (blkN P rho) ++ [0])%nat.
Proof.
  intros Hr H1. cbn [phiFN fst]. unfold phiON, stOf, offR. cbn [isOdd levF].
  destruct hb; cbn [regN hdd N.eqb Pos.eqb].
  - destruct (N.eqb_spec (rho + (LpN P + 1)) 0); [lia|].
    destruct (N.leb_spec (rho + (LpN P + 1)) (LpN P)); [lia|].
    rewrite blkFast_eq. replace (rho + (LpN P + 1) - LpN P - 1) with rho by lia. reflexivity.
  - destruct (N.eqb_spec (rho + 1) 0); [lia|]. destruct (N.leb_spec (rho + 1) (LpN P)); [|lia].
    rewrite blkFast_eq. replace (rho + 1 - 1) with rho by lia. reflexivity.
Qed.
Definition scN (P : nat) : N := 2 * LpN P - 2.
Definition psiC (P : nat) : Z := psi (FO P t1) (scN P).
Definition AP (P : nat) : Z := (psiC P - Kc (FO P t1) 1)%Z.
Definition Y1 (P : nat) (r : N) : Z := (AP P - 4 * Z.of_N (r / 4))%Z.
Definition cQ (q : nat) : nat :=
  match roundT (enc (phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) t1 with Some (_, _, c) => c | None => 0%nat end.
Definition bOf (q : nat) (s : N) : N := usedFN (FO q t1) s s + N.of_nat (usedEndF q t1) + N.of_nat (cQ q).
Definition KU (P : nat) : Z := (3 * AP P + 3 * Z.of_N (scN P) + 32)%Z.
Definition KR (P : nat) : Z :=
  (4 * AP P + 24 + Kc (FO (S P) t1) 1 - psi (FO (S P) t1) 0 + Z.of_nat (usedEndF (S P) t1) + Z.of_nat (cQ (S P)))%Z.
Lemma flevel_bOf q s G : (2 <= q)%nat -> bOf q s <= G -> flevel q t1 s G = Some (bOf q s).
Proof.
  intros Hq Hb. unfold flevel, bOf, cQ in *.
  assert (EX : phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1) = phiO (q - 1) (2 * Lp (q - 1) - 1)).
  { pose proof (Lp_pos (q - 1)). rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (2 * N.of_nat (Lp (q - 1)) - 1)%N with (N.of_nat (2 * Lp (q - 1) - 1)) by lia. apply phiOF_eq. }
  rewrite EX in *. pose proof (Lp_pos (q - 1)).
  destruct (conjO (q - 1) (2 * Lp (q - 1) - 1) t1 (or_intror eq_refl) ltac:(lia)) as [c Hc].
  rewrite Hc in *. apply N.leb_le in Hb. rewrite Hb. reflexivity.
Qed.
Definition RloN (P : nat) : N := 9 * N.of_nat P + 109.
Definition LandP (P : nat) (r : N) : Prop :=
  r mod 4 = 1 /\ RloN P <= r /\ (0 <= Y1 P r)%Z /\ (Y1 P r < 2 * 4 ^ Z.of_nat (S P))%Z /\ (Y1 P r mod 4 = 0)%Z /\
  exists u b, lowW (Z.to_N (Y1 P r)) P = u ++ [b] /\ (b = pB \/ b = pD) /\ okW (u ++ [b]) /\ okW (u ++ outP b).
Definition slOf (P : nat) (r : N) : N :=
  let Yn := Z.to_N (Y1 P r) in let M := 4 ^ N.of_nat (S P) in
  stOf P (M <=? Yn) ((Yn mod M + sD (lowW Yn P)) / 3).
Definition exS (P : nat) (r : N) : N := slOf P r + Z.to_N (Y1 P r) + 7.
Definition exN (P : nat) (r : N) : N := 3 * (scN P - slOf P r) + 8.
Lemma LpN_ge5 P : (1 <= P)%nat -> 5 <= LpN P.
Proof. destruct P as [|P]; [lia|]. intros _. rewrite LpN_S. pose proof (LpN_pos P). lia. Qed.
Lemma pow4_Lp P : 4 ^ N.of_nat (S P) = 3 * LpN P + 1.
Proof. induction P as [|P IH]; [reflexivity|]. rewrite (pow4_S (S P)), IH, LpN_S. lia. Qed.
Lemma Kc_reg P : (Kc (FO P t1) 0 = Kc (FO P t1) 1 + Z.of_N (4 ^ N.of_nat (S P)))%Z.
Proof. unfold Kc, offR. cbn [isOdd levF baseF N.eqb Pos.eqb]. rewrite pow4_Lp. lia. Qed.
Lemma phiFN_O P s : fst (phiFN (FO P t1) s) = phiO P (N.to_nat s) /\ snd (phiFN (FO P t1) s) = t1.
Proof. pose proof (phiFN_eq (FO P t1) (N.to_nat s)) as E. rewrite N2Nat.id in E. rewrite E. split; reflexivity. Qed.
End lin3e9_unit.

Module lin3e12_cls.
Import lin3r_rules lin3t_round lin3k_phi lin3r6_sym lin3r8_sym lin3r8_tab lin3r15_cont lin3r16_win.
Definition cfz : cls := mkC 7%nat 2%nat 3%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 6%N; Kc S0 2%N; Kc S1 7%N; Kc S0 3%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 100; PW8 68; PK8; PW8 23; PS8; PW8 58; PK8; PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 59; PW8 13; PK8; PW8 23; PS8; PW8 36; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 40; PK8; PW8 23; PS8; PW8 56; PW8 13; PK8; PW8 23; PS8; PW8 33; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 48; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 39; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 43; PK8; PW8 23; PS8; PW8 59; PW8 13; PK8; PW8 23; PS8; PW8 36; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 51; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 31; PK8; PW8 23; PS8; PW8 59; PW8 13; PK8; PW8 23; PS8; PW8 37; PK8; PW8 23; PS8; PW8 53; PW8 13; PK8; PW8 23; PS8; PW8 30; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 45; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 36; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 40; PK8; PW8 23; PS8; PW8 56; PW8 13; PK8; PW8 23; PS8; PW8 33; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 48; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 51; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 43; PK8; PW8 23; PS8; PW8 59; PW8 13; PK8; PW8 23; PS8; PW8 36; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 51; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 42; PW8 26; PW8 13; PK8; PW8 23; PS8; PW8 46; PK8; PW8 23; PS8; PW8 62; PW8 13; PK8; PW8 23; PS8; PW8 39; PW8 26; PW8 13; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 170%N 68%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S1 4%N; Kv S0 1%nat 4%N 104%N]) 3149%N 0%nat.
Lemma cfz_ok : tabOK [cfz] = true. Proof. vm_compute. reflexivity. Qed.
Definition pfz : rpd :=
  RP [2%nat] [1; 1; 0; 1; 0; 2; 0]%nat t1 [lin3r8_sym.Kc S0 3; lin3r8_sym.Kc S1 6; Kv S0 1 0 0] 170 68
     [0; 0; 1; 1; 1; 1; 0; 2; 0]%nat t1 [] [Kv S0 1 4 104].
Lemma cfz_rp : rpOf cfz = Some pfz.
Proof. vm_compute. reflexivity. Qed.
Lemma cfz_bnd : cB cfz = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cfz_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1; 1; 0; 1; 0; 2; 0]%nat)) (tc t1 *> [S0]^^3 *> [S1]^^6 *> [S0]^^(N.to_nat x) *> rr) -[tm]->*
  cfgR l (N.to_nat (c + 102)) (enc ([2%nat] ++ U ++ [0; 0; 1; 1; 1; 1; 0; 2; 0]%nat)) (tc t1 *> [S0]^^(N.to_nat (x - 100)) *> rr).
Proof.
  intros Hc Hx HU. refine (class_run [cfz] cfz pfz 102 4 100 l c x U rr _ cfz_ok (or_introl eq_refl) cfz_rp cfz_bnd eq_refl eq_refl eq_refl Hc Hx HU _).
  cbn [pfz pRI semL8 fold_right semI8]. unfold xv. cbn [ex]. rewrite N.add_0_r, N.sub_0_r. reflexivity.
Qed.
End lin3e12_cls.

Module lin3e17_cls.
Import lin3r_rules lin3t_round lin3k_phi lin3r6_sym lin3r8_sym lin3r8_tab lin3r15_cont lin3r16_win.
Definition cit : cls := mkC 12%nat 2%nat 1%nat (C, [Kc S0 2%N; Kv S1 0%nat 0%N 0%N], [Kc S1 1%N; Kc S0 3%N; Kc S1 3%N; Krs 0%nat; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 6%N; Kc S0 1%N; Kc S1 3%N; Kc S0 2%N; Kc S1 3%N; Kc S0 1%N; Kc S1 12%N; Kc S0 2%N; Kc S1 6%N; Kv S0 1%nat 0%N 0%N]) (mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat]) [PW8 23; PS8; PW8 16; PK8; PW8 23; PS8; PW8 31; PK8] (C, [Kc S0 2%N; Kv S1 0%nat 10%N 4%N], [Kc S1 1%N; Kc S0 2%N; Kc S0 1%N; Kc S1 3%N; Krs 0%nat; Kc S0 0%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S0 1%N; Kc S1 3%N; Kc S0 0%N; Kc S1 3%N; Kc S1 6%N; Kc S0 1%N; Kc S1 12%N; Kc S0 2%N; Kc S1 6%N; Kv S0 1%nat 4%N 4%N]) 93%N 0%nat.
Lemma cit_ok : tabOK [cit] = true. Proof. vm_compute. reflexivity. Qed.
Definition pit : rpd := Eval vm_compute in match rpOf cit with Some p => p | None => RP [] [] tE [] 0 0 [] tE [] [] end.
Lemma cit_rp : rpOf cit = Some pit.
Proof. vm_compute. reflexivity. Qed.
Lemma cit_bnd : cB cit = mkB8 [(0%nat, 65%N); (1%nat, 4096%N)] [] [] [0%nat].
Proof. vm_compute. reflexivity. Qed.
Lemma cit_run l (c x : N) U rr : (65 <= c)%N -> (4096 <= x)%N -> Forall (fun d => (d <= 1)%nat) U ->
  cfgR l (N.to_nat c) (enc ([2%nat] ++ U ++ [1; 2; 1; 0; 1; 2; 1; 0; 0; 0; 2; 0]%nat)) (tc tE *> [S0]^^(N.to_nat x) *> rr) -[tm]->*
  cfgR l (N.to_nat (c + 6)) (enc ([2%nat] ++ U ++ [0; 0; 1; 0; 0; 0; 1; 0; 0; 0; 2; 0]%nat)) (tc tE *> [S0]^^(N.to_nat x) *> rr).
Proof.
  intros Hc Hx HU. rewrite <- (N.sub_0_r x) at 2. refine (class_run [cit] cit pit 6 4 0 l c x U rr _ cit_ok (or_introl eq_refl) cit_rp cit_bnd eq_refl eq_refl eq_refl Hc Hx HU _).
  cbn [pit pRI semL8 fold_right semI8]. unfold xv. cbn [ex]. rewrite N.add_0_r, N.sub_0_r. reflexivity.
Qed.
End lin3e17_cls.

Module lin3e16_pi.
Import lin3r_round lin3r_count lin3t_round lin3t_count lin3k_phi lin3b1_jump lin3c3_marker lin3r13_psi lin3r19_jump.
Local Open Scope Z_scope.
Fixpoint dig (X : list rt) : nat :=
  match X with [] => 0%nat | Tp :: X' => dig X' | _ :: X' => S (dig X') end.
Fixpoint pw (X : list rt) : Z * Z :=
  match X with
  | [] => (0, 1)
  | x :: X' => let '(v, w) := pw X' in
               match x with Tp => (v - w, w) | T0 => (v, -2 * w) | T1 => (v + 2 * w, -2 * w) end
  end.
Definition pos (X : list rt) : Z := fst (pw X).
Definition cntZ (X : list rt) : Z := Z.of_nat (rl X) - 3 * Z.of_nat (dig X).
Lemma pw_snd X : snd (pw X) = (-2) ^ Z.of_nat (dig X).
Proof.
  induction X as [|x X IH]; [reflexivity|]. cbn [pw dig]. destruct (pw X) as [v w]. cbn [snd] in IH.
  destruct x; cbn [snd]; rewrite ?Nat2Z.inj_succ, ?Z.pow_succ_r by lia; subst w; ring.
Qed.
Lemma pw_app X Z0 : pw (X ++ Z0) = (snd (pw Z0) * fst (pw X) + fst (pw Z0), snd (pw X) * snd (pw Z0)).
Proof.
  induction X as [|x X IH]; cbn [app pw].
  - destruct (pw Z0) as [v w]. cbn [fst snd]. f_equal; ring.
  - rewrite IH. destruct (pw X) as [v w]. destruct (pw Z0) as [v0 w0]. cbn [fst snd].
    destruct x; cbn [fst snd]; f_equal; ring.
Qed.
Lemma dig_app X Z0 : dig (X ++ Z0) = (dig X + dig Z0)%nat.
Proof. induction X as [|[] X IH]; cbn [app dig]; lia. Qed.
Lemma rl_app' X Z0 : rl (X ++ Z0) = (rl X + rl Z0)%nat.
Proof. induction X as [|x X IH]; cbn [app rl]; lia. Qed.
Lemma qf_pw X q e : qf X (q, e) = (q + cntZ X + e * fst (pw X), e * snd (pw X)).
Proof.
  unfold cntZ. induction X as [|x X IH].
  - cbn. f_equal; ring.
  - change (qf (x :: X) (q, e)) with (qstep x (qf X (q, e))). rewrite IH. cbn [pw dig rl].
    destruct (pw X) as [v w]. cbn [fst snd].
    destruct x; cbn [qstep fst snd rtl]; rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_succ; f_equal; ring.
Qed.
Lemma q3_pos X : fst (q3 X) = cntZ X + pos X.
Proof. unfold q3, pos. rewrite qf_pw. cbn [fst]. ring. Qed.
Lemma q3_snd X : snd (q3 X) = (-2) ^ Z.of_nat (dig X).
Proof. unfold q3. rewrite qf_pw. cbn [snd]. rewrite pw_snd. ring. Qed.
Lemma pow_m2_inj a b : (-2) ^ Z.of_nat a = (-2) ^ Z.of_nat b -> a = b.
Proof.
  intro H. apply (f_equal Z.abs) in H. rewrite !Z.abs_pow in H. change (Z.abs (-2)) with 2 in H.
  apply Z.pow_inj_r in H; lia.
Qed.
Lemma iterC_q k : forall X T Z0 T' u, iterC k X T = Some (Z0, T', u) -> QT Z0 T' = shiftq (-3 * Z.of_nat k) (QT X T).
Proof.
  induction k as [|k IH]; intros X T Z0 T' u H; cbn [iterC] in H.
  - inversion H; subst. unfold shiftq. destruct (QT Z0 T'). cbn. f_equal. ring.
  - destruct (roundT X T) as [[[Y T1] c]|] eqn:HR; [|discriminate].
    destruct (iterC k Y T1) as [[[Z1 T2] u1]|] eqn:HI; [|discriminate]. inversion H; subst.
    apply roundT_q in HR. apply IH in HI. rewrite HI, HR. unfold shiftq. cbn [fst snd]. f_equal. lia.
Qed.
Definition tE1 (T : tailT) : Prop := T = tE \/ T = t1.
Lemma QT_tE1 X T : tE1 T -> QT X T = q3 X.
Proof. intros [-> | ->]; reflexivity. Qed.
Theorem iterC_pos k X T Z0 u : tE1 T -> iterC k X T = Some (Z0, T, u) ->
  pos Z0 = pos X - Z.of_nat u /\ dig Z0 = dig X.
Proof.
  intros HT H. pose proof (iterC_q _ _ _ _ _ _ H) as HQ. pose proof (iterC_cells _ _ _ _ _ _ H) as HC.
  rewrite !(QT_tE1 _ _ HT) in HQ.
  pose proof (f_equal fst HQ) as H1. pose proof (f_equal snd HQ) as H2. unfold shiftq in H1, H2. cbn [fst snd] in H1, H2.
  rewrite !q3_snd in H2. apply pow_m2_inj in H2. split; [|exact H2].
  rewrite !q3_pos in H1. unfold cntZ in H1. rewrite H2 in H1. lia.
Qed.
Lemma pw_repTp k A : pw (repeat Tp k ++ A) = (fst (pw A) - Z.of_nat k * snd (pw A), snd (pw A)).
Proof.
  induction k as [|k IH]; cbn [repeat app pw].
  - destruct (pw A). cbn. f_equal; ring.
  - rewrite IH. cbn [fst snd]. rewrite Nat2Z.inj_succ. f_equal; ring.
Qed.
Lemma pw_dgt gc A : pw (dgt gc ++ T0 :: A) = (fst (pw A) - 4 * Z.of_nat gc * snd (pw A), 4 * snd (pw A)).
Proof.
  destruct gc as [|k]; cbn [dgt].
  - cbn [app pw]. destruct (pw A) as [v w]. cbn [fst snd]. f_equal; ring.
  - rewrite <- app_assoc, pw_repTp. cbn [app pw]. destruct (pw A) as [v w]. cbn [fst snd].
    rewrite Nat2Z.inj_succ. f_equal; ring.
Qed.
Lemma dig_repTp k : dig (repeat Tp k) = 0%nat.
Proof. induction k; cbn; auto. Qed.
Lemma dig_dgt gc : dig (dgt gc) = 1%nat.
Proof. destruct gc as [|k]; cbn [dgt]; [reflexivity|]. rewrite dig_app, dig_repTp. reflexivity. Qed.
Lemma rl_repTp k : rl (repeat Tp k) = k.
Proof. induction k; cbn [repeat rl rtl]; lia. Qed.
Lemma rl_dgt gc : rl (dgt gc) = (gc + 3)%nat.
Proof. destruct gc as [|k]; cbn [dgt]; [reflexivity|]. rewrite rl_app', rl_repTp. cbn. lia. Qed.
Lemma pos_mark X gc : pos (X ++ dgt gc ++ [T0]) = 4 * (pos X - Z.of_nat gc) /\
  dig (X ++ dgt gc ++ [T0]) = (dig X + 2)%nat /\ rl (X ++ dgt gc ++ [T0]) = (rl X + gc + 6)%nat.
Proof.
  unfold pos. rewrite pw_app, pw_dgt. cbn [pw fst snd].
  rewrite dig_app, dig_app, dig_dgt, !rl_app', rl_dgt. cbn [dig rl rtl]. repeat split; lia.
Qed.
Lemma pos_markD X gc : pos (X ++ dgt gc ++ [T0; T1; T0]) = 16 * (pos X - Z.of_nat gc) - 4 /\
  dig (X ++ dgt gc ++ [T0; T1; T0]) = (dig X + 4)%nat /\ rl (X ++ dgt gc ++ [T0; T1; T0]) = (rl X + gc + 13)%nat.
Proof.
  unfold pos. rewrite pw_app, pw_dgt. cbn [pw fst snd].
  rewrite dig_app, dig_app, dig_dgt, !rl_app', rl_dgt. cbn [dig rl rtl]. repeat split; lia.
Qed.
Lemma dig_dt d : dig (dt d) = 1%nat.
Proof. destruct d as [|k]; cbn [dt]; [reflexivity|]. rewrite dig_app, dig_repTp. reflexivity. Qed.
Lemma dig_enc D : dig (enc D) = length D.
Proof. induction D as [|d D IH]; [reflexivity|]. cbn [enc length]. rewrite dig_app, dig_dt, IH. reflexivity. Qed.
Theorem posO P s : (s <= 2 * LpN P)%N ->
  3 * pos (enc (phiON P s)) = 3 * psi (FO P tE) s + 8 * 4 ^ Z.of_nat (S P) + 12 * Z.of_nat P + 31.
Proof.
  intro Hs. pose proof (QO P (N.to_nat s) tE (or_introl eq_refl) ltac:(rewrite LpN_eq in Hs; lia)) as HQ.
  rewrite lin3d31_orbit.phiO_N in HQ. change (QT ?X tE) with (q3 X) in HQ. rewrite q3_pos in HQ.
  unfold cntZ in HQ. rewrite dig_enc in HQ.
  pose proof (lin3d14_kappa.len_phiO P (N.to_nat s)) as HL. rewrite lin3d31_orbit.phiO_N in HL. rewrite HL in HQ.
  unfold psi, cellsFN. cbn [phiFN fst snd tlen tc length]. rewrite Nat.add_0_r.
  rewrite N_nat_Z in HQ. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul in HQ. rewrite Nat2Z.inj_succ in *. lia.
Qed.
Theorem posE P rho : (rho < LpN P)%N ->
  3 * pos (enc (phiEN P rho)) = 3 * psi (FE P tE) rho - 7 * 4 ^ Z.of_nat (S P) + 12 * Z.of_nat P + 28.
Proof.
  intro Hs. pose proof (QE P (N.to_nat rho) tE (or_introl eq_refl) ltac:(rewrite LpN_eq in Hs; lia)) as HQ.
  rewrite lin3d31_orbit.phiE_N in HQ. change (QT ?X tE) with (q3 X) in HQ. rewrite q3_pos in HQ.
  unfold cntZ in HQ. rewrite dig_enc in HQ.
  pose proof (lin3d14_kappa.len_phiE P (N.to_nat rho)) as HL. rewrite lin3d31_orbit.phiE_N in HL. rewrite HL in HQ.
  unfold psi, cellsFN. cbn [phiFN fst snd tlen tc length]. rewrite Nat.add_0_r.
  rewrite N_nat_Z in HQ. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul in HQ. rewrite Nat2Z.inj_succ in *. lia.
Qed.
Lemma digO P s : dig (enc (phiON P s)) = (2 * P + 3)%nat.
Proof. rewrite dig_enc, <- lin3d31_orbit.phiO_N. apply lin3d14_kappa.len_phiO. Qed.
Lemma digE P rho : dig (enc (phiEN P rho)) = (2 * P + 2)%nat.
Proof. rewrite dig_enc, <- lin3d31_orbit.phiE_N. apply lin3d14_kappa.len_phiE. Qed.
Theorem jumpO_pos P s k : (s <= 2 * LpN P)%N -> (k <= s)%N ->
  pos (enc (phiON P (s - k))) = pos (enc (phiON P s)) - Z.of_N (usedFN (FO P tE) s k).
Proof.
  intros Hs Hk. pose proof (used_psi (FO P tE) s k (or_introl eq_refl) Hs Hk) as HU.
  pose proof (posO P s Hs). pose proof (posO P (s - k) ltac:(lia)). lia.
Qed.
Theorem jumpE_pos P rho k : (rho < LpN P)%N -> (k <= rho)%N ->
  pos (enc (phiEN P (rho - k))) = pos (enc (phiEN P rho)) - Z.of_N (usedFN (FE P tE) rho k).
Proof.
  intros Hs Hk. pose proof (used_psi (FE P tE) rho k (or_introl eq_refl) ltac:(cbn [maxSN]; lia) Hk) as HU.
  pose proof (posE P rho Hs). pose proof (posE P (rho - k) ltac:(lia)). lia.
Qed.
Lemma jump_cells F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N ->
  (Z.of_N (usedFN F s k) + Z.of_nat (cellsFN F s) = 3 * Z.of_N k + Z.of_nat (cellsFN F (s - k)))%Z.
Proof.
  intros HF Hs Hk. pose proof (used_psi F s k HF Hs Hk) as HU. unfold psi in HU.
  rewrite N2Z.inj_sub in HU by exact Hk. lia.
Qed.
End lin3e16_pi.
