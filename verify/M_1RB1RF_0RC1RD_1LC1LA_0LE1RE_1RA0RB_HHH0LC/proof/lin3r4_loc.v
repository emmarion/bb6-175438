From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim r3_junc_to_junc.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3b2_sim.
Import lin3r_rules lin3b2_rle lin3b2_sim lin3e1b_sim9 lin3s4_sim lin3r3_win.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Definition NRW : nat := 16.
Definition BW : N := 64.
Definition ZL : nat := 64.
Definition LFUEL : nat := 20000.
Lemma repeat_lpow_sym (b : Sym) k : repeat b k = [b]^^k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat lpow]. rewrite IH. reflexivity. Qed.
Fixpoint takeW (nr : nat) (LL : list run) : list Sym * list run :=
  match LL with
  | [] => (repeat S0 ZL, [])
  | (b, n) :: L' =>
    let peek := if (3 <=? n)%N then ([b; b], (b, (n - 2)%N) :: L') else ([], LL) in
    match nr with
    | O => peek
    | S nr' => if (n <=? BW)%N then let '(cs, rest) := takeW nr' L' in (repeat b (N.to_nat n) ++ cs, rest)
               else peek
    end
  end.
(* Padding the end with zeros is valid only on a blank tail. *)
Lemma takeW_den nr z : forall LL cs rest, takeW nr LL = (cs, rest) ->
  (rest = [] -> z = 0inf) -> den LL z = cs *> den rest z.
Proof.
  induction nr as [|nr IH]; intros LL cs rest H Blank.
  - destruct LL as [|[b n] L']; cbn [takeW] in H.
    + injection H as <- <-. rewrite (Blank eq_refl). symmetry. exact (zeros_inf ZL).
    + destruct (N.leb_spec 3 n) as [Hn|Hn]; injection H as <- <-; [|reflexivity].
      cbn [den]. replace (N.to_nat n) with (2 + N.to_nat (n - 2)) by lia.
      rewrite lpow_add, Str_app_assoc. reflexivity.
  - destruct LL as [|[b n] L']; cbn [takeW] in H.
    + injection H as <- <-. rewrite (Blank eq_refl). symmetry. exact (zeros_inf ZL).
    + destruct (N.leb_spec n BW) as [Hb|Hb].
      * destruct (takeW nr L') as [cs0 rest0] eqn:E. injection H as <- <-.
        cbn [den]. rewrite (IH _ _ _ E Blank), repeat_lpow_sym, <- Str_app_assoc. reflexivity.
      * destruct (N.leb_spec 3 n) as [Hn|Hn]; injection H as <- <-; [|reflexivity].
        cbn [den]. replace (N.to_nat n) with (2 + N.to_nat (n - 2)) by lia.
        rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.
Definition pushL (cs : list Sym) (L : list run) : list run := fold_right (fun b acc => pushn b 1 acc) L cs.
Lemma pushL_den cs L z : (L = [] -> z = 0inf) ->
  den (pushL cs L) z = cs *> den L z /\ (pushL cs L = [] -> z = 0inf).
Proof.
  intro Blank. induction cs as [|b cs [IH Rest]]; [split; auto|].
  change (den (pushn b 1 (pushL cs L)) z = b >> (cs *> den L z) /\
    (pushn b 1 (pushL cs L) = [] -> z = 0inf)).
  rewrite <- IH.
  destruct (pushL cs L) as [|[a n] t].
  - rewrite (Rest eq_refl). split; [exact (pushn_den b 1 [])|auto].
  - unfold pushn. destruct (sym_eqb b a) eqn:E; [apply sym_eqb_true in E; subst a|].
    + split; [cbn [den]; rewrite N2Nat.inj_add; reflexivity|discriminate].
    + split; [reflexivity|discriminate].
Qed.
Definition lstop (c : wcfg) : bool :=
  match c with (C, S0 :: _, S1, S0 :: _) => true | _ => false end.
Definition lcand (c : wcfg) : bool :=
  match c with (B, _, S0, S1 :: _) => true | _ => false end.
(* Remember the configuration as well as the time of the latest
   candidate. A failed search can then return it without replaying. *)
Fixpoint lsearch (fuel : nat) (c : wcfg) (i : nat) (best : option (wcfg * nat)) :=
  match fuel with
  | O => best
  | S f =>
    match wstep c with
    | None => best
    | Some d => if lstop d then Some (d, S i)
                else lsearch f d (S i) (if lcand d then Some (d, S i) else best)
    end
  end.
Lemma lsearch_sound l r start fuel :
  let reached := fun d n => wden l r start -[tm]->> n / wden l r d in
  let valid := fun best => match best with Some (d,n) => reached d n | None => True end in
  forall c i best, reached c i -> valid best -> valid (lsearch fuel c i best).
Proof.
  intros reached valid. induction fuel as [|f IH]; intros c i best R B; cbn [lsearch]; [exact B|].
  destruct (wstep c) as [d|] eqn:E; [|exact B].
  assert (D:reached d (S i)).
  { unfold reached. rewrite <- Nat.add_1_r. eapply multistep_trans; [exact R|].
    eapply multistep_S; [exact (wstep_sound l r c d E)|apply multistep_0]. }
  destruct (lstop d); [exact D|]. apply IH; [exact D|].
  destruct (lcand d); [exact D|exact B].
Qed.

(* The same local motion works with bare, left-framed or doubly
   framed tapes. A nonblank frame must stay outside the window. *)
Definition inside (bare : bool) (rest : list run) :=
  match rest with [] => bare | _ => true end.
Definition localMove (leftBare rightBare : bool) (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  let '(lw, Lr) := takeW NRW LL in
  let '(rw, Rr) := takeW NRW RR in
  if inside leftBare Lr && inside rightBare Rr then
    match lsearch LFUEL (q, lw, s, rw) 0 None with
    | Some ((q', lw', s', rw'), n) => Some ((q', pushL lw' Lr, s', pushL rw' Rr), N.of_nat n)
    | None => None
    end
  else None.
Definition readTails l r (c : rcfg) :=
  let '(q, LL, s, RR) := c in (q, (den LL l, s, den RR r)).
Lemma localMove_sound a b l r c c' k :
  (a=true -> l=0inf) -> (b=true -> r=0inf) -> localMove a b c = Some (c', k) ->
  LB (readTails l r c) (readTails l r c') k.
Proof.
  intros A B. destruct c as [[[q LL] s] RR]. unfold localMove.
  destruct (takeW NRW LL) as [lw Lr] eqn:EL. destruct (takeW NRW RR) as [rw Rr] eqn:ER.
  destruct (inside a Lr && inside b Rr) eqn:T; [|discriminate]. apply andb_prop in T as [TL TR].
  assert (L:Lr=[] -> l=0inf) by (intros ->; apply A; exact TL).
  assert (R:Rr=[] -> r=0inf) by (intros ->; apply B; exact TR).
  pose proof (lsearch_sound (den Lr l) (den Rr r) (q,lw,s,rw) LFUEL
    (q,lw,s,rw) 0 None (multistep_0 _ _) I) as Run.
  destruct (lsearch LFUEL (q,lw,s,rw) 0 None) as [[[[[q' lw'] s'] rw'] n]|]; [|discriminate].
  intro H. injection H as <- <-. exists n. split; [lia|].
  cbn [readTails]. rewrite (takeW_den _ _ _ _ _ EL L), (takeW_den _ _ _ _ _ ER R),
    (proj1 (pushL_den lw' _ _ L)), (proj1 (pushL_den rw' _ _ R)). exact Run.
Qed.
Definition chshape (c : rcfg) : bool :=
  match c with (C, (S0, _) :: _, S1, (S0, _) :: _) => true | _ => false end.
Definition try_loc (c : rcfg) : option (rcfg * N) :=
  let '(q, LL, s, RR) := c in
  if chshape c && (match at_lm9 c with Some _ => true | None => match lin3d1_sim6.walk_move6 c with Some _ => true | None => false end end)
  then None else
  localMove true true c.
Theorem try_loc_sound : MSound try_loc.
Proof.
  intros c c' k H. destruct c as [[[q LL] s] RR]. unfold try_loc in H.
  match type of H with (if ?b then _ else _) = _ => destruct b; [discriminate|] end.
  destruct c' as [[[q' LL'] s'] RR'].
  exact (localMove_sound true true 0inf 0inf _ _ _ (fun _=>eq_refl) (fun _=>eq_refl) H).
Qed.
