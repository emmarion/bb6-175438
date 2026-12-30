From L3 Require Import b2_to_s3_walk d25_to_s5_absorb e17_to_e54_endl r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3e86_cells.
Import lin3r_rules lin3r_round lin3t_round lin3d28_dd lin3e50_btrain lin3e86_cells.
From Coq Require Import List Arith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Inductive eobj := ODd | ODd1 | ODb | OD7.
Definition ocells (o : eobj) : list Sym :=
  match o with
  | ODd => Dd
  | ODd1 => [S1;S1;S1;S1;S1;S1;S0;S1;S1]
  | ODb => Db
  | OD7 => [S1;S1;S1;S1;S1;S1;S1]
  end.
Definition ores : Type := (list nat * list rt * tailT * nat * nat * option (eobj * nat))%type.
Definition after (e : nat) (res : option (eobj * nat)) (r : side) : side :=
  match res with None => [S0]^^e *> r | Some (o2, g2) => [S0]^^g2 *> ocells o2 *> r end.
Definition dres : Type := (list nat * list rt * tailT * nat * nat * option (eobj * nat))%type.
Definition pushK (K : list nat) (x : dres) : ores := let '(Dl, W', T', c, e, res) := x in (Dl ++ K, W', T', c, e, res).
Definition d1z (o : eobj) : option dres :=
  match o with
  | ODd => Some ([2; 2; 2], [Tp; Tp; T1; T0], tE, 4, O, None)
  | ODd1 => Some ([2], [Tp; Tp; T1; T0], tE, 4, O, None)
  | ODb => Some ([2], [Tp; Tp; T1; T0; T0], t11, 4, O, None)
  | OD7 => None
  end.
Definition o1z (K : list nat) (o : eobj) : option ores := option_map (pushK K) (d1z o).
Definition o1 (K : list nat) (g : nat) (o : eobj) : option ores :=
  match g with
  | O => o1z K o
  | S O => match o, K with
         | OD7, S m :: K' => Some (K', repeat Tp m ++ [Tp; T1; T0; T0], t11, 4, O, None)
         | _, _ => None
         end
  | 2 => match K with
         | 2 :: s :: K'' => o1z (3 :: S s :: K'') o
         | _ => None
         end
  | _ => None
  end.
Definition d11 (g : nat) (o : eobj) : option dres :=
  match o, g with
  | ODd, O => Some ([2; 2; 2], [T1], tE, O, 2, None)
  | ODd, S O => Some ([], [Tp; Tp; T1], t1, O, O, Some (ODd1, O))
  | ODd, 2 => Some ([2; 2; 2; 6], [Tp], t0011, 4, O, None)
  | ODd, 3 => Some ([2; 2; 2; 7], [Tp], t0011, 4, O, None)
  | ODb, O => Some ([2; 2], [Tp; Tp; T1], t11, O, O, None)
  | ODb, S O => Some ([], [Tp; Tp; T1], t1, O, O, Some (OD7, S O))
  | ODb, 2 => Some ([4; 2; 6], [T1], t1, 4, O, None)
  | ODb, 3 => Some ([4; 2; 7], [T1], t1, 4, O, None)
  | _, _ => None
  end.
Definition o11 (K : list nat) (g : nat) (o : eobj) : option ores := option_map (pushK K) (d11 g o).
Definition d011 (g : nat) (o : eobj) : option dres :=
  match o, g with
  | ODd, O => Some ([2; 2; 3], [T1], tE, O, 2, None)
  | ODd, S O => Some ([], [Tp; Tp; Tp; T1], t1, O, O, Some (ODd1, O))
  | ODd, 2 => Some ([2; 2; 2; 7], [Tp], t0011, 4, O, None)
  | ODd, 3 => Some ([2; 2; 2; 8], [Tp], t0011, 4, O, None)
  | ODb, O => Some ([2; 3], [Tp; Tp; T1], t11, O, O, None)
  | ODb, S O => Some ([], [Tp; Tp; Tp; T1], t1, O, O, Some (OD7, S O))
  | ODb, 2 => Some ([4; 2; 7], [T1], t1, 4, O, None)
  | ODb, 3 => Some ([4; 2; 8], [T1], t1, 4, O, None)
  | _, _ => None
  end.
Definition o011 (K : list nat) (g : nat) (o : eobj) : option ores := option_map (pushK K) (d011 g o).
Definition oend (K : list nat) (T : tailT) (g : nat) (o : eobj) : option ores :=
  match T with
  | tE => None
  | t1 => o1 K g o
  | t11 => o11 K g o
  | t011 => o011 K g o
  | t0011 => match K with 2 :: s :: K'' => o11 (3 :: S s :: K'') g o | _ => None end
  end.
Lemma ep_oC l m K r : CBr l (S m :: K) [] ([1;0;1;1;1;1;1;1;1;0;0;0;0] *> r) -[tm]->*
  CHr l K (repeat Tp m ++ [Tp; T1; T0; T0]) ([1;1] *> r).
Proof.
  unfold CBr, CHr. cbn [ls rs].
  change (ls l K <* [1]^^(S m) <* [0]) with ((ls l K <* [1]^^m) <* <[1;0]).
  eapply evstep_trans; [apply (c_oC (ls l K <* [1]^^m) r)|].
  change ([1;0;0;0;1;1;1;1;1;1;1;1;1;1;1] *> r) with ([1;0] *> [0;0;1;1;1;1;1;1;1;1;1;1;1] *> r).
  eapply evstep_trans; [apply desc|]. rewrite rs_repP. apply evstep_refl.
Qed.
(* With the incoming stack and the right context held fixed,
   each successful entry of the contact table specifies a finite
   machine run. Check those runs directly on their tape encodings. *)
Ltac object_run l K r :=
  split; [ | eexists; first [left; reflexivity | right; reflexivity] ];
  unfold CBr, CHr; cbn [ls rs];
  let L := fresh "L" in
  set (L := ls l K);
  cbv [after ocells Dd Db tc rc app lpow Str_app]; es' & L r.
Lemma o1z_sound K o x l r : o1z K o = Some x -> let '(K', W', T', c, e, res) := x in
  CBr l K [] (tc t1 *> ocells o *> [S0]^^c *> r) -[tm]->* CHr l K' W' (tc T' *> after e res r) /\ sPO W'.
Proof.
  destruct o; cbn [o1z d1z option_map pushK app]; intro H;
    inversion H; subst; object_run l K r.
Qed.
Lemma o1_sound K g o x l r : o1 K g o = Some x -> let '(K', W', T', c, e, res) := x in
  CBr l K [] (tc t1 *> [S0]^^g *> ocells o *> [S0]^^c *> r) -[tm]->* CHr l K' W' (tc T' *> after e res r) /\ sPO W'.
Proof.
  destruct g as [|[|[|g]]]; cbn [o1]; intro H; try discriminate.
  - exact (o1z_sound K o x l r H).
  - destruct o; try discriminate. destruct K as [|[|m] K']; try discriminate; inversion H; subst; clear H.
    split; [exact (ep_oC l m K' r)|]. destruct m; eexists; right; reflexivity.
  - destruct K as [|[|[|[|t]]] K]; try discriminate. destruct K as [|s K'']; try discriminate.
    pose proof (o1z_sound _ o x l r H) as S. destruct x as [[[[[K' W'] T'] c] e] res]. destruct S as [S1' S2]. split; [|exact S2].
    eapply evstep_trans; [|exact S1'].
    change (tc t1 *> [S0]^^2 *> ocells o *> [S0]^^c *> r) with ([1;0;0] *> ocells o *> [S0]^^c *> r).
    apply st_merge1.
Qed.
Lemma o11_sound K g o x l r : o11 K g o = Some x -> let '(K', W', T', c, e, res) := x in
  CBr l K [] (tc t11 *> [S0]^^g *> ocells o *> [S0]^^c *> r) -[tm]->* CHr l K' W' (tc T' *> after e res r) /\ sPO W'.
Proof.
  intro H. destruct o; destruct g as [|[|[|[|g]]]]; try discriminate;
    cbn [o11 d11 option_map pushK app] in H; inversion H; subst; object_run l K r.
Qed.
Lemma o011_sound K g o x l r : o011 K g o = Some x -> let '(K', W', T', c, e, res) := x in
  CBr l K [] (tc t011 *> [S0]^^g *> ocells o *> [S0]^^c *> r) -[tm]->* CHr l K' W' (tc T' *> after e res r) /\ sPO W'.
Proof.
  intro H. destruct o; destruct g as [|[|[|[|g]]]]; try discriminate;
    cbn [o011 d011 option_map pushK app] in H; inversion H; subst; object_run l K r.
Qed.
Theorem oend_sound K T g o x l r : oend K T g o = Some x -> let '(K', W', T', c, e, res) := x in
  CBr l K [] (tc T *> [S0]^^g *> ocells o *> [S0]^^c *> r) -[tm]->* CHr l K' W' (tc T' *> after e res r) /\ sPO W'.
Proof.
  intro H. destruct T; cbn [oend] in H; try discriminate.
  - exact (o1_sound K g o x l r H).
  - exact (o11_sound K g o x l r H).
  - exact (o011_sound K g o x l r H).
  - destruct K as [|[|[|[|t]]] K]; try discriminate. destruct K as [|s K'']; try discriminate.
    pose proof (o11_sound _ g o x l r H) as S. destruct x as [[[[[K' W'] T'] c] e] res]. destruct S as [S1' S2]. split; [|exact S2].
    eapply evstep_trans; [|exact S1'].
    change (tc t0011 *> [S0]^^g *> ocells o *> [S0]^^c *> r) with ([0;0] *> (tc t11 *> [S0]^^g *> ocells o *> [S0]^^c *> r)).
    apply st_merge_end.
Qed.
Definition ocontact (X : list rt) (T : tailT) (g : nat) (o : eobj) : option (list rt * tailT * nat * nat * option (eobj * nat)) :=
  match X with
  | Tp :: T1 :: W =>
    match sweepE [3] W with
    | End K => match oend K T g o with
               | Some (K', W', T', c, e, res) => match walk K' W' with Some Y => Some (Y, T', c, e, res) | None => None end
               | None => None
               end
    | _ => None
    end
  | _ => None
  end.
Theorem ocontact_sound X T g o Y T' c e res l0 n r : ocontact X T g o = Some (Y, T', c, e, res) ->
  cfgR l0 n X (tc T *> [S0]^^g *> ocells o *> [S0]^^c *> r) -[tm]->+ cfgR l0 (3 + n) Y (tc T' *> after e res r).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [ocontact] in H; try discriminate.
  destruct (sweepE [3] W) as [K0 W0 | K |] eqn:Hs; try discriminate.
  destruct (oend K T g o) as [[[[[[K' W'] T0'] c0] e0] res0]|] eqn:HO; [|discriminate].
  destruct (walk K' W') as [Y0|] eqn:Hw; [|discriminate]. inversion H; subst. clear H.
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [apply (sweepE_end W [3] K _ _ Hs)|].
  pose proof (oend_sound K T g o _ (base l0 (3 + n)) r HO) as S. cbv beta iota in S. destruct S as [S1' S2].
  eapply evstep_trans; [exact S1'|]. exact (walk_soundr _ _ _ _ _ Hw S2).
Qed.
