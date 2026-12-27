From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d28_to_d44_partial e48_to_e88_norm.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3e86_cells.
Import lin3r_rules lin3r_round lin3t_round lin3c3_cells lin3c3_marker lin3d28_dd lin3e50_btrain lin3e86_cells.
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
Lemma ep_oA l m K r : CBr l (S m :: K) [] ([1;0;1;1;0;0;0;0] *> r) -[tm]->* CHr l K (repeat Tp m ++ [Tp; T1; T0]) r.
Proof.
  unfold CBr, CHr. cbn [ls rs].
  change (ls l K <* [1]^^(S m) <* [0]) with ((ls l K <* [1]^^m) <* <[1;0]).
  eapply evstep_trans; [apply (c_oA (ls l K <* [1]^^m) r)|].
  change ([1;0;0;0;1;1;1;1;1;1] *> r) with ([1;0] *> [0;0;1;1;1;1;1;1] *> r).
  eapply evstep_trans; [apply desc|]. rewrite rs_repP. apply evstep_refl.
Qed.
Lemma ep_oC l m K r : CBr l (S m :: K) [] ([1;0;1;1;1;1;1;1;1;0;0;0;0] *> r) -[tm]->*
  CHr l K (repeat Tp m ++ [Tp; T1; T0; T0]) ([1;1] *> r).
Proof.
  unfold CBr, CHr. cbn [ls rs].
  change (ls l K <* [1]^^(S m) <* [0]) with ((ls l K <* [1]^^m) <* <[1;0]).
  eapply evstep_trans; [apply (c_oC (ls l K <* [1]^^m) r)|].
  change ([1;0;0;0;1;1;1;1;1;1;1;1;1;1;1] *> r) with ([1;0] *> [0;0;1;1;1;1;1;1;1;1;1;1;1] *> r).
  eapply evstep_trans; [apply desc|]. rewrite rs_repP. apply evstep_refl.
Qed.
Lemma hole_T0 l t L R r : CHr l (t :: L) (T0 :: R) r -[tm]->* CBr l (3 :: S t :: L) R r.
Proof. eapply evstep_trans; [apply st_holer|]. rewrite st_PT0r. apply st_T1r. Qed.
Lemma ep_oB l t L r : 2 <= t -> CBr l (t :: L) [] ([1;1;0;1;1] *> r) -[tm]->* CHr l L (repeat Tp (t - 2) ++ [T1]) ([0;0] *> r).
Proof.
  intro Ht. eapply evstep_trans; [exact (c_oB (ls l (t :: L)) r)|].
  change (ls l (t :: L) {{C}}> [1;0;0;0;0] *> r) with (CHr l (t :: L) [] ([0;0;0] *> r)).
  eapply evstep_trans; [apply st_holer|].
  change (CBr l (S t :: L) [Tp] ([0;0;0] *> r)) with (CBr l (S t :: L) [] ([0;0] *> [0;0] *> r)).
  replace (S t) with (3 + (t - 2)) by lia. apply st_turn_end.
Qed.
Lemma sw_T0 l L n : forall r, CBr l L (repeat T0 n) r -[tm]->* CBr l (repeat 2 n ++ L) [] r.
Proof.
  revert L. induction n as [|n IH]; intros L r; [apply evstep_refl|]. cbn [repeat].
  eapply evstep_trans; [apply st_T0r|]. replace (repeat 2 n ++ 2 :: L) with (repeat 2 (S n) ++ L) in IH.
  - cbn [repeat app]. specialize (IH (2 :: L) r).
    replace (2 :: repeat 2 n ++ L) with (repeat 2 n ++ 2 :: L); [exact IH|].
    clear. induction n; [reflexivity|]. cbn [repeat app]. rewrite IHn. reflexivity.
  - clear. induction n; [reflexivity|]. cbn [repeat app] in *. rewrite <- IHn. reflexivity.
Qed.
Lemma o1z_sound K o x l r : o1z K o = Some x -> let '(K', W', T', c, e, res) := x in
  CBr l K [] (tc t1 *> ocells o *> [S0]^^c *> r) -[tm]->* CHr l K' W' (tc T' *> after e res r) /\ sPO W'.
Proof.
  destruct o; cbn [o1z d1z option_map pushK app]; intro H; inversion H; subst; clear H.
  - split; [|eexists; right; reflexivity].
    change (tc t1 *> ocells ODd *> [S0]^^4 *> r) with (rs (repeat T0 4) ([1;0;1;1;0;0;0;0] *> r)).
    eapply evstep_trans; [apply (sw_T0 l K 4)|]. exact (ep_oA l (S O) (2 :: 2 :: 2 :: K) r).
  - split; [|eexists; right; reflexivity].
    change (tc t1 *> ocells ODd1 *> [S0]^^4 *> r) with (rs (repeat T0 2) ([1;0;1;1;0;0;0;0] *> r)).
    eapply evstep_trans; [apply (sw_T0 l K 2)|]. exact (ep_oA l (S O) (2 :: K) r).
  - split; [|eexists; right; reflexivity].
    change (tc t1 *> ocells ODb *> [S0]^^4 *> r) with (rs (repeat T0 2) ([1;0;1;1;1;1;1;1;1;0;0;0;0] *> r)).
    eapply evstep_trans; [apply (sw_T0 l K 2)|]. exact (ep_oC l (S O) (2 :: K) r).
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
Lemma o11_sound K g o x l r : Forall (le 2) K -> o11 K g o = Some x -> let '(K', W', T', c, e, res) := x in
  CBr l K [] (tc t11 *> [S0]^^g *> ocells o *> [S0]^^c *> r) -[tm]->* CHr l K' W' (tc T' *> after e res r) /\ sPO W'.
Proof.
  intros HF H. destruct o; try discriminate; destruct g as [|[|[|[|g]]]]; try discriminate; cbn [o11 d11 option_map pushK app] in H; inversion H; subst; clear H.
  - split; [|eexists; left; reflexivity].
    change (tc t11 *> [S0]^^O *> ocells ODd *> [S0]^^O *> r) with (rs (repeat T0 4) ([1;1;0;1;1] *> r)).
    eapply evstep_trans; [apply (sw_T0 l K 4)|]. exact (ep_oB l 2 (2 :: 2 :: 2 :: K) r ltac:(lia)).
  - split; [|eexists; right; reflexivity]. exact (c_m11_1 (ls l K) (ocells ODd1 *> r)).
  - split; [|eexists; right; reflexivity]. exact (c_d11_2 (ls l K) r).
  - split; [|eexists; right; reflexivity]. exact (c_d11_3 (ls l K) r).
  - split; [|eexists; right; reflexivity].
    change (tc t11 *> [S0]^^O *> ocells ODb *> [S0]^^O *> r) with (rs (repeat T0 2) ([1;1;0;1;1;1;1;1;1;1] *> r)).
    eapply evstep_trans; [apply (sw_T0 l K 2)|]. exact (c_oD (ls l (2 :: 2 :: K)) r).
  - split; [|eexists; right; reflexivity]. exact (c_m11_1 (ls l K) ([S0;S1;S1;S1;S1;S1;S1;S1] *> r)).
  - split; [|eexists; left; reflexivity].
    eapply evstep_trans; [exact (c_b11_2 (ls l K) ([0;0] *> r))|].
    eapply evstep_trans; [exact (hole_T0 l 3 (2 :: 6 :: K) [] ([1;0;0] *> r))|]. exact (st_turn1 l (4 :: 2 :: 6 :: K) O r).
  - split; [|eexists; left; reflexivity].
    eapply evstep_trans; [exact (c_b11_3 (ls l K) ([0;0] *> r))|].
    eapply evstep_trans; [exact (hole_T0 l 3 (2 :: 7 :: K) [] ([1;0;0] *> r))|]. exact (st_turn1 l (4 :: 2 :: 7 :: K) O r).
Qed.
Lemma o011_sound K g o x l r : o011 K g o = Some x -> let '(K', W', T', c, e, res) := x in
  CBr l K [] (tc t011 *> [S0]^^g *> ocells o *> [S0]^^c *> r) -[tm]->* CHr l K' W' (tc T' *> after e res r) /\ sPO W'.
Proof.
  intros H. destruct o; try discriminate; destruct g as [|[|[|[|g]]]]; try discriminate; cbn [o011 d011 option_map pushK app] in H; inversion H; subst; clear H.
  - split; [|eexists; left; reflexivity].
    change (tc t011 *> [S0]^^O *> ocells ODd *> [S0]^^O *> r) with (rs (T1 :: repeat T0 3) ([1;1;0;1;1] *> r)).
    eapply evstep_trans; [apply st_T1r|]. eapply evstep_trans; [apply (sw_T0 l (3 :: K) 3)|].
    exact (ep_oB l 2 (2 :: 2 :: 3 :: K) r ltac:(lia)).
  - split; [|eexists; right; reflexivity]. exact (c_m011_1 (ls l K) (ocells ODd1 *> r)).
  - split; [|eexists; right; reflexivity]. exact (c_d011_2 (ls l K) r).
  - split; [|eexists; right; reflexivity]. exact (c_d011_3 (ls l K) r).
  - split; [|eexists; right; reflexivity].
    change (tc t011 *> [S0]^^O *> ocells ODb *> [S0]^^O *> r) with (rs [T1; T0] ([1;1;0;1;1;1;1;1;1;1] *> r)).
    eapply evstep_trans; [apply st_T1r|]. eapply evstep_trans; [apply st_T0r|]. exact (c_oD (ls l (2 :: 3 :: K)) r).
  - split; [|eexists; right; reflexivity]. exact (c_m011_1 (ls l K) ([S0;S1;S1;S1;S1;S1;S1;S1] *> r)).
  - split; [|eexists; left; reflexivity].
    eapply evstep_trans; [exact (c_b011_2 (ls l K) ([0;0] *> r))|].
    eapply evstep_trans; [exact (hole_T0 l 3 (2 :: 7 :: K) [] ([1;0;0] *> r))|]. exact (st_turn1 l (4 :: 2 :: 7 :: K) O r).
  - split; [|eexists; left; reflexivity].
    eapply evstep_trans; [exact (c_b011_3 (ls l K) ([0;0] *> r))|].
    eapply evstep_trans; [exact (hole_T0 l 3 (2 :: 8 :: K) [] ([1;0;0] *> r))|]. exact (st_turn1 l (4 :: 2 :: 8 :: K) O r).
Qed.
Theorem oend_sound K T g o x l r : Forall (le 2) K -> oend K T g o = Some x -> let '(K', W', T', c, e, res) := x in
  CBr l K [] (tc T *> [S0]^^g *> ocells o *> [S0]^^c *> r) -[tm]->* CHr l K' W' (tc T' *> after e res r) /\ sPO W'.
Proof.
  intros HF H. destruct T; cbn [oend] in H; try discriminate.
  - exact (o1_sound K g o x l r H).
  - exact (o11_sound K g o x l r HF H).
  - exact (o011_sound K g o x l r H).
  - destruct K as [|[|[|[|t]]] K]; try discriminate. destruct K as [|s K'']; try discriminate.
    assert (HF' : Forall (le 2) (3 :: S s :: K'')).
    { inversion HF as [|? ? _ HF1]; subst. inversion HF1 as [|? ? Hs HF2]; subst. repeat constructor; try lia. exact HF2. }
    pose proof (o11_sound _ g o x l r HF' H) as S. destruct x as [[[[[K' W'] T'] c] e] res]. destruct S as [S1' S2]. split; [|exact S2].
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
  pose proof (oend_sound K T g o _ (base l0 (3 + n)) r (end_stack W K Hs) HO) as S. cbv beta iota in S. destruct S as [S1' S2].
  eapply evstep_trans; [exact S1'|]. exact (walk_soundr _ _ _ _ _ Hw S2).
Qed.
