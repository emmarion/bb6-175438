From BusyCoq Require BB62 Helper TM.
From L3 Require lin3s_coll lin3s_collision lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Definition D7 (V : list rt) (r : side) : side := [1;1;1;1;1;1;1] *> rs V r.
Definition dsweep (V : list rt) (Td : tailT) : option (list rt * tailT * nat) :=
  match sweepE [] V with
  | Turn K W' => match walk K W' with Some Y => Some (Y, Td, 0%nat) | None => None end
  | End K => match endT K Td with
             | Some (K', W', T', c) => match walk K' W' with Some Y => Some (Y, T', c) | None => None end
             | None => None
             end
  | Fail => None
  end.
Lemma walk_sPO K : forall W Y, walk K W = Some Y -> sPO W -> sPO Y.
Proof.
  induction K as [|t K IH]; intros W Y H HS; cbn [walk] in H.
  - inversion H; subst; exact HS.
  - destruct (2 <=? t); [|discriminate]. destruct (nz W); [|discriminate]. cbn in H.
    apply (IH _ _ H). apply rep_sPO.
Qed.
Theorem dsweep_sound V Td Y T' c l R : dsweep V Td = Some (Y, T', c) ->
  CBr l [] V (tc Td *> [0]^^c *> R) -[tm]->* CHr l [] Y (tc T' *> R) /\ sPO Y.
Proof.
  intro H. unfold dsweep in H.
  destruct (sweepE [] V) as [K W' | K |] eqn:Hs; [| |discriminate].
  - destruct (walk K W') as [Y'|] eqn:Hw; [|discriminate]. inversion H; subst.
    destruct (sweepE_turn V [] K W' l (tc T' *> [0]^^0 *> R) Hs) as [H1 H2].
    split; [|exact (walk_sPO _ _ _ Hw H2)].
    eapply evstep_trans; [exact H1|]. apply (walk_soundr _ _ _ _ _ Hw H2).
  - destruct (endT K Td) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    destruct (walk K' W') as [Y'|] eqn:Hw; [|discriminate]. inversion H; subst.
    destruct (endT_sound _ _ _ _ _ _ l R He) as [H1 H2].
    split; [|exact (walk_sPO _ _ _ Hw H2)].
    eapply evstep_trans; [apply (sweepE_end V [] K _ _ Hs)|].
    eapply evstep_trans; [exact H1|]. apply (walk_soundr _ _ _ _ _ Hw H2).
Qed.
Theorem child_birth l0 n V Td Y T' c R : dsweep V Td = Some (Y, T', c) ->
  base l0 n {{B}}> rs V (tc Td *> [0]^^c *> R) -[tm]->* cfgR l0 n Y (tc T' *> R).
Proof. intro H. exact (proj1 (dsweep_sound V Td Y T' c (base l0 n) R H)). Qed.
Inductive c7 := c7_e0 | c7_e1 | c7_e2 | c7_e3 | c7_1_1 | c7_1_3 | c7_11_2 | c7_11_3
              | c7_011_2 | c7_011_3 | c7_0011_2 | c7_0011_3.
Definition c7T (k : c7) : tailT :=
  match k with c7_e0 | c7_e1 | c7_e2 | c7_e3 => tE | c7_1_1 | c7_1_3 => t1 | c7_11_2 | c7_11_3 => t11
             | c7_011_2 | c7_011_3 => t011 | c7_0011_2 | c7_0011_3 => t0011 end.
Definition c7g (k : c7) : nat :=
  match k with c7_e0 => 0%nat | c7_e1 | c7_1_1 => 1%nat | c7_e2 | c7_11_2 | c7_011_2 | c7_0011_2 => 2%nat | _ => 3%nat end.
Definition c7P (k : c7) : list Sym :=
  match k with
  | c7_e0 => [0;1;1;0;1;1;0]
  | c7_e1 => [0;1;1;0;1;1;1;0]
  | c7_e2 => [1;0;1;1;1;0;1;1;0]
  | c7_e3 => [1;0;1;1;1;0;1;1;1;0]
  | c7_1_1 => [0;1;1;0;0;1;1;1;0]
  | c7_1_3 => [1;0;1;1;1;0;0;1;1;1;0]
  | c7_11_2 => [0;1;1;0;1;1;1;1;1;1;0]
  | c7_11_3 => [0;1;1;0;1;1;1;1;1;1;1;0]
  | c7_011_2 => [0;1;1;0;1;1;1;1;1;1;1;0]
  | c7_011_3 => [0;1;1;0;1;1;1;1;1;1;1;1;0]
  | c7_0011_2 => [1;0;1;1;1;0;1;1;1;1;1;1;0]
  | c7_0011_3 => [1;0;1;1;1;0;1;1;1;1;1;1;1;0]
  end.
Lemma j1_c7 k : forall l r,
  l <* <[0;1;1;0] {{B}}> tc (c7T k) *> [0]^^(c7g k) *> [1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->*
  base (l <* rev (c7P k)) 2 {{B}}> [0;1;1;1] *> r.
Proof.
  intros l r. destruct k.
  - exact (lin3s_coll.j1_te_g0 l r).
  - exact (lin3s_coll.j1_te_g1 l r).
  - exact (lin3s_coll.j1_te_g2 l r).
  - exact (lin3s_coll.j1_te_g3 l r).
  - exact (lin3s_coll.j1_t1_g1 l r).
  - exact (lin3s_coll.j1_t1_g3 l r).
  - exact (lin3s_coll.j1_t11_g2 l r).
  - exact (lin3s_coll.j1_t11_g3 l r).
  - exact (lin3s_coll.j1_t011_g2 l r).
  - exact (lin3s_coll.j1_t011_g3 l r).
  - exact (lin3s_coll.j1_t0011_g2 l r).
  - exact (lin3s_coll.j1_t0011_g3 l r).
Qed.
Theorem coll7_gen k l V1 Td Y T' c R : dsweep (T1 :: V1) Td = Some (Y, T', c) ->
  l <* <[0;1;1;0] {{B}}> tc (c7T k) *> [0]^^(c7g k) *> D7 (T1 :: V1) (tc Td *> [0]^^c *> R) -[tm]->*
  cfgR (l <* rev (c7P k)) 2 Y (tc T' *> R).
Proof.
  intro H. eapply evstep_trans.
  - exact (j1_c7 k l (rs V1 (tc Td *> [0]^^c *> R))).
  - exact (child_birth (l <* rev (c7P k)) 2 (T1 :: V1) Td Y T' c R H).
Qed.
Definition parentL (l0 : side) (n s : nat) (K : list nat) : side := ls (base l0 (3 + n)) K <* [1]^^s.
Lemma arrive' l0 n W s K R : lin3s_frame.psweep [3] W = Some (2 :: s :: K) ->
  cfgR l0 n (Tp :: T1 :: W) R -[tm]->+ parentL l0 n s K <* <[0;1;1;0] {{B}}> R.
Proof. intro H. exact (lin3s_collision.arrive l0 n W s K R H). Qed.
Theorem lin3c2_coll7 k l0 n W s K V1 Td Y T' c R : lin3s_frame.psweep [3] W = Some (2 :: s :: K) ->
  dsweep (T1 :: V1) Td = Some (Y, T', c) ->
  cfgR l0 n (Tp :: T1 :: W) (tc (c7T k) *> [0]^^(c7g k) *> D7 (T1 :: V1) (tc Td *> [0]^^c *> R)) -[tm]->+
  cfgR (parentL l0 n s K <* rev (c7P k)) 2 Y (tc T' *> R).
Proof.
  intros H1 H2. eapply progress_evstep_trans; [apply (arrive' _ _ _ _ _ _ H1)|]. apply coll7_gen. exact H2.
Qed.
Lemma walk_app K1 : forall K2 W, walk (K1 ++ K2) W = match walk K1 W with Some Y => walk K2 Y | None => None end.
Proof.
  induction K1 as [|t K1 IH]; intros K2 W; cbn [app walk]; [reflexivity|].
  destruct ((2 <=? t) && nz W); [apply IH | reflexivity].
Qed.
