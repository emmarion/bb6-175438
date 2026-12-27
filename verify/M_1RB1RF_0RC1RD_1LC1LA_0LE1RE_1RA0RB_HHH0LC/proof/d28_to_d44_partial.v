(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c0_to_c0_closure.
From L3 Require lin3k_phi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3d28_dd.
Import lin3r_rules lin3r_round lin3t_round.
Lemma c_dd : forall l r, l <* <[0;1;1;0] {{B}}> [1;0;1;1;0;0;0;0] *> r -[tm]->*
                         l <* <[0] {{C}}> [1;0;0;0;0;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Definition Dd : list Sym := [S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S0;S1;S1].
Definition ddend (K : list nat) : option (list rt) :=
  match K with 2 :: s :: K' => walk (2 :: 2 :: 2 :: 3 :: S s :: K') [Tp; Tp; T1; T0] | _ => None end.
Definition ddcontact (X : list rt) : option (list rt) :=
  match X with
  | Tp :: T1 :: W => match sweepE [3] W with End K => ddend K | _ => None end
  | _ => None
  end.
Lemma ddend_sound K Y l r : ddend K = Some Y ->
  CBr l K [] ([1;0;0] *> Dd *> [0;0;0;0] *> r) -[tm]->* CHr l [] Y r.
Proof.
  intro H. destruct K as [|[|[|[|t]]] K]; try discriminate. destruct K as [|s K]; try discriminate.
  cbn [ddend] in H.
  eapply evstep_trans; [apply st_merge1|].
  change ([1] *> Dd *> [0;0;0;0] *> r) with (rs [T0;T0;T0;T0] ([1;0;1;1;0;0;0;0] *> r)).
  do 4 (eapply evstep_trans; [apply st_T0r|]).
  eapply evstep_trans; [|apply (walk_soundr _ _ _ _ _ H); eexists; right; reflexivity].
  unfold CBr, CHr. cbn [rs rc ls].
  change ((ls l (3 :: S s :: K) <* [1]^^2 <* [0]) <* [1]^^2 <* [0])
    with ((ls l (3 :: S s :: K) <* [1]^^2) <* <[0;1;1;0]).
  eapply evstep_trans; [apply c_dd|].
  cbn [ls]. apply evstep_refl.
Qed.
Theorem dd_sound X Y l0 n r : ddcontact X = Some Y ->
  cfgR l0 n X (tc t1 *> [0;0] *> Dd *> [0;0;0;0] *> r) -[tm]->+ cfgR l0 (3 + n) Y (tc tE *> r).
Proof.
  intro H. destruct X as [|[] [|[] W]]; cbn [ddcontact] in H; try discriminate.
  destruct (sweepE [3] W) as [K' W' | K |] eqn:Hs; try discriminate.
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [apply (sweepE_end W [3] K _ _ Hs)|].
  apply (ddend_sound K Y _ r H).
Qed.
End lin3d28_dd.

Module lin3d44_partial.
Import lin3k_phi.
Local Open Scope nat_scope.
Definition fresh (P : nat) : nat := 2 * Lp P - 2.
End lin3d44_partial.
