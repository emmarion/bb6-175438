From BusyCoq Require BB62 Helper TM.
From L3 Require lin3b2_rle lin3e0_fastphi lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s3_vdesc lin3d24_leftend lin3d38_level0 lin3e23_body lin3e50_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma c_deathV : forall l r,
  l <* <[1;1;0;0] {{C}}> [1;0; 0;0;1;1;1;1;1;1;1;1;1;1;1] *> [0]^^36 *> r -[tm]->*
  l {{C}}> [1;0] *> [0]^^31 *> [1;1;1;1;1;1; 0;0;0;0;0;0;1;1;1; 0;1;1;1; 1;1;1] *> r.
Proof. intros l r. cbn [lpow]. es' & l r. Qed.
Definition WdV : list rt := repeat Tp 31 ++ [T0; T0] ++ repeat Tp 5 ++ [T1; T1; T0].
Lemma deathV l0 r : cfgR l0 2 XVfin (tc TVfin *> [S0]^^36 *> r) -[tm]->* lin3w_wipe.CHr l0 [] WdV r.
Proof. exact (c_deathV l0 r). Qed.
Local Open Scope N_scope.
Definition tok (s n : N) : N := 6 + 3 * s + n.
Lemma tok_nat s n : N.to_nat (tok s n) = (6 + 3 * N.to_nat s + N.to_nat n)%nat.
Proof. unfold tok. lia. Qed.
Definition freeO (st : rst) (K : list N) : option (nat * N) :=
  match st with
  | (FVO P, s, n) =>
    if (Nat.leb 2 P && (1 <=? s) && (s <=? 2 * lin3e0_fastphi.LpF P) && forallb (N.leb 2) K)%bool
    then Some (P, tok s n) else None
  | _ => None
  end.
Definition toksO (P : nat) (m0 : N) (K : list N) : list nat := map N.to_nat (vKN 1 (P - 2)) ++ [2%nat; N.to_nat m0] ++ map N.to_nat K.
Lemma forallb_le2 K : forallb (N.leb 2) K = true -> Forall (le 2) (map N.to_nat K).
Proof.
  induction K as [|t K IH]; intro H; [constructor|]. cbn [forallb] in H. apply andb_prop in H as [H1 H2].
  apply N.leb_le in H1. cbn [map]. constructor; [lia|exact (IH H2)].
Qed.
Lemma vKN_ge2 k : forall p, Forall (le 2) (map N.to_nat (vKN p k)).
Proof.
  induction k as [|k IH]; intro p; [constructor|]. cbn [vKN map]. constructor; [cbv; lia|].
  constructor; [lia|apply IH].
Qed.
Lemma walk_out (A B : list nat) W : Forall (le 2) (A ++ B) -> lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr (ls 0inf (B ++ KA)) A W 0inf -[tm]->+ Barr0 (retS (A ++ B) (rs (tl0 W) 0inf)).
Proof.
  intros H1 H2. unfold lin3w_wipe.CHr. rewrite <- lin3s3_vdesc.ls_app4, app_assoc.
  exact (ret_run (A ++ B) W 0inf H1 H2).
Qed.
Lemma tailO (TK : list nat) (m : nat) (KK : list nat) : Forall (le 2) TK -> (2 <= m)%nat -> Forall (le 2) KK ->
  cfgR (ls (ls 0inf (KK ++ KA)) (TK ++ [2%nat; m])) 2 XVfin (tc TVfin *> 0inf) -[tm]->+
  Barr0 (retS (TK ++ [2%nat; m] ++ KK) (rs (tl0 WdV) 0inf)).
Proof.
  intros H1 H2 H3.
  replace (tc TVfin *> 0inf) with (tc TVfin *> [S0]^^36 *> 0inf) by (rewrite lin3b2_rle.zeros_inf; reflexivity).
  eapply evstep_progress_trans; [apply deathV|].
  rewrite <- lin3s3_vdesc.ls_app4, app_assoc.
  replace (TK ++ [2%nat; m] ++ KK) with ([] ++ (TK ++ [2%nat; m]) ++ KK) by (cbn [app]; rewrite <- app_assoc; reflexivity).
  apply walk_out; [|reflexivity].
  cbn [app]. rewrite <- app_assoc. apply Forall_app. split; [exact H1|]. constructor; [lia|]. constructor; [exact H2|exact H3].
Qed.
Theorem freeO_ok st K P m0 : freeO st K = Some (P, m0) ->
  rden st (ls 0inf (map N.to_nat K ++ KA)) 0inf -[tm]->+
  Barr0 (retS (toksO P m0 K) (rs (tl0 WdV) 0inf)).
Proof.
  destruct st as [[Fm s] n]. destruct Fm as [q T|q T|q|q]; cbn [freeO]; try discriminate.
  destruct (Nat.leb 2 q && (1 <=? s) && (s <=? 2 * lin3e0_fastphi.LpF q) && forallb (N.leb 2) K)%bool eqn:EC; [|discriminate].
  apply andb_prop in EC as [EC E4]. apply andb_prop in EC as [EC E3]. apply andb_prop in EC as [E1 E2].
  apply Nat.leb_le in E1. apply N.leb_le in E2, E3. rewrite lin3e0_fastphi.LpF_eq, LpN_eq in E3.
  intro H. injection H as <- <-.
  unfold rden. rewrite <- (N2Nat.id s) at 1 2. rewrite phiFN_eq. cbn [phiF].
  set (l0 := ls 0inf (map N.to_nat K ++ KA)).
  assert (EP : q = S (1 + (q - 2))) by lia.
  assert (Hs : (N.to_nat s <= 2 * Lp (S (1 + (q - 2))))%nat) by (rewrite <- EP; lia).
  destruct (vdesc (q - 2) 1 (N.to_nat s) l0 (N.to_nat n) (le_n 1) Hs) as (t & Ht & Hrun).
  rewrite <- EP in Hrun. unfold XV, TV in Hrun.
  destruct t as [|t]; [lia|]. apply multistep_progress in Hrun.
  eapply progress_trans; [exact Hrun|].
  fold (XV 1 (2 * Lp 1 - 2)) (TV 1 (2 * Lp 1 - 2)).
  pose proof XVfin_eq as EX. pose proof TVfin_eq as ET. unfold vfin in EX, ET. rewrite EX, ET.
  unfold toksO, l0.
  rewrite <- tok_nat.
  apply tailO; [apply vKN_ge2|rewrite tok_nat; lia|apply forallb_le2; exact E4].
Qed.
