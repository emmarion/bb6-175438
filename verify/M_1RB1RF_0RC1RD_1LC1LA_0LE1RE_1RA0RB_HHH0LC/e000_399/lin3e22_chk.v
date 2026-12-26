From L3 Require lin3e0_fastphi lin3m3_ovf.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3r20_round lin3s7_blk lin3e15_psi lin3e17_law lin3e22_climb lin3e22_fam.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Record lev := { EvF : Z; cwF : N; qKv : N; gBv : N; cOvv : N }.
Definition kOK (p : nat) (K : lev) : bool :=
  let wf := blkFast (S p) (lin3e0_fastphi.LpF (S p) - 3) in
  (Ev wf =? EvF K)%Z && (cellsW wf =? cwF K) &&
  (3 * Z.of_N (qKv K) =? 2 * 4 ^ Z.of_nat (S p) - 32 - 6 * Z.of_nat (p - 1))%Z &&
  (cellsW (blkFast (2 * p + 4) 0) =? gBv K) && (N.of_nat (lin3m3_ovf.cOvN (2 * p + 4)) =? cOvv K).
Definition EvEK (p : nat) (x : N) : Z :=
  ((7936 * 16 ^ Z.of_nat p - 480 * 4 ^ Z.of_nat p * Z.of_N (x + 2 * p4 (S p)) - 76) / 15)%Z.
Definition aK (p : nat) (K : lev) (x G : N) : Z :=
  (EvEK p x + 2 + Z.of_N (cwF K) + Z.of_N G + Z.of_N (qKv K) + 4 * Z.of_nat p + 24)%Z.
Definition gK (p : nat) (K : lev) (x g : N) : Z :=
  (Z.of_N g - 4 - (EvEK p x + 2 * Z.of_nat (2 * p + 4) + Z.of_N (gBv K)) - Z.of_N (cOvv K))%Z.
Lemma kOK_ok p K : kOK p K = true ->
  Ev (wFresh (S p)) = EvF K /\ (forall x G, aOf p x G = aK p K x G) /\ (forall x g, gOf p x g = gK p K x g).
Proof.
  unfold kOK. cbv zeta. rewrite !blkFast_eq, lin3e0_fastphi.LpF_eq. fold (wFresh (S p)). fold (gB (2 * p + 4) 0).
  intro H. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Z.eqb_eq in H1. apply N.eqb_eq in H2. apply Z.eqb_eq in H3. apply N.eqb_eq in H4. apply N.eqb_eq in H5. rewrite lin3m3_ovf.cOvN_eq in H5.
  split; [assumption|].
  assert (EQ : qK (p - 1) = qKv K).
  { pose proof (qK_closed (p - 1)) as E. destruct p as [|p].
    - change (Z.of_nat 1) with 1%Z in H3. change (Z.of_nat (0 - 1)) with 0%Z in H3. rewrite Z.pow_1_r in H3. lia.
    - replace (S p - 1)%nat with p in * by lia. lia. }
  split.
  - intros x G. unfold aOf, aK, EvEOf, EvEK. rewrite EQ. lia.
  - intros x g. unfold gOf, gK, lifeOf, EvEOf, EvEK. lia.
Qed.
