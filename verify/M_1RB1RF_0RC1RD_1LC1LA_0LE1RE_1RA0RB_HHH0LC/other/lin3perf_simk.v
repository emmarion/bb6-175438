From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e0_sim lin3s11_tape lin3s13_ms48 lin3e46_kern lin3e25_sim.
From Coq Require Import List NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
(* lin3e25_sim.simB with the strict-friendly moves of lin3e46_kern: moveSLA holds unary fuel 2^40, which only lazy reduction survives. *)
Fixpoint simNK (lim : N) (n : nat) (sc : scfg) : option scfg :=
  match n with
  | O => Some sc
  | S n' => match moveSLAK lim sc with Some (_, (sc', _)) => simNK lim n' sc' | None => None end
  end.
Lemma simNK_eq lim n : forall sc, simNK lim n sc = simN lim n sc.
Proof.
  induction n as [|n IH]; intro sc; cbn [simNK simN]; [reflexivity|].
  rewrite moveSLAK_eq. destruct (moveSLA lim sc) as [[j [sc1 k]]|]; [apply IH|reflexivity].
Qed.
Definition simBK (lim : N) (n : nat) (c c' : rcfg) : bool :=
  match simNK lim n (c, []) with
  | Some (c1, []) => rcfg_eqb c1 c'
  | _ => false
  end.
Lemma simBK_eq lim n c c' : simBK lim n c c' = simB lim n c c'.
Proof. unfold simBK, simB. rewrite simNK_eq. reflexivity. Qed.
