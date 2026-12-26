From BusyCoq Require Import Individual62.
From L3 Require Import lin3s11_tape lin3s11_frame lin3s11_chain.
From Coq Require Import List NArith.
Import ListNotations.
Definition unf (sc : scfg) : scfg :=
  let '(c, Z) := sc in match unfold1 Z with Some (rs, Z') => (appR c rs, Z') | None => (c, Z) end.
Lemma unf_sden sc : sden (unf sc) = sden sc.
Proof.
  destruct sc as [c Z]. unfold unf. destruct (unfold1 Z) as [[rs Z']|] eqn:E; [|reflexivity].
  symmetry. exact (sden_unfold c Z rs Z' E).
Qed.
Definition chainU (sc : scfg) : option (scfg * N) := try_chainS (unf (unf sc)).
Theorem chainU_sound : SMSound chainU.
Proof.
  intros sc sc' k H. unfold chainU in H. pose proof (try_chainS_sound _ _ _ H) as R. rewrite !unf_sden in R. exact R.
Qed.
