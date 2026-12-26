From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Lemma endT_t1 K : endT K t1 = match endT K tE with Some (K', W', _, c) => Some (K', W', t1, c) | None => None end /\
  (forall K' W' T' c, endT K tE = Some (K', W', T', c) -> T' = tE).
Proof.
  split.
  - destruct K as [|t K]; [reflexivity|]. cbn [endT].
    destruct (3 <=? t); [reflexivity|]. destruct (t =? 2); [|reflexivity]. destruct K; reflexivity.
  - intros K' W' T' c H. destruct K as [|t K]; [discriminate|]. cbn [endT] in H.
    destruct (3 <=? t); [inversion H; reflexivity|]. destruct (t =? 2); [|discriminate].
    destruct K; [discriminate|]. inversion H; reflexivity.
Qed.
Theorem roundT_t1_tE X Y T' c : roundT X tE = Some (Y, T', c) -> T' = tE /\ roundT X t1 = Some (Y, t1, c).
Proof.
  intro H.
  destruct X as [|[] [|[] W]]; cbn [roundT] in H |- *; try discriminate.
  destruct (sweepE [3] W) as [K W' | K |].
  - destruct (walk K W'); inversion H; subst. auto.
  - destruct (endT_t1 K) as [E1 E2]. rewrite E1.
    destruct (endT K tE) as [[[[K' W'] T''] c']|] eqn:He; [|discriminate].
    pose proof (E2 _ _ _ _ eq_refl) as ->.
    destruct (walk K' W'); inversion H; subst. auto.
  - discriminate.
Qed.
