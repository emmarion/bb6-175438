From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3e17_any lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e15_psi lin3e107_cons lin3e190_merge lin3e93_sweep lin3e106_ea.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition stopped1 q (V:Z) B X n h :=
  okG X /\ length X = q /\ ~ In pBp X /\
  (Ew X - Z.of_nat h = V)%Z /\ full K1 [0] X n h = B /\ h < 4.
Theorem edge_at q V B W n g :
  data K1 [0] q V B W n g -> (0 <= V)%Z ->
  exists X m h, stopped1 q V B X m h /\
  forall l r, packet K1 [0] W l n g r -[tm]->* packet K1 [0] X l m h r.
Proof.
  intros (Nw & H & L & D & E & F) A.
  destruct (settle K1 [0] W n g H Nw D) as (Y & t & b & O & _ & M & T & U & R).
  destruct (jumpK [0] ltac:(repeat constructor) t1 (or_intror eq_refl) Y (N.of_nat b)
    (ne_len W Y Nw M) ltac:(lia)) as (X & j & P & I & Q & C & J).
  rewrite Nat2N.id in J.
  set (h := N.to_nat (N.of_nat b mod 4)) in *.
  pose proof (N.mod_lt (N.of_nat b) 4 ltac:(lia)) as Ib.
  assert (Rx : forall l r, packet K1 [0] Y l t b r -[tm]->* packet K1 [0] X l (3*j+t) h r).
  { intros l r. exact (J l t r). }
  exists X,(3*j+t),h. split.
  - pose proof (conserve_K K1 [0] Y t ([S0]^^b) K1 [0] X (3*j+t) ([S0]^^h) Rx) as CX.
    rewrite !lin3e107_cons.len_p1 in CX.
    unfold stopped1, full in *. split; [exact (C O)|]. unfold h in *. repeat split; auto; lia.
  - intros. eapply evstep_trans; [apply R|apply Rx].
Qed.
