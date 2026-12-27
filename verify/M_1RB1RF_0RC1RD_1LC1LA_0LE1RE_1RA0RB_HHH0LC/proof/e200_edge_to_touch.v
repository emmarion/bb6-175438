(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c0_to_c0_closure e101_to_e121_lev e106_to_e194_cut e12_to_e17_bval e131_to_e197_turn e197_bounds_to_dash e197_to_e213_contact
 e72_to_e76_stop e74_to_e196_spill e76_to_e121_irr e84_to_zq_form e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e200_edge.
Import lin3r_rules lin3t_round lin3k_phi lin3e17_any lin3e107_cfold lin3e15_psi lin3e107_cons lin3e190_merge lin3e93_sweep lin3e106_ea.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
End lin3e200_edge.

Module lin3e200_touch.
Import lin3r_rules lin3e35_kap lin3e96_ind lin3e17_val lin3e190_merge lin3e93_sweep lin3e197_turn lin3e197_dash lin3e197_span lin3e72_ind
 lin3e200_size lin3e112_join lin3e91_irr lin3e112_cls lin3e200_edge.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition at_irr n G gd := stopped1 (wide (P0K (S (S n)+2)))
  (afterE (P0K (S (S n)+2)) G-Z.of_nat gd)%Z (span (P0K (S (S n)+2)) G+gd).
Lemma short_run n Fb1 G gd W j :
 Nat.even n=false ->
 let p:=P0K (S (S n)+2) in permit p G -> out_spec p G W j ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n Fb1)) (dtsN (S (qE n))) ->
 exists X m h, at_irr n G gd X m h /\
  forall l r, packet K1 [0] W l j gd r -[tm]->* packet K1 [0] X l m h r.
Proof.
 intros E p H (L & V & B) A.
 destruct (short_irr n Fb1 G gd E H A) as [R I].
 pose proof (proj1 (facts n)) as X. fold p in R,I.
 unfold at_irr. fold p.
 apply edge_at;[|lia].
 split; [intro D;rewrite D in L;cbn [length] in L;unfold wide in L;lia|].
 split; [reflexivity|]. split;[exact L|]. split.
 - unfold room. rewrite L. split;[exact R|rewrite V;apply wide_floor,H].
 - unfold full. rewrite V,B. auto.
Qed.
End lin3e200_touch.
