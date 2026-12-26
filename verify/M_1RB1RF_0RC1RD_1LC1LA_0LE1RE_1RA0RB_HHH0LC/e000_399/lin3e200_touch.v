From BusyCoq Require BB62 TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e96_ind.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e190_merge lin3e93_sweep lin3e197_turn lin3e197_dash lin3e197_span lin3e72_ind lin3e200_size lin3e112_join lin3e91_irr lin3e112_cls lin3e200_edge.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
