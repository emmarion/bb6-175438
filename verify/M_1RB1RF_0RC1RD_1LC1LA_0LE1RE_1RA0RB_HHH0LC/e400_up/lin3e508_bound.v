From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e503_price lin3e93_sweep lin3e508_dist.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition residue15 y e x := exists z, 15*Z.of_N y=x+p4 e*z.
Lemma shrink15 y e f x a : (e<=f)%nat ->
 residue15 y f (x+p4 e*a) -> residue15 y e x.
Proof.
 intros E [z H]. exists (a+p4 (f-e)*z).
 replace (p4 f) with (p4 e*p4 (f-e)) in H
   by (rewrite <-quad_plus;f_equal;lia).
 rewrite H. ring.
Qed.
Lemma keep15 y e f x : (e<=f)%nat -> residue15 y f x -> residue15 y e x.
Proof.
 intros E H. apply (shrink15 y e f x 0 E). rewrite Z.mul_0_r,Z.add_0_r. exact H.
Qed.
Lemma dist_mod y e x : residue15 y e x ->
 0<distance y e /\ exists v,15*distance y e+x=p4 e*v.
Proof.
 intros [z H]. unfold distance. pose proof (quad_pos e).
 split;[pose proof (Z.mod_pos_bound (Z.of_N y) (p4 e) ltac:(lia));lia|].
 exists (15+15*(Z.of_N y/p4 e)-z). rewrite Z.mod_eq by lia.
 ring_simplify. lia.
Qed.
Lemma dist_big y e x : (2<=e)%nat -> residue15 y e x ->
 (x= -32 \/ 0<=x) -> 2*x<=p4 e -> p4 e<=30*distance y e.
Proof.
 intros E H B C. destruct (dist_mod _ _ _ H) as [D [v V]].
 assert (P:0<15*distance y e+x).
 { destruct B as [->|B];[|lia].
   destruct e as [|[|e]];try lia. rewrite !quad_step in V.
   set (z:=p4 e*v). replace (4*(4*p4 e)*v) with (16*z) in V by (unfold z;ring).
   lia. }
 pose proof (quad_pos e). assert (1<=v) by nia. nia.
Qed.
Lemma short_credit y i : (i<=2)%nat -> residue15 y 4 (-32) ->
 0<=funds y 1 3 i.
Proof.
 intros I H. apply (dist_lower y i (2+i) (le_n _)).
 destruct (dist_mod _ _ _ (keep15 y (2+i) 4 _ ltac:(lia) H)) as (D & v & V).
 destruct i as [|[|[|i]]];try lia.
 all: cbn [Nat.add] in *.
 all: first [change (p4 2) with 16 in V|idtac].
 all: try change (p4 3) with 64 in V.
 all: try change (p4 4) with 256 in V.
 all: lia.
Qed.
