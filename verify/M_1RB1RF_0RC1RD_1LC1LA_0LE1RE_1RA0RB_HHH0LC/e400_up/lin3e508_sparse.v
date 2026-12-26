From Coq Require Import Arith List Lia NArith ZArith Bool.
From L3 Require Import lin3e503_price lin3e93_sweep lin3e508_dist lin3e508_bound.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma quad_growth e : (5<=e)%nat -> 120*Z.of_nat e<=p4 e.
Proof.
 intro H. induction H;[change (p4 5) with 1024;lia|rewrite quad_step;lia].
Qed.
Lemma pay_at y i e x : (2<=e<=2+i)%nat ->
 residue15 y e x -> (x= -32 \/ 0<=x) -> 2*x<=p4 e ->
 120*Z.of_nat (2+i)<=p4 e -> 0<=funds y 1 3 i.
Proof.
 intros [L U] A B C F. apply (dist_lower _ _ _ U).
 pose proof (dist_big _ _ _ L A B C). lia.
Qed.
Theorem sparse_credit y t k r a b P :
 (6<=t<=k)%nat -> (t<=r)%nat ->
 240*Z.of_nat r<=p4 t -> 120*Z.of_nat (2+P)<=p4 (k+r) ->
 0<=a -> 2*a<=p4 r ->
 0<=a+p4 k*b -> 2*(a+p4 k*b)<=p4 (k+r) ->
 residue15 y t (-32) -> residue15 y (k+r) (a+p4 k*b) ->
 solvent y 1 3 P.
Proof.
 intros T J R U A B C D X Z i I. set (w:=(2+i)%nat).
 destruct (le_dec w 4) as [E|E].
 { apply short_credit;[unfold w in E;lia|exact (keep15 y 4 t _ ltac:(lia) X)]. }
 destruct (le_dec w t) as [F|F].
 { apply (pay_at y i w (-32));try (unfold w in *;lia).
   + exact (keep15 _ _ _ _ F X).
   + pose proof (quad_pos w);lia.
   + apply quad_growth. lia. }
 destruct (le_dec w (2*r)) as [G|G].
 { apply (pay_at y i t (-32));try assumption;try (unfold w in *;lia).
 }
 destruct (le_dec w (k+r)) as [H|H].
 { assert (V:residue15 y k a) by (apply (shrink15 y k (k+r) a b);[lia|exact Z]).
   set (e:=Nat.min w k).
   assert (W:(r<=e /\ e<=w /\ e<=k /\ w<=2*e)%nat) by (unfold e;lia).
   apply (pay_at y i e a);try (unfold w in *;lia).
   + apply (keep15 _ _ _ _ (proj1 (proj2 (proj2 W))) V).
   + pose proof (quad_le r e ltac:(lia));lia.
   + destruct (le_dec w k).
     * unfold e. rewrite Nat.min_l by lia. apply quad_growth;lia.
     * unfold e in *. rewrite Nat.min_r by lia.
       assert (S:240*Z.of_nat k<=p4 k).
       { assert (L:forall x, (6<=x)%nat -> 240*Z.of_nat x<=p4 x).
         { intros x L. induction L;[change (p4 6) with 4096;lia|rewrite quad_step;lia]. }
         apply L;lia. }
       unfold w in *. lia. }
  apply (pay_at y i (k+r) (a+p4 k*b));try assumption;unfold w in *;lia.
Qed.
