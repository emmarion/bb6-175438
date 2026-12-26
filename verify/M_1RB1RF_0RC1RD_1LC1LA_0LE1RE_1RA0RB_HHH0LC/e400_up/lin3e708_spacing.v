From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3e83_law lin3e134_fast lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint spaced d n (ms:list (nat*option nat)) :=
 match ms with []=>True | (m,_)::tl=>m+d<=n /\ spaced 3 (m+1) tl end.
Lemma gen_space c p v : forall x a l,
 bracket c x a ->
 (forall d n,a+d<=n -> spaced d n (map fst l)) ->
 let out:=genR c p (x+8) v a (1021^Z.of_nat a) l in
 forall d n,final_count c x a v+d<=n -> spaced d n (map fst out).
Proof.
 induction v as [|v IH];intros x a l B H out;[exact H|].
 pose proof (next_bracket _ _ _ B) as J.
 set (j:=a+stride c x a) in *.
 assert (Q:a+4<=j<=a+5) by (unfold j,stride;destruct (_ <? _)%Z;lia).
 unfold out. cbn [genR final_count]. rewrite (choose _ _ _ J 8 a ltac:(lia)).
 apply IH;[exact J|]. intros d n D. cbn [map fst spaced].
 split;[exact D|apply H;lia].
Qed.
Theorem plan_space k y a v n :
 1<=a<8 -> bracket (cqK k) (start_at k y) a ->
 final_count (cqK k) (start_at k y) a v+2<=n ->
 spaced 2 n (plan k y v).
Proof.
 intros A B N. unfold plan,endW. cbn [genR].
 pose proof (choose _ _ _ B 8 0 ltac:(lia)) as T.
 change (1021^Z.of_nat 0)%Z with 1%Z in T. unfold start_at in *. rewrite T.
 refine (gen_space _ _ _ _ _ _ B _ 2 n N).
 intros d j J. cbn [spaced map fst]. auto.
Qed.
