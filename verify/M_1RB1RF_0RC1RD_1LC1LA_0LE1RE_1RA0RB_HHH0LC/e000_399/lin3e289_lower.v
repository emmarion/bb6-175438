From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e257_budget lin3e259_index.
Import ListNotations.
From L3 Require Import lin3e258_scale lin3e263_scheme lin3e283_age lin3e285_index lin3e257_jump lin3e287_feed lin3e287_test lin3e288_lifts lin3e288_class lin3e289_part.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque partial lower_cost.
Theorem lower_partial d e s r u z Q q F :
 LvD d -> LvD e -> fixedClass d -> ChD d e -> InvLd d s ->
 Firstd d r (rsOf s) -> betweenD d e s u -> dated (source z) Q (brief s) ->
 clockAt Q=0 -> regular d -> gates d -> affine_feed q d r F ->
 (lower_cost q d z Q F <-> partial d q r (brief s)) /\
 (partial d q r (brief s) -> affine_feed (q/4) e u (pass_up d z Q F)).
Proof.
 intros D E K J H R B A C W G M.
 pose proof (partial_row d e s r u _ Q q D E K J H R B A C W G) as T.
 rewrite (cost_equiv _ _ _ _ _ _ _ _ _ D E K J H R B A C M).
 split;[exact T|]. intro P.
 pose proof (proj2 T P) as V.
 assert (Bound:4*(q/4)<=q) by (pose proof (Nat.div_mod q 4 ltac:(lia));lia).
 apply (upper_feed d e s r u z Q (q/4) F D E K J H R B A C).
 - intros i I0. apply M. lia.
 - intros i I0. apply V. lia.
Qed.
Fixpoint synced n z Q q :=
 match n with
 | 0=>clockAt Q+q<4
 | S k=>ready_date z Q /\ synced k (over z) (age z Q) (q/4)
 end.
Fixpoint cost_at n (D:nat->ldat) z Q r v q {struct n} :=
 let d:=D 0 in
 match n with
 | 0=>maximum d q r v
 | S k=>partial d q r (start_fields d z Q r) /\
         cost_at k (fun i=>D (S i)) (over z) (age z Q) (first_input d z Q r) v (q/4)
 end.
Fixpoint result_at n (D:nat->ldat) z Q r v q {struct n} :=
 let d:=D 0 in
 match n with
 | 0=>snd (jumpR d r v q)
 | S k=>result_at k (fun i=>D (S i)) (over z) (age z Q) (first_input d z Q r) v (q/4)
 end.
