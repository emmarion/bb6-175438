From L3 Require lin3e255_clock lin3e257_counts lin3e257_free lin3e257_jump lin3e258_scale lin3e259_linked lin3e263_age lin3e287_orbit lin3e295_lift lin3e38_up lin3e41_tow.
From L3 Require Import lin3e255_clock lin3e257_free lin3e259_linked lin3e257_counts lin3e258_scale lin3e287_orbit lin3e257_jump lin3e295_lift.
From Coq Require List. Import Coq.Lists.List.ListNotations.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e41_tow lin3e263_age.
Local Open Scope nat_scope.
Lemma top_unique d r u rs :
 length rs=1 -> Firstd d r rs -> Firstd d u rs -> r=u.
Proof.
 destruct rs;[discriminate|]. intros _ [_ [_ E]] [_ [_ F]]. exact (eq_trans E (eq_sym F)).
Qed.
Local Opaque lin3e259_origin.incoming affineAt lin3e257_budget.betweenD TInv.
Theorem three_counter d f g s t top r v mode Q (D:nat->ldat) :
 D 0=d -> D 1=f -> D 2=g ->
 TowD [d;f;g] -> fixedClass d -> TInv [d;f;g] [s;t;top] ->
 Firstd d r (rsOf s) -> Firstd g v (rsOf top) -> length (rsOf top)=1 ->
 digit s=0 -> digit t=0 ->
 length (rsOf s)=countAt mode Q ->
 length (rsOf t)=countAt (older mode) (upperTime mode Q) ->
 summit 2 D mode Q r 15=v.
Proof.
 intros <- <- <- L K T F V Len A B M N.
 pose proof (proj1 (proj2 L)) as J.
 pose proof (proj1 (proj2 (proj2 (proj2 L)))) as J1.
 destruct (link_exists _ _ _ _ _ _ J T) as (u & Init).
 destruct (link_exists _ _ _ _ _ _ J1 (proj2 (proj2 T))) as (x & Init1).
 pose proof (proj2 (linked_summary _ _ _ _ _ (proj1 L) K (proj1 Init) F)) as E.
 pose proof (proj2 (linked_summary _ _ _ _ _ (proj1 (proj2 (proj2 L))) (proj2 (proj2 (proj2 J)))
    (proj1 Init1) (initial_first _ _ _ _ _ J Init))) as E1.
 rewrite A,M in E. rewrite B,N in E1.
 cbn [summit]. unfold prior_income. rewrite E,E1.
 change (affineAt (D 2) x 0=v).
 rewrite affine_zero by exact (proj1 (proj2 (proj2 (proj2 (proj2 L))))).
 exact (top_unique _ _ _ _ Len (initial_first _ _ _ _ _ J1 Init1) V).
Qed.
