From L3 Require lin3e257_counts lin3e257_free lin3e257_jump lin3e258_scale lin3e283_age lin3e283_scheme lin3e285_index lin3e287_feed lin3e289_split lin3e38_up lin3e41_tow lin3e467_orbit.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e257_counts lin3e257_free lin3e258_scale lin3e283_age lin3e257_jump.
From Coq Require Import String.
From L3 Require Import lin3e287_feed lin3e289_split lin3e285_index lin3e467_orbit lin3e283_scheme.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition visited d ds z Q q out :=
 exists s t r F h top final,
 TowD (d::ds) /\ fixedClass d /\ TInv (d::ds) (s::t) /\ Firstd d r (rsOf s) /\
 scheduled (d::ds) (s::t) z Q top /\ affine_feed q d r F /\
 payable_at q (d::ds) h z Q F top /\
 rows_at (d::ds) z (Q+q) (affineAt d r q) final=out.
Local Opaque affineAt lin3e257_forget.atR lin3e257_budget.betweenD lin3e259_origin.incoming lin3e259_origin.recover lin3e259_trail.rebuildOne lower_cost payable_at.
Theorem descend_visit d e ds z Q q a t :
 ready_date z Q -> age z (Q+q)=age z Q+q/4 ->
 visited d (e::ds) z Q q (a::t) -> visited e ds (over z) (age z Q) (q/4) t.
Proof.
 intros C Age (s & tail & r & F & h & top & final & D & K & T & R & [A B] & M & P & Eq).
 destruct tail as [|y ys];[contradiction|].
 destruct D as (D & J & E).
 destruct (link_exists _ _ _ _ _ _ J T) as (u & Link).
 destruct (proj1 (split_any q d e _ h z Q F top C) P) as [Price Next].
 pose proof (proj1 (cost_equiv _ _ _ _ _ z Q q F D (proj1 E) K J (proj1 T) R
   (proj1 Link) A (proj1 C) M) Price) as P0.
 pose proof (proj1 (orbit_end _ _ _ _ _ _ _ _ _ D (proj1 E) K J (proj1 T) R (proj1 Link) A
   (proj1 C) P0 eq_refl)) as Sent.
 assert (M1:affine_feed (q/4) e u (pass_up d z Q F)).
 { pose proof (Nat.div_mod q 4 ltac:(lia)).
   exact (upper_feed _ _ _ _ _ z Q (q/4) F D (proj1 E) K J (proj1 T) R (proj1 Link) A (proj1 C)
     (fun i H=>M i ltac:(lia)) (fun i H=>P0 i ltac:(lia))). }
 exists y,ys,u,(pass_up d z Q F). exists h,top,final.
 refine (conj E (conj (proj2 (proj2 (proj2 J))) (conj (proj2 (proj2 T))
   (conj (initial_first _ _ _ _ _ J Link) (conj B (conj M1 (conj Next _))))))).
 rewrite <-Age,<-Sent. exact (f_equal (@tl _) Eq).
Qed.
