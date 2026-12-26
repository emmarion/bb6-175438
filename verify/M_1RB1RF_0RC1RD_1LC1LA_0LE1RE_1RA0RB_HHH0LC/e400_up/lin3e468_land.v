From L3 Require lin3e257_budget lin3e257_counts lin3e263_scheme lin3e283_age lin3e283_scheme lin3e285_index lin3e287_feed lin3e289_split lin3e336_rows lin3e346_reset lin3e41_tow lin3e42_fast lin3e467_orbit lin3e468_reset lin3e468_visit.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_counts lin3e263_scheme lin3e283_age.
From Coq Require Import String.
From L3 Require Import lin3e336_rows lin3e42_fast lin3e346_reset lin3e287_feed lin3e289_split lin3e285_index lin3e467_orbit lin3e283_scheme lin3e468_visit lin3e468_reset.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e257_jump.affineAt lin3e257_forget.atR betweenD lin3e259_origin.incoming lin3e259_origin.recover lin3e259_trail.rebuildOne lower_cost payable_at Reserve.
Theorem landed_visit d e ds z Q q j a rest :
 ready_date z Q -> RegA (dP d) -> residues d -> q=4*j+4 ->
 visited d (e::ds) z Q q (a::rest) -> Reserve (dP d) (brief a).
Proof.
 intros C Reg Res N (s & tail & r & F & h & top & final & D & K & T & R & [A B] & M & P & Eq).
 destruct tail as [|y ys];[contradiction|].
 destruct D as (D & J & E).
 destruct (link_exists _ _ _ _ _ _ J T) as (u & Link).
 destruct (proj1 (split_any q d e _ h z Q F top C) P) as [Price Next].
 pose proof (proj1 (cost_equiv _ _ _ _ _ z Q q F D (proj1 E) K J (proj1 T) R
   (proj1 Link) A (proj1 C) M) Price) as P0.
 pose proof (proj2 (orbit_end _ _ _ _ _ _ _ _ _ D (proj1 E) K J (proj1 T) R (proj1 Link) A
   (proj1 C) P0 eq_refl)) as Land.
 pose proof (orbit_reserve _ _ _ _ _ _ _ _ j D (proj1 E) K J (proj1 T) R (proj1 Link) A
   (proj1 C) P0 Reg Res N) as H.
 rewrite <-Land in H.
 cbn [rows_at valueAt] in Eq. injection Eq as E1 _. rewrite <-E1. exact H.
Qed.
Theorem through_two d e f g z Q q j s t a rest :
 ready_date z Q -> age z (Q+q)=age z Q+q/4 ->
 ready_date (over z) (age z Q) ->
 age (over z) (age z Q+q/4)=age (over z) (age z Q)+q/4/4 ->
 ready_date (over (over z)) (age (over z) (age z Q)) ->
 RegA (dP f) -> residues f -> q/4/4=4*j+4 ->
 visited d [e;f;g] z Q q (s::t::a::rest) -> Reserve (dP f) (brief a).
Proof.
 intros C A B E F Reg Res N H.
 exact (landed_visit _ _ _ _ _ _ j _ _ F Reg Res N
   (descend_visit _ _ _ _ _ _ _ _ B E (descend_visit _ _ _ _ _ _ _ _ C A H))).
Qed.
