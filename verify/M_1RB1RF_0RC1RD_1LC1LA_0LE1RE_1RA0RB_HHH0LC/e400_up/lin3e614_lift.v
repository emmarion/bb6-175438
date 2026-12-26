From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e595_calls lin3e223_place lin3e514_deficit lin3e540_touch lin3e549_bounds lin3e550_first lin3e551_gap lin3e555_age lin3e578_head lin3e578_idle lin3e583_call lin3e583_pass lin3e544_head lin3e558_idle.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque firstPrice rootShape rootStock restoredHead ageBase upperP atDate.
Definition resumeAt k u z :=
 rootShape k (launch u) z /\ rootStock k z /\ restoredHead k u z.
Theorem resume_calls k u x q z w :
 7<=k -> firstPrice k x -> u+q<=x -> resumeAt k u z ->
 routeActions (upstairs k) (ageBase k) u q false 0 (List.tl z) false 0 w ->
 exists s,routeActions (upperP k) (atDate k) (launch u) (3+4*q) false 0 z false 0 s /\
   rootCall k (u+q) s /\ List.tl s=w.
Proof.
 intros K X L (R & B & G) T.
 assert (J:launch u mod 4=0) by (unfold launch;rewrite Nat.mul_comm;apply Nat.mod_mul;lia).
 destruct (idle_path k (launch u) 3 z ltac:(lia) R
    (regular_limit k x (launch u+3) K X ltac:(unfold launch,callDate;lia)) ltac:(lia) B)
    as (y & H & C & Y & A).
 assert (Call:rootCall k u y) by (split;[exact C|exists z;exact (conj G Y)]).
 rewrite <-H in T.
 destruct (regular_calls k u q x false 0 y false 0 w K X L Call T) as (s & V & N).
 exists s. split;[|exact N].
 exact (route_join _ _ (launch u) 3 (4*q) _ _ _ _ _ _ _ _ _
   (route_prior _ _ _ _ _ _ _ _ _ _ (A false 0)) V).
Qed.
