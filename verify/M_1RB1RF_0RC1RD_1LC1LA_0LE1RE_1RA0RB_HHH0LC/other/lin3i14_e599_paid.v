From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e525_relay lin3e546_cut lin3e548_count lin3e549_bounds lin3e571_last lin3e584_plan lin3e595_calls lin3e597_height lin3e599_pending lin3e599_stop lin3e91_chain lin3i14_e540_touch lin3i14_e582_visit lin3i14_e597_frame lin3i14_e599_pending lin3r_rules.
From Coq Require Import Arith Lia ZArith List NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e91_chain lin3e221_loop lin3i14_e540_touch lin3e549_bounds lin3e584_plan lin3i14_e597_frame lin3e597_height lin3e595_calls lin3e599_pending lin3i14_e599_pending.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP altitude contactHeight lin3e473_tower.height7.
From L3 Require Import lin3e599_stop.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e582_path.shortPath.
From L3 Require Import lin3i14_e582_visit lin3e571_last lin3e548_count lin3e546_cut lin3e525_relay.
Local Open Scope nat_scope.
Definition restored n I src :=
 let k:=level n in let e:=altitude k 1 in
 exists w dst,src -[tm]->+ dst /\ lastPrice e w /\
    stage n (Fb1R (S n)) I (S requestDate) false e w dst.
Theorem restore_request n I src :
 let k:=level n in fullEntry n I src -> altitude k 1+3<=I -> restored n I src.
Proof.
 intros k A L. pose proof (proj1 A) as N. assert (K:7<=k) by (unfold k,level;lia).
 destruct (pending_entry n I src A) as (j & x & J & X & D).
 pose proof (proj1 D) as C. change (askDate<x) in C.
 pose proof (proj2 (first_cost k)) as Cost.
 destruct (root_pending n I src j x askDate (contactHeight k) (altitude k 1) K X J D
    ltac:(lia)) as (z & w & c & Path & St & V).
 assert (Room:lin3e525_relay.roomAt n (callDate askDate)).
 { pose proof (lin3e595_calls.regular_limit k x (callDate askDate) K X ltac:(unfold callDate;lia)) as B.
   destruct (callDate askDate) as [|l] eqn:Q.
   - unfold callDate in Q. lia.
   - exact (proj2 (ceiling_count n l ltac:(fold k;lia) (prior_limit k l (S l) ltac:(lia) ltac:(lia) B))). }
 destruct (route_visit n (Fb1R (S n)) I (callDate askDate) true (contactHeight k) z false
    (altitude k 1) w c ltac:(fold k;lia) Room L V St) as (Price & dst & R & B).
 exists w,dst. exact (conj (progress_trans _ _ _ _ Path R) (conj (Price eq_refl eq_refl) B)).
Qed.
