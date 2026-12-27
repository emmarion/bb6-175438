From L3 Require Import e110_to_h08_path e184_to_e227_upper e227_to_e335_child e252_to_e391_range e409_to_h50_bridge e476_to_e683_wake
 e491_to_e706_join e544_to_h24_row e558_to_h89_step e570_to_e617_path e586_to_e762_edge e74_to_e196_spill.
From BusyCoq Require TM.
From Coq Require Import Arith Lia ZArith List NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e221_loop.
Import lin3r_rules lin3e91_chain lin3e221_loop lin3e540_touch lin3e549_bounds lin3e584_plan lin3e597_frame lin3e597_height lin3e595_calls
 lin3e599_pending lin3e599_stop lin3e582_visit lin3e571_last lin3e548_count lin3e546_cut lin3e525_relay.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP altitude contactHeight lin3e227_relay.balanceAt lin3e582_path.shortPath.
Section Far. Context {ic:lin3e476_step.Far}.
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
 destruct (root_pending n I src j x askDate (contactHeight k) (altitude k 1) (PeanoNat.Nat.lt_le_incl _ _ K) X J D
    ltac:(lia)) as (z & w & c & Path & St & V).
 assert (Room:lin3e525_relay.roomAt n (callDate askDate)).
 { pose proof (lin3e595_calls.regular_limit k x (callDate askDate) (PeanoNat.Nat.lt_le_incl _ _ K) X ltac:(unfold callDate;lia)) as B.
   destruct (callDate askDate) as [|l] eqn:Q.
   - unfold callDate in Q. lia.
   - exact (proj2 (ceiling_count n l ltac:(fold k;lia) (prior_limit k l (S l) ltac:(lia) ltac:(lia) B))). }
 destruct (route_visit n (Fb1R (S n)) I (callDate askDate) true (contactHeight k) z false
    (altitude k 1) w c ltac:(fold k;lia) Room L V St) as (Price & dst & R & B).
 exists w,dst. exact (conj (progress_trans _ _ _ _ Path R) (conj (Price eq_refl eq_refl) B)).
Qed.
End Far.
