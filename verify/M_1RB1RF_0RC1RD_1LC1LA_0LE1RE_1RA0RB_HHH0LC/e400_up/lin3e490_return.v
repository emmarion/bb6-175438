From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e203_ret lin3e359_stack lin3e359_end lin3e361_train lin3e361_zero lin3e9_inv lin3e480_early lin3e360_open lin3e358_entry lin3e361_end lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e485_same lin3e485_clock lin3e486_cross lin3e20_zone lin3e213_pair lin3e487_bound lin3e365_merge lin3e222_child lin3e222_values lin3e489_up lin3e365_start lin3e365_bound lin3e365_odd lin3e358_four lin3e368_regular lin3e473_tower lin3e480_parent lin3e490_anchor lin3e490_max lin3e490_ten lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition saved_return m Fb R d src :=
 let ka:=S m+2 in let p:=P0K ka in let q:=next_size p in
 let l:=from_index m Fb 12 in let g:=gap_at_six ka in let w:=reserve10 ka in
 exists v h c b, (p4 (S q)<=Z.of_nat v<=3*p4 (S q) /\ d-power q<=Z.of_nat h)%Z /\
 saved ka v c b /\
 let t:=remainE (PK ka) g b in let r:=suffix12 m R h in
 (p4 (sizeM ka)<=Z.of_nat (afterChild ka t)<=Z.of_nat v)%Z /\
 exists s n, childNumbers ka 10 3 w s n /\
 let dst:=ascent ka l (kept_at ka 10) s n t r in
 src -[tm]->+ dst /\
 oddStop (above ka) s n (N.of_nat (afterChild ka t)) (ls l (btoks (kept_at ka 10))) r dst.
Theorem return_stack m Fb R d src : 6<=S m+2 ->
 regular_stack m Fb R d src -> saved_return m Fb R d src.
Proof.
 intros K Start. set (ka:=S m+2) in *. assert (H:3<=ka) by lia.
 pose proof (proj1 (fits_open ka K)) as J.
 destruct (stack_budget m Fb R d src J Start) as (v & h & ((Lo & Hi) & Far) & Run).
 destruct (save_both m Fb R v h K Lo) as (c & b & X & Next).
 destruct (saved_merge m Fb R v h c b K X) as (W & rho & n & Paid & Step).
 fold ka in Lo,Hi,Far,X,W,Paid,Step.
 pose proof X as (_ & _ & _ & F & _ & _ & L).
 set (t:=remainE (PK ka) (gap_at_six ka) b) in *.
 assert (Y0:sizeE (PK ka)=sizeM ka) by (unfold sizeE,tailSize,sizeM,PEof;lia). rewrite Y0 in L.
 destruct (climb_fixed ka (from_index m Fb 12) (kept_at ka 10) t (suffix12 m R h) rho n K W Paid F L)
  as (G & s & z & Num & Up).
 pose proof (test_bound _ K F) as Limit.
 pose proof (proj2 (falls_all _ K F)) as Y.
 pose proof (saved_ceiling ka v c b H J X) as Room. fold t in Room.
 pose proof (available ka v H Hi) as U.
 exists v,h,c,b. split;[exact (conj (conj Lo Hi) Far)|]. split;[exact X|].
 split;[exact (conj G Room)|]. exists s,z. split;[exact Num|]. split.
 - eapply progress_trans;[exact Run|]. eapply progress_trans;[exact Next|].
   eapply progress_trans;[exact Step|exact Up].
 - apply (next_stop _ _ _ _ _ _ _ _ _ _ H Num (conj Y Limit)).
   rewrite nat_N_Z. exact (Z.le_trans _ _ _ Room U).
Qed.
Theorem regular_odd n gd R e :
 6<=level n ->
 throughD (level n) (depthD (level n))+3<=e ->
 room_after n gd (3*p4 e)%Z ->
 saved_return (S n) (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros K M D. destruct (budget_start _ _ (proj1 (enough_depth _ _ M))) as (A & B).
 pose proof (parent_here n gd R _ A D) as U.
 pose proof (regular_four_more _ _ _ _ _ (le_n_S 0 n (Nat.le_0_l n)) U) as V.
 exact (return_stack (S n) _ _ _ _ K
    (regular_stack_law _ _ _ _ _ (le_n_S 0 n (Nat.le_0_l n)) B V)).
Qed.
