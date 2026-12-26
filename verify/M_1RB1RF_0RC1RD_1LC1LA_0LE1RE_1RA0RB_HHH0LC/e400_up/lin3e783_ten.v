From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e41_tow lin3e584_row lin3e637_credit lin3e637_depth lin3e637_iterate lin3e640_last lin3e642_clock lin3e756_wide lin3e762_edge lin3e781_cap lin3e781_clock lin3e781_domain lin3e781_fields lin3e781_handoff lin3e781_test lin3e782_ten lin3e783_fund lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e41_tow lin3e221_loop lin3e584_row lin3e756_wide lin3e637_credit lin3e781_clock lin3e781_domain lin3e781_fields lin3e781_test lin3e782_ten lin3e781_handoff lin3e783_fund lin3e781_cap lin3e637_depth lin3e637_iterate lin3e642_clock lin3e640_last lin3e762_edge.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount profile dP lin3e617_path.clockAt lin3e570_slots.keptAt.
Theorem first_test k z :
 7<=k -> z+6<=k -> priorTest k z.
Proof.
 intros K H. apply (proj1 (admission_iff k z K H)).
 destruct (Nat.eq_dec k (z+6)) as [L|L].
 - exact (prior_guard _ _ K H (or_introl (cap_aligned _ _ L))).
 - exact (proj1 (prior_service k z (k-7-z) ltac:(lia))).
Qed.
Theorem below_cap n t u g r z src a :
 let k:=level n in Wide n t u g r z Early src ->
 z+a+7=k ->
 exists dst,src -[tm]->+ dst /\ earlyTen n z a dst.
Proof.
 intros k W E. assert (K:7<=k) by lia.
 destruct (early_handoff n t u g r z src W (or_intror (first_test k z K ltac:(lia))))
   as [(c & j & Run & _ & Move & _ & R & w & Tail & Ready & Start) Calls].
 fold k in Calls,Ready,Tail. specialize (Calls ltac:(lia)).
 replace (k-7-z) with a in Calls by lia.
 pose proof (trim_visits _ _ _ _ _ _ _ Calls) as Visit.
 rewrite <-left_clock in Visit.
 destruct (prior_service k z a E) as (_ & Fund & Bill & Last).
 set (b:=k-a).
 assert (H0:readyChild (profile k (S z)) (prior k z) (markerKind t)
   (markerWidth k z t u) (a+b) w) by (replace (a+b) with k by (unfold b;lia);exact Ready).
 destruct (depth_run n (profile k) (S z) (prior k z) a 10 _ _ (earlyClock n z)
    (markerKind t) (markerWidth k z t u) b R w j ltac:(lia) Fund Visit H0 Tail Start)
    as (V & s & p & Rt & l & m & _ & U & H & Path & _ & End).
 set (d:=profile k (S z+a)).
 destruct (both_regular k (S z+a) K) as [G RC].
 assert (L:8<=dP d) by (fold d in G;pose proof (proj1 (proj1 G));lia).
 destruct (terminal_row d (finalPrice (profile k) (S z) (prior k z) a) n _ _ _ s p _ Rt l m
    L G RC Bill Last V H U End) as (rho & v & R1 & dst & y & Digit & Band & Rear & Out & Z0).
 exists dst. split.
 - exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run Move) (evstep_progress_trans _ _ _ _ Path Out)).
 - exists s,p,rho,v,R1,y. exact (conj Digit (conj Band (conj Rear Z0))).
Qed.
Definition earlyTarget n t u z dst :=
 let k:=level n in
 if Nat.eq_dec k (z+6) then capTen n t u z dst else earlyTen n z (k-7-z) dst.
