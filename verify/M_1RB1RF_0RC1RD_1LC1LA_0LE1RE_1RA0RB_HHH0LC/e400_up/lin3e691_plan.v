From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e227_start lin3e476_step lin3e525_depth lin3e540_entry lin3e540_touch lin3e546_gate lin3e548_count lin3e573_guard lin3e578_four lin3e582_flow lin3e584_plan lin3e584_space lin3e596_reserve lin3e597_cut lin3e601_depth lin3e602_drive lin3e602_seed lin3e606_gate lin3e606_run lin3e607_prefix lin3e686_chain lin3e687_row lin3e691_leaf lin3e691_root lin3e91_chain lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e476_step lin3e584_plan lin3e584_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K altitude amount lin3e642_pay.visits_left.
From L3 Require Import lin3e573_guard lin3e597_cut lin3e686_chain lin3e578_four lin3e525_depth lin3e546_gate lin3e548_count lin3e596_reserve lin3e601_depth lin3e602_seed lin3e606_gate lin3e607_prefix lin3e687_row.
Local Open Scope nat_scope.
Local Opaque rootLimit measuredSeed LevelInv.
From L3 Require Import lin3e582_flow lin3e540_entry lin3e91_chain lin3e223_place lin3e540_touch lin3e227_start lin3e691_root lin3e691_leaf lin3e602_drive lin3e606_run lin3e596_reserve.
Local Open Scope nat_scope.
Definition driveDate z := returnDate (S (S z)) 0.
Theorem drive_at n bare u f j c z :
 let k:=level n in let i:=reserve_at bare u in
 7<=k -> z+6<=k -> measuredSeed n bare u f j c -> altitude k z+3<=i ->
 rootLimit k (driveDate z) /\ drivePlan k j (driveDate z) (altitude k z) (dbAt k z).
Proof.
 intros k i K L A C. destruct (reserve_prices k) as [M N].
 pose proof (altitude_mono k 0 z (Nat.le_0_l _)) as G.
 change (nextHeight k<=altitude k z) in G.
 destruct (drive_seed n bare u f j c K ltac:(fold k i;lia) A) as (x & X & D).
 fold k i in X,D.
 destruct (regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (D (prependRows k x (fundedPlan k y)) (S (S z)) eq_refl
   (combined_links k i x y z K X Y L C)) as (v & R & F).
 exact (F 0 _ _ (drive_row k x y z i v K X Y L R)).
Qed.
Theorem before_drive n bare u gd rho src z :
 let k:=level n in let Q:=driveDate z in let p:=altitude k z in
 LevelInv n bare u gd rho src -> z+6<=k -> p+3<=reserve_at bare u ->
 rootLimit k Q /\ exists f s w t,f<=gd /\ f mod 4=rho /\ src -[tm]->+ s /\
 measured n (Fb1R (S n)) bare u f Q false p w s /\
 routeAt (upperP k) (atDate k Q) false p w true (dbAt k z) t.
Proof.
 intros k Q p A L Cap.
 destruct (marked_opening _ _ _ _ _ _ A) as (g & j & c & U & E & P & M).
 assert (K:7<=k) by (unfold k,level;pose proof (proj1 A);lia).
 destruct (drive_at n bare u g j c z K L M Cap) as (B & w & t & D & V).
 pose proof (proj2 (ceiling_count n Q ltac:(fold k;lia) B)) as Room.
 destruct (marked_run n (Fb1R (S n)) bare u g 0 Q true (firstHeight k) (zStart k j)
   false p w c (fun _=>earlier_room n (0+Q-1) (S Q) ltac:(lia) Room) Cap D (proj2 M))
    as (f & s & F & R & Path & T).
 split;[exact B|]. exists f,s,w,t.
 exact (conj (Nat.le_trans _ _ _ F U) (conj (eq_trans R E)
    (conj (progress_evstep_trans _ _ _ _ P Path) (conj T V)))).
Qed.
