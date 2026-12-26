From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e223_place lin3e227_start lin3e476_step lin3e540_entry lin3e540_touch lin3e546_gate lin3e549_bounds lin3e550_first lin3e558_chain lin3e559_bill lin3e559_entry lin3e560_gap lin3e572_depth lin3e572_frame lin3e572_real lin3e578_head lin3e582_flow lin3e583_frame lin3e583_pass lin3e595_calls lin3e595_handoff lin3e691_lift lin3e221_loop lin3e602_plan lin3e602_seed lin3e583_depth lin3e601_depth.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition drivePlan k j Q p e :=
 exists z w,routeActions (upperP k) (atDate k) 0 Q true (firstHeight k) (zStart k j) false p z /\
 routeAt (upperP k) (atDate k Q) false p z true e w.
Theorem drive_plan k j x h p e :
 7<=k -> firstPrice k x -> openingFour k j -> strongPrice (jump_at k) (firstToken k j) ->
 pendingDrive (secondData k x) (firstSeed k j) h p e ->
 rootLimit k (callDate h) /\ drivePlan k j (callDate h) p e.
Proof.
 intros K X O Y (L & t & u & A & V). change (h<x) in L.
 destruct (regular_prefix k j K O (proj1 Y)) as (a & T & E).
 pose proof (proj2 (call_span _ _ _ _ _ _ O T)) as P.
 pose proof (from_schedule k 0 j _ _ _ ltac:(lia) P) as B.
 pose proof (route_second_path _ _ _ _ _ _ _ A) as Upper.
 rewrite <-E in Upper.
 destruct (regular_calls k 0 h x _ _ _ _ _ _ K X ltac:(lia) B Upper) as (z & D & J & Eq).
 rewrite Nat.add_0_l in J.
 cbv beta iota zeta delta [desc base secondData] in V.
 rewrite input_second,size_second,<-Eq in V.
 pose proof (lin3e595_calls.regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) as R.
 destruct (regular_accept _ _ _ _ _ _ _ _ K J R V) as (w & Step & _).
 split;[exact R|]. exists z,w. split;[|exact Step].
 replace (callDate h) with (callDate 0+4*h) by (unfold callDate;lia).
 exact (route_join _ _ 0 (callDate 0) (4*h) _ _ _ _ _ _ _ _ _ (prefix_actions _ _ _ _ _ _ _ _ _ P) D).
Qed.
Theorem drive_seed n bare u f j c :
 let k:=level n in let i:=reserve_at bare u in
 7<=k -> jump_at k+3<=i -> measuredSeed n bare u f j c ->
 exists x,firstPrice k x /\ forall (rows:nat->rowData) depth,
 rows 0=secondData k x ->
 (forall l,l<depth -> routeLink i (rows l) (rows (S l))) ->
 exists v,routeFrom (rows depth) i v /\ forall q p e,
 pendingDrive (rows depth) v q p e ->
 rootLimit k (returnDate depth q) /\ drivePlan k j (returnDate depth q) p e.
Proof.
 intros k i K J S0.
 destruct (seed_origin n bare u f j c K J S0) as (O & B & x & X & A).
 exists x. split;[exact X|]. intros rows depth E L.
 fold k in A. rewrite <-E in A.
 destruct (drive_projection _ _ _ _ L A) as (v & V & F).
 exists v. split;[exact V|]. intros q p e D.
 specialize (F q p e D). rewrite E in F.
 exact (drive_plan k j x _ p e K X O B F).
Qed.
