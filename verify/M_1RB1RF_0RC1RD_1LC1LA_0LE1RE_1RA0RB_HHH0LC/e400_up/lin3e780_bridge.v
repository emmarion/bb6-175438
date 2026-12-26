From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e570_row lin3e584_row lin3e584_plan lin3e584_space lin3e573_guard lin3e597_cut lin3e686_chain lin3e578_four lin3e687_row lin3e596_reserve lin3e602_seed lin3e223_place lin3e227_start lin3e476_step lin3e540_entry lin3e540_touch lin3e546_gate lin3e549_bounds lin3e550_first lin3e558_chain lin3e559_bill lin3e559_entry lin3e560_gap lin3e572_depth lin3e572_frame lin3e572_real lin3e578_head lin3e582_flow lin3e583_frame lin3e583_pass lin3e595_calls lin3e595_handoff lin3e602_plan lin3e551_gap lin3e578_gap lin3e614_lift lin3e779_root lin3e780_basis lin3e780_tip lin3e691_plan lin3e763_chain lin3e779_plan.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pricedRoute k j h p e D C g :=
 exists z w, routeActions (upperP k) (atDate k) 0 (callDate h) true
     (firstHeight k) (zStart k j) false p z /\
 routeAt (upperP k) (atDate k (callDate h)) false p z true e w /\
 cheapTip e w /\ ageReady k h D C g w.
Theorem priced_root D0 C g k j x h p e :
 7<=k -> firstPrice k x -> openingFour k j -> strongPrice (jump_at k) (firstToken k j) ->
 pricedPlan D0 C g (secondData k x) (firstSeed k j) h p e ->
 rootLimit k (callDate h) /\ pricedRoute k j h p e D0 C g.
Proof.
 intros K X O Y (Clock & L & t & u & A & V & N & Price & G). change (h<x) in L.
 destruct (regular_prefix k j K O (proj1 Y)) as (a & T & E).
 pose proof (proj2 (call_span _ _ _ _ _ _ O T)) as P.
 pose proof (from_schedule k 0 j _ _ _ ltac:(lia) P) as B.
 pose proof (route_second_path _ _ _ _ _ _ _ A) as Upper.
 rewrite <-E in Upper.
 destruct (regular_calls k 0 h x _ _ _ _ _ _ K X ltac:(lia) B Upper) as (z & D & J & Eq).
 rewrite Nat.add_0_l in J.
 cbv beta iota zeta delta [desc base secondData] in V,G.
 rewrite input_second,size_second in G.
 rewrite input_second,size_second,<-Eq in V.
 pose proof (lin3e595_calls.regular_limit k x (callDate h) K X ltac:(unfold callDate;lia)) as R.
 destruct (regular_accept _ _ _ _ _ _ _ _ K J R V) as (w & Step & Stock & W & Shape & Sent).
 split;[exact R|]. exists z,w. split.
 2:{ split;[exact Step|]. split.
    { unfold cheapTip. rewrite tip_tail,W;[exact Price|rewrite W;exact N]. }
    split;[exact Clock|]. intro v.
    assert (Rest:resumeAt k (S h) w).
    { replace (S (callDate h)) with (launch (S h)) in Shape by (unfold callDate,launch;lia).
      split;[exact Shape|]. split;[exact Stock|exact (gap_call k h z w ltac:(lia) J Sent)]. }
    destruct (resume_paid _ _ _ v Rest ltac:(rewrite W;exact N)) as (F & Y0).
    split;[exact F|]. rewrite Y0,W. exact (G v). }
 replace (callDate h) with (callDate 0+4*h) by (unfold callDate;lia).
 exact (route_join _ _ 0 (callDate 0) (4*h) _ _ _ _ _ _ _ _ _ (prefix_actions _ _ _ _ _ _ _ _ _ P) D).
Qed.
From L3 Require Import lin3e779_plan lin3e763_chain lin3e691_plan.
Local Open Scope nat_scope.
Theorem priced_plan n bare u f j c z :
 let k:=level n in let i:=reserve_at bare u in let h:=askOne z in
 7<=k -> z+6<=k -> measuredSeed n bare u f j c -> altitude k z+3<=i ->
 exists x,firstPrice k x /\ S h<=x /\ rootLimit k (driveDate z) /\
 pricedRoute k j h (altitude k z) (dbAt k z) (leaders k z)
          (dP (profile k z)) (rowIn (profile k z) (amount k z)).
Proof.
 intros k i h K L A C. destruct (reserve_prices k) as [M N].
 pose proof (altitude_mono k 0 z (Nat.le_0_l _)) as G.
 change (nextHeight k<=altitude k z) in G.
 destruct (seed_origin n bare u f j c K ltac:(fold k i;lia) A) as (O & B & x & X & R).
 fold k i in X,R.
 destruct (lin3e597_cut.regular_limit k x ltac:(lia) X) as (y & Y & _).
 destruct (priced_projection (dP (profile k z)) (rowIn (profile k z) (amount k z)) i
   (prependRows k x (fundedPlan k y)) (S (S z)) _
   (combined_links k i x y z K X Y L C) R) as (v & V & F).
 pose proof (F 0 _ _ _ (priced_row k x y z i v K X Y L V)) as P.
 rewrite app_nil_r,parents_eq in P.
 exists x. split;[exact X|]. split;[exact (proj1 (proj2 P))|].
 exact (priced_root _ _ _ k j x h _ _ K X O B P).
Qed.
