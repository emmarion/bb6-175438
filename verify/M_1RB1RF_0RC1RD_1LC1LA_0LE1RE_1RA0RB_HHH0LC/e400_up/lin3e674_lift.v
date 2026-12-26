From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_core lin3e566_stream lin3e570_block lin3e570_chain lin3e570_ready lin3e570_row lin3e583_block lin3e583_chain lin3e583_pass lin3e617_path lin3e672_lean lin3e674_pass.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma walking_parent d r h z Rt Tail t v :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z t ->
 walks (Pnx (dP d)) (childClock d r h) t Rt v Tail ->
 exists s w,routeActions (dP d) (rowIn d r) (thirdDate h) 3 false 0 z false 0 s /\
   walks (dP d) (rowIn d r (thirdDate h+3)) s Rt w Tail /\
   overRow d r (S h) w v.
Proof.
 intros R F T V. unfold overRow in T |- *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 destruct (walk_four d r (localDate (S h)) (rowGap d r h) z Rt Tail t v R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (4+2*h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V) as (w & s & A & B & E & O).
 rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))).
 exists s,w. auto.
Qed.
Definition toWalk P f j h z Rt w Tail :=
 exists q s,j+q=h /\ routeActions P f j q false 0 z false 0 s /\
   walks P (f h) s Rt w Tail.
Theorem walking_lift ds P f z C g j t :
 callers ds P f z C g j t -> forall Rt v Tail,
 due ds (S j) -> walks C (g j) t Rt v Tail ->
 exists h w,S h=clockAt ds (S j) /\
  toWalk P f (clockAt ds j) h z Rt w Tail /\
  callers ds P f w C g (S j) v.
Proof.
 intro A. induction A as [P f j t|d r xs z w C g j t R O X IH];intros Rt v Tail D U.
 - exists j,v. split;[reflexivity|]. split;[|constructor].
   exists 0,t. split;[apply Nat.add_0_r|]. split;[repeat split|exact U].
 - destruct D as [L B].
   destruct (IH Rt v Tail B U) as (h & y & E & (q & s & Eq & Run & Step) & Y).
   rewrite <-E in L. subst h.
   destruct (route_chain d r (clockAt xs j) q z w false 0 false 0 s R
     (fun i I=>L i (le_S _ _ I)) O Run) as (a & First & Slots).
   destruct (walking_parent _ _ _ _ _ _ _ _ R L Slots Step) as (b & c & V & W & T).
   exists (thirdDate (clockAt xs j+q)+3),c.
   split;[cbn [clockAt];rewrite <-E;unfold thirdDate;lia|].
   split.
   + exists (4*q+3),b. split;[cbn [clockAt];unfold thirdDate;lia|]. split;[|exact W].
     refine (route_join _ _ _ (4*q) 3 _ _ _ _ _ _ _ _ _ First _).
     replace (thirdDate (clockAt xs j)+4*q) with (thirdDate (clockAt xs j+q)) by (unfold thirdDate;lia).
     exact V.
   + apply (oneCaller _ _ _ _ y _ _ _ _ R);[rewrite <-E;exact T|exact Y].
Qed.
