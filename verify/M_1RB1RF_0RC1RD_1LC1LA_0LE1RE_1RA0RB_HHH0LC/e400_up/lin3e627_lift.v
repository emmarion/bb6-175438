From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e565_seed lin3e566_core lin3e566_stream lin3e570_chain lin3e570_ready lin3e570_row lin3e583_block lin3e583_chain lin3e583_pass lin3e617_path lin3e627_arrive lin3e627_transfer.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma parent_cut d r h z w a p depth C b t :
 RegA (dP d) -> (forall l,l<=S h -> routePaid d r l) -> overRow d r h z w ->
 transfers depth (Pnx (dP d)) (childClock d r h) w C b t ->
 exists s,routeActions (dP d) (rowIn d r) (thirdDate h) 3 a p z a p s /\
    transfers (S depth) (dP d) (rowIn d r (thirdDate h+3)) s C b t.
Proof.
 intros R F T V. unfold overRow in T.
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 exact (before_transfer depth d r (localDate (S h)) (rowGap d r h) z a p w C b t
  ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
  (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V).
Qed.
Theorem reach_row ds P f z C g j t a p :
 callers ds P f z C g j t -> due ds (S j) ->
 exists q s,S (clockAt ds j+q)=clockAt ds (S j) /\
 routeActions P f (clockAt ds j) q a p z a p s /\
 transfers (length ds) P (f (clockAt ds j+q)) s C (g j) t.
Proof.
 intro A. induction A as [P f j t|d r xs z w C g j t R O X IH];intro D.
 - exists 0,t. cbn [clockAt]. rewrite Nat.add_0_r.
   split;[reflexivity|]. split;[repeat split|constructor].
 - destruct D as [L B]. destruct (IH B) as (q & s & E & Run & Step).
   rewrite <-E in L.
   destruct (route_chain d r (clockAt xs j) q z w a p a p s R
     (fun i I=>L i (le_S _ _ I)) O Run) as (v & First & Slots).
   destruct (parent_cut _ _ _ _ _ a p _ _ _ _ R L Slots Step) as (b & V & W).
   exists (4*q+3),b. cbn [clockAt length].
   split;[rewrite <-E;unfold thirdDate;lia|].
   replace (thirdDate (clockAt xs j)+(4*q+3)) with (thirdDate (clockAt xs j+q)+3)
     by (unfold thirdDate;lia).
   split;[|exact W]. refine (route_join _ _ _ (4*q) 3 _ _ _ _ _ _ _ _ _ First _).
   replace (thirdDate (clockAt xs j)+4*q) with (thirdDate (clockAt xs j+q)) by (unfold thirdDate;lia).
   exact V.
Qed.
