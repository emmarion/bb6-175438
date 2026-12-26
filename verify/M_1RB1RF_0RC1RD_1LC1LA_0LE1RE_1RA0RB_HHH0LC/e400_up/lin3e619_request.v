From L3 Require lin3e565_seed lin3e582_flow lin3e583_chain lin3e583_pass lin3e615_parent lin3e617_path.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e565_seed lin3e582_flow lin3e583_pass lin3e583_chain.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost.
Local Open Scope nat_scope.
Local Opaque lin3e229_hit.hitY lin3e229_hit.hitValue lin3e230_cost.thirdGap.
From L3 Require Import lin3e615_parent lin3e617_path.
Local Open Scope nat_scope.
Definition toRequest P f j h p z e w :=
 exists q s,j+q=h /\ routeActions P f j q true p z true p s /\
   routeAt P (f h) true p s false e w.
Theorem request_lift ds P f z C g j t :
 callers ds P f z C g j t -> forall p e v,
 due ds (S j) -> routeAt C (g j) true p t false e v ->
 exists h w,S h=clockAt ds (S j) /\
  toRequest P f (clockAt ds j) h p z e w /\
  callers ds P f w C g (S j) v.
Proof.
 intro A. induction A as [P f j t|d r xs z w C g j t R O X IH];intros p e v D U.
 - exists j,v. split;[reflexivity|]. split;[|constructor].
   exists 0,t. split;[apply Nat.add_0_r|]. split;[repeat split|exact U].
 - destruct D as [L B].
   destruct (IH p e v B U) as (h & y & E & (q & s & Eq & Run & Step) & Y).
   rewrite <-E in L. subst h.
   destruct (route_chain d r (clockAt xs j) q z w true p true p s R
     (fun i I=>L i (le_S _ _ I)) O Run) as (a & First & Slots).
   destruct (parent_receipt _ _ _ _ _ _ _ _ R L Slots Step) as (b & c & V & W & T).
   exists (thirdDate (clockAt xs j+q)+3),c.
   split;[cbn [clockAt];rewrite <-E;unfold thirdDate;lia|].
   split.
   + exists (4*q+3),b. split;[cbn [clockAt];unfold thirdDate;lia|]. split;[|exact W].
     refine (route_join _ _ _ (4*q) 3 _ _ _ _ _ _ _ _ _ First _).
     replace (thirdDate (clockAt xs j)+4*q) with (thirdDate (clockAt xs j+q)) by (unfold thirdDate;lia).
     exact V.
   + apply (oneCaller _ _ _ _ y _ _ _ _ R);[rewrite <-E;exact T|exact Y].
Qed.
