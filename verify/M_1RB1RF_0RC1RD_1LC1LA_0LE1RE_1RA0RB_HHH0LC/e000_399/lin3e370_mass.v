From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3e35_kap lin3e36_res lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e17_law lin3e190_merge lin3e216_room lin3e213_train lin3e20_zone lin3e115_entry lin3e92_inv lin3e222_child lin3e222_guard lin3e220_merge lin3e213_pair lin3e104_cst lin3e38_lvk lin3e365_tight lin3e239_cells lin3e39_sz lin3e222_values lin3e220_front lin3e220_choice lin3e16_child lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cancel_large a r o e w :
 ((a+1)*r+o-3-(a*r+e)+(w-4)) = r+(o-e)+w-7.
Proof. ring. Qed.
Lemma ascent_mass ka i w s n G : (3<=ka)%nat ->
 permit3 ka i -> 0<=signedM ka i 3 w ->
 childNumbers ka i 3 w s n -> Z.of_N G<=p4 (above ka) ->
 Z.of_nat (mass (FO (above ka) t1) s (N.to_nat n) (N.to_nat G))<=12*p4 (above ka).
Proof.
 intros H (_ & _ & R) D (_ & _ & M) B.
 unfold bandR in R. apply Z.leb_le in R.
 set (p:=PK ka) in *.
 assert (K:(5<=p)%nat) by (unfold p,PK;pose proof (PZ ka H);pose proof (lZ ka H);lia).
 pose proof (tight_ceiling p (szPL ka 0 H) (remT ka i 3) K ltac:(lia)) as U.
 change (4*billM ka i 3<5*4^Z.of_nat (sizeM ka)) in U.
 unfold signedM in D. rewrite <-p4_eq in U,R.
 pose proof (OGPE_R p (proj1 (szPL ka 0 H))) as E.
 pose proof (lin3e17_law.LpN_Z p) as L. rewrite <-p4_eq,fourS in L.
 pose proof (compare_p4 p (above ka) ltac:(unfold above,childWidth,p;lia)).
 pose proof (compare_p4 (sizeM ka) (above ka) ltac:(unfold above,childWidth,sizeM,PEof;lia)).
 pose proof (compare_p4 (childWidth ka+2) (above ka) ltac:(unfold above;lia)) as F.
 rewrite p4_eq in F at 1. fold (FF (childWidth ka)) in F.
 pose proof (lin3e38_lvk.p4_lin (above ka) ltac:(unfold above,childWidth;lia)) as V. rewrite <-p4_eq in V.
 assert (P:(childWidth ka<=above ka)%nat) by (unfold above;lia).
 unfold childMass3,gainM,psiIn in M. fold p in M.
 rewrite cancel_large,E in M.
 unfold mass. rewrite !Nat2Z.inj_add,odd_cells. rewrite lin3e16_child.cellsFN_O in M.
 assert (T:(p<=above ka)%nat) by (unfold above,childWidth,p;lia).
 pose proof (compare_p4 (S p) (above ka) ltac:(unfold above,childWidth,p;lia)) as Q. rewrite fourS in Q. lia.
Qed.
