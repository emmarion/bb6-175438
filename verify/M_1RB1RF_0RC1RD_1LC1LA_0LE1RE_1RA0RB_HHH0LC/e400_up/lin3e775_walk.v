From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3d40_bridge lin3e17_law lin3e17_ret lin3e20_asc lin3e774_residue lin3e775_bill lin3e775_finish lin3e9_inv lin3k_phi lin3m2_ahalf lin3r13_psi lin3r19_jump lin3r_round lin3r_rules lin3s3_ret lin3t_round lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3m2_ahalf lin3s3_ret lin3r13_psi lin3r19_jump lin3e9_inv lin3e17_ret lin3e20_asc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR.
From L3 Require Import lin3e17_law lin3e775_bill lin3e775_finish lin3e774_residue.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Definition shortE q n T := evenValue q n true (T+scale (S q)).
Definition shortCost q n T :=
 let P:=(q+n+3)%nat in
 shortE q n T-4*Z.of_nat P-8-psi (FE P tE) 0+Z.of_nat (cOv P).
Definition shortToken q n T :=
 shortE q n T+Z.of_N (qK (n-1))-T-2*Z.of_nat q+10+2*Z.of_nat (q+n+3).
Lemma short_walk q n T v i m g Bs l R :
 bill q n T true (T+scale (S q)) i m -> (4100<=g)%N ->
 6<=v -> shortCost q n T<=Z.of_N g-4 ->
 5<=shortToken q n T /\
 post q n v i m g (ls l (btoks Bs)) (den R 0inf) -[tm]->+
 Walk l (Z.to_N v::Bs) (Z.to_N (shortToken q n T))
 (sRuns (WOv (q+n+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q n T))::R).
Proof.
 intros (I & C & F) Hg V Room.
 set (P:=(q+n+3)%nat) in *. fold (shortE q n T) in C,F.
 assert (B:shortToken q n T=Z.of_N (5+3*i+m)).
 { unfold shortToken. fold P. lia. }
 split;[lia|]. rewrite B,N2Z.id.
 pose proof (used_psi (FE P tE) i i (or_introl eq_refl)
   ltac:(change (maxSN (FE P tE)) with (LpN P-1)%N;lia) ltac:(lia)) as U.
 rewrite N.sub_diag in U.
 assert (Eq:shortCost q n T=Z.of_N (usedFN (FE P tE) i i)+Z.of_nat (cOv P)).
 { unfold shortCost. fold P. lia. }
 pose proof (phiFN_eq (FE P tE) (N.to_nat i)) as EF. rewrite N2Nat.id in EF.
 pose proof (usedFN_eq (FE P tE) (N.to_nat i) (N.to_nat i)) as EU. rewrite N2Nat.id in EU.
 assert (I0:(N.to_nat i<Lp P)%nat) by (rewrite LpN_eq in I;lia).
 set (r:=Z.to_N (Z.of_N g-4-shortCost q n T)).
 pose proof (bc_ovf_x P (N.to_nat i) l (btoks (Z.to_N v::Bs)) (N.to_nat m) (N.to_nat r) (den R 0inf) I0) as Run.
 replace (usedF (FE P tE) (N.to_nat i) (N.to_nat i)+cOv P+N.to_nat r)%nat
     with (N.to_nat (g-4)) in Run by (unfold r;lia).
 unfold post. fold P. rewrite EF. cbn [phiF fst].
 replace (ls (ls l (btoks Bs)) [2%nat;Z.to_nat v]) with (ls l (btoks (Z.to_N v::Bs))).
 2:{ change (btoks (Z.to_N v::Bs)) with ([2%nat;N.to_nat (Z.to_N v)]++btoks Bs).
     rewrite ls_app3. replace (N.to_nat (Z.to_N v)) with (Z.to_nat v) by lia. reflexivity. }
 eapply progress_evstep_trans;[exact Run|].
 unfold Walk,lin3w_wipe.CHr. rewrite sRuns_den,lin3d40_bridge.den_cons1.
 rewrite <- (app_nil_r (repeat Tp _)),rs_repP. cbn [rs].
 replace (N.to_nat (5+3*i+m)) with (S (S (3+(3*N.to_nat i+N.to_nat m)))) by lia.
 apply evstep_refl.
Qed.
