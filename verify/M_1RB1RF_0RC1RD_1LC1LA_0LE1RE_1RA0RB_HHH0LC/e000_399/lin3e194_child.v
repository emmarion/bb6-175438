From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d31_orbit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c2_phi lin3d25_window.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e184_edge lin3e185_overflow lin3e188_resume.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition bornAt p := (2*LpN p-2)%N.
Definition newCount p := 3*(2*Lp p-2)+2.
Definition spill p l n g r := cfgR l (3+n) (enc (fst (oddEnd p))) (tc t1 *> [S0]^^g *> r).
Theorem child_countdown p l G r g :
 2<=p -> Z.of_nat G = (UoN p + Z.of_nat g)%Z ->
 cfgR l 2 (fresh p) (tc t1 *> [S0]^^G *> r) -[tm]->+
 spill p l (newCount p) g r.
Proof.
 intros P B. pose proof (Lp_ge5 p ltac:(lia)).
 assert (I:(0<bornAt p<=2*LpN p)%N) by (unfold bornAt;rewrite LpN_eq;lia).
 unfold UoN in B. fold (bornAt p) in B.
 pose proof (jump_progress (FO p t1) (bornAt p) (bornAt p) (N.of_nat G)
   l 2 r (or_intror eq_refl) (proj2 I) (proj1 I) (N.le_refl _) ltac:(lia)) as M.
 rewrite Nat2N.id,N.sub_diag in M.
 replace (N.to_nat (N.of_nat G - usedFN (FO p t1) (bornAt p) (bornAt p))) with g in M by lia.
 replace (3*N.to_nat (bornAt p)+2) with (newCount p) in M by
   (unfold newCount,bornAt;rewrite LpN_eq;lia).
 eapply progress_trans;[exact M|]. unfold spill. rewrite oddEnd_eq.
 change (fst (phiFN (FO p t1) 0)) with (phiON p 0).
 rewrite <-lin3d31_orbit.phiO_N. exact (shedO_machine p t1 l (newCount p) ([S0]^^g *> r)).
Qed.
