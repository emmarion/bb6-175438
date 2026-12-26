From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d40_bridge.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e20_asc lin3e9_inv lin3m3_child lin3e20_carry lin3e27_law lin3d0_closure lin3e19_cert lin3e230_cost lin3e17_ret lin3e17_valb.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition upAt P l s n G r :=
 cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> r).
Theorem enter_child P s n G Gs g gf Bs s1 n1 Ge rhoE nE ct s2 inc :
 1<=P -> Crosses P s n G Gs Bs s1 n1 Ge ->
 mergeB (S P) s1 n1 Ge (dtsN P)=Some (S (2*P+3),rhoE,nE) -> (4100<=g)%N ->
 childChk (2*P+3) rhoE (g-4) ct=Some (S (Pnx P),s2,4%nat,inc,debc (2*P+3)) ->
 (0<=thirdGap P gf)%Z -> (0<=U16' P)%Z ->
 forall l Rt, upAt P l s n G (denZ P [(Gs,Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) s2 (inc+nE)%N (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros H (_ & _ & R) EM Hg HC Hy HU l Rt.
 pose proof (e20_carry (S P) s1 n1 Ge (dtsN P) (S (2*P+3)) rhoE nE (2*P+3) ct
   (S (Pnx P)) s2 4 inc (debc (2*P+3)) g (N.to_nat gf-debc (2*P+3)) (N.to_nat (Z.to_N (thirdGap P gf)))
   (ls l (btoks Bs)) (den Rt 0inf) EM Hg eq_refl HC) as A.
 assert (J:(Z.of_nat (debc (2*P+3))+U16' P<=Z.of_N gf)%Z) by (unfold thirdGap in Hy;lia).
 destruct A as (_ & _ & W).
 - change (Z.of_nat 4) with 4%Z. unfold U16' in HU,J. clear - HU J. lia.
 - change (Z.of_nat 4) with 4%Z. pose proof (Z2N.id _ Hy) as E.
   unfold thirdGap,U16' in *. clear - HU J E. lia.
 - unfold upAt,denZ. cbn [runsZ]. rewrite trailRuns_den,denA_some by exact H.
   unfold runsB. rewrite sRuns_den,lin3d40_bridge.den_cons1.
   replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia).
   replace (debc (2*P+3)+(N.to_nat gf-debc (2*P+3))) with (N.to_nat gf) in W by (clear - HU J;lia).
   eapply evstep_progress_trans;[apply R|exact W].
Qed.
