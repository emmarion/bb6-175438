From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3b2_rle lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3d31_orbit lin3d40_bridge lin3e13_turn lin3e16_child lin3e17_ret lin3e17_val lin3e19_cert lin3e20_asc lin3e20_zone lin3e230_cost lin3e230_enter lin3e27_law lin3e774_merge lin3e9_inv lin3k_phi lin3m2_ahalf lin3m3_child lin3r_round lin3r_rules lin3t_round.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e230_enter lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3m2_ahalf lin3m3_child lin3e9_inv lin3e13_turn lin3e16_child lin3e17_val lin3e17_ret lin3e19_cert lin3e20_asc lin3e20_zone lin3e27_law.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e570_row.rowPrice lin3e594_prefix.passGaps.
From L3 Require Import lin3e774_merge.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem train_carry P s n G PE rhoE nE P0 ct P' s2 uf inc c g G2 g2 l r :
  merges P s n G rhoE nE -> PEof P=PE -> (4100 <= g)%N -> PE = S P0 ->
  childChk P0 rhoE (g - 4) ct = Some (P', s2, uf, inc, c) ->
  (Uout P0 + Kd P0 + Z.of_nat uf <= Z.of_nat G2)%Z ->
  Z.of_nat g2 = (Z.of_nat G2 - (Uout P0 + Kd P0 + Z.of_nat uf))%Z ->
  P' = (2 * PE + 1)%nat /\ PE = (S P + length (dtsN P) + 3)%nat /\
  cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s)))
       (tc t1 *> [S0]^^(N.to_nat G) *>
        trainR (map N.to_nat (dtsN P)) (Dd *> [S0]^^(N.to_nat g) *> WOv PE *> [S0]^^(c + G2) *> r)) -[tm]->+
  cfgR l (N.to_nat (inc + nE)) (enc (phiO P' (N.to_nat s2))) (tc t1 *> [S0]^^g2 *> r).
Proof.
  intros [Hr Run] M Hg EP HC HU Hg2.
  pose proof (Run g l (WOv PE *> [S0]^^(c + G2) *> r) Hg) as R1.
  rewrite M in R1. assert (EPE:PE=(S P+length (dtsN P)+3)%nat) by (rewrite dtsN_length;unfold PEof in M;lia).
  destruct (childChk_law _ _ _ _ _ _ _ _ _ HC) as (E1 & _).
  split; [lia|]. split; [exact EPE|].
  eapply progress_trans; [exact R1|].
  pose proof (childChk_run P0 rhoE (g - 4) ct P' s2 uf inc c l [] (N.to_nat nE) G2 g2 r HC ltac:(lia) ltac:(lia)) as R2.
  cbn [ls] in R2.
  pose proof (phiFN_eq (FE PE tE) (N.to_nat rhoE)) as EF. rewrite N2Nat.id in EF. rewrite EF. cbn [phiF fst].
  rewrite lin3d31_orbit.phiE_N, WOv_D7, lin3d31_orbit.phiO_N. rewrite EP.
  replace (N.to_nat (inc + nE)) with (N.to_nat inc + N.to_nat nE) by lia.
  exact R2.
Qed.
Theorem train_child P s n G Gs g gf Bs s1 n1 Ge rhoE nE ct s2 inc :
 1<=P -> Crosses P s n G Gs Bs s1 n1 Ge ->
 merges P s1 n1 Ge rhoE nE -> (4100<=g)%N ->
 childChk (2*P+3) rhoE (g-4) ct=Some (S (Pnx P),s2,4%nat,inc,debc (2*P+3)) ->
 (0<=thirdGap P gf)%Z -> (0<=U16' P)%Z ->
 forall l Rt, upAt P l s n G (denZ P [(Gs,Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) s2 (inc+nE)%N (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros H (_ & _ & R) EM Hg HC Hy HU l Rt.
 pose proof (train_carry P s1 n1 Ge (S (2*P+3)) rhoE nE (2*P+3) ct
   (S (Pnx P)) s2 4 inc (debc (2*P+3)) g (N.to_nat gf-debc (2*P+3)) (N.to_nat (Z.to_N (thirdGap P gf)))
   (ls l (btoks Bs)) (den Rt 0inf) EM ltac:(unfold PEof;lia) Hg eq_refl HC) as A.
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
