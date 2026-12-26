From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e17_law.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3e15_psi lin3e17_any lin3e82_word lin3e51_sweepv lin3e93_sweep lin3e84_seq lin3e107_sweep lin3e107_cfold lin3e9_unit lin3e17_val.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3d24_leftend lin3e56_memo lin3e72_ind lin3e116_abs lin3e140_dth lin3e140_gap lin3e196_num lin3e196_room lin3e196_contact.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shortP m := (2 * lp (seqL m) + 3)%nat.
Definition dead m b := OT (dtsN (S (S (shortP m)))) (Z.to_N (gd2L m b)).
Definition sweptI m b :=
  64 * trv (S (shortP m)) (I1of (landing m b) (shortP m)) + 152 - gd2L m b.
Definition sweptC m b : sst :=
  (KV, [0%nat], (3 + (S (shortP m) + S (sizeC m)))%nat, sweptI m b).
Lemma train_even m b : Nat.odd m = true ->
  StepOKC (initialC m b) (fun r => objsV [dead m b] r) (olen1 (dead m b)) (sweptC m b).
Proof.
  intro H. destruct (landing_bound m b H) as (M & I & R).
  pose proof (train_room m b) as HG.
  assert (Q : qS m = S (S (shortP m))) by (unfold shortP, qS; lia).
  assert (P : sizeC m = (2*qS m+1)%nat) by (unfold sizeC,qS; lia).
  assert (F : scale m = 4 * 4 ^ Z.of_nat (S (S (shortP m)))).
  { rewrite <- scale_q, <- Q, Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  assert (D : 4 ^ Z.of_nat (S (S (shortP m))) = 4 * 4 ^ Z.of_nat (S (shortP m))).
  { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  apply vobjXC_ok. unfold initialC, dead, sweptC, sweptI.
  change (vobjX ?s (OT ?a ?b)) with (vobj s (OT a b)).
  pose proof (absorb_T [0%nat] (sizeC m) (landing m b) (shortP m) (Z.to_N (gd2L m b))) as A.
  rewrite Z2N.id in A by lia. apply A.
  - assert (B : bres (landing m b) = O) by (unfold bres; rewrite Z_mod_zero_opp_full by exact R; reflexivity).
    rewrite B. reflexivity.
  - unfold lval. change (hv [0%nat]) with 0. lia.
  - unfold lval, I1of. change (hv [0%nat]) with 0. lia.
  - lia.
Qed.
From L3 Require Import lin3e67_step lin3e136_gap.
Definition budget m b := eAz (S (S m)) + a2L m b + 7 * Z.of_nat (sizeC m) + 9.
Lemma entry_total m b W n G :
  Rep (initialC m b) W G -> okG W ->
  Z.of_nat n + 3 * Z.of_N (stOf (sizeC m) true (idx W)) + 6 = tAS m ->
  Z.of_nat (n + clS (initialC m b) W + N.to_nat G) = budget m b.
Proof.
  intros (_ & HL & _ & EI) HG E.
  pose proof (idx3 W (proj1 (okG_blk W HG))) as EV.
  rewrite Ew_Ev, HL in EV.
  change (stOf (sizeC m) true (idx W)) with (idx W + (LpN (sizeC m) + 1))%N in E.
  pose proof (lin3e17_law.LpN_Z (sizeC m)) as L.
  unfold initialC, clS. rewrite cl_P by (try discriminate; reflexivity).
  change (hc [0%nat]) with 3%nat. change (tlen (kT K1)) with 1%nat.
  unfold Eh, landing in EI. change (hv [0%nat]) with 0 in EI.
  unfold budget. lia.
Qed.
Definition Swept m b X s := exists W G n, Rep (sweptC m b) W G /\
  Z.of_nat (n + clS (sweptC m b) W + N.to_nat G) =
      budget m b + Z.of_nat (olen1 (dead m b)) /\
  s -[tm]->+ cfgS (sweptC m b) W (ls 0inf (map N.to_nat (pinchK m) ++ KA))
                  n ([S0]^^(N.to_nat G) *> X).
