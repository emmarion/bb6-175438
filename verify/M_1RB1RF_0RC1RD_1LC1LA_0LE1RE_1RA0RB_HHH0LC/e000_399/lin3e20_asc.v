From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d40_bridge lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3m2_ahalf lin3m3_child lin3e9_inv lin3e12_inv2 lin3e12_place lin3e12_climb lin3e12_ret lin3e17_valb lin3e17_ret lin3e20_carry.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition Arr (l0 : side) (Bs : list N) (P : nat) (s n G : N) (R : side) : Q * tape :=
  cfgR (ls l0 (btoks Bs)) (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> R).
Definition Walk (l0 : side) (Bs : list N) (a : N) (Rr : list run) : Q * tape :=
  ls l0 (btoks Bs) {{C}}> [S1] *> [S0]^^(N.to_nat a) *> den Rr 0inf.
Definition ge2 (Bs : list N) : Prop := Forall (fun X => (2 <= X)%N) Bs.
Definition Crosses (P : nat) (s n G : N) (Gs Bs : list N) (s' n' Ge : N) : Prop :=
  ge2 Bs /\ (s' <= 2 * LpN (S P))%N /\
  forall l0 rr,
    cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
    cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat Ge) *> rr).
Lemma crosses_nil P s n G : (s <= 2 * LpN (S P))%N -> Crosses P s n G [] [] s n G.
Proof. intro H. split; [constructor|]. split; [exact H|]. intros l0 rr. apply evstep_refl. Qed.
Theorem crosses2 P Gs s n G : 1 <= P -> (s <= 2 * LpN (S P))%N -> CrossZ2 P (r0Z P s G) Gs ->
  let '(Bs, s', n', Ge) := crossSt2 P s n G Gs in Crosses P s n G Gs Bs s' n' Ge.
Proof.
  intros HP Hs HC. pose proof (crossSt2_ge P Gs s n G) as HB.
  assert (H : forall l0 rr, let '(Bs, s', n', Ge) := crossSt2 P s n G Gs in
            (s' <= 2 * LpN (S P))%N /\
            cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
            cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat Ge) *> rr)).
  { intros l0 rr. pose proof (e12_cross2 P HP Gs s n G l0 rr Hs HC) as H.
    destruct (crossSt2 P s n G Gs) as [[[Bs s'] n'] Ge]. destruct H as (H1 & _ & _ & H4). split; assumption. }
  destruct (crossSt2 P s n G Gs) as [[[Bs s'] n'] Ge]. cbn [fst] in HB.
  split; [exact HB|]. split; [exact (proj1 (H 0inf 0inf))|]. intros l0 rr. exact (proj2 (H l0 rr)).
Qed.
Inductive End : list N -> nat -> N -> N -> N -> side -> list N -> N -> list run -> Prop :=
| End_place Bs P s n G g Rt :
    1 <= P -> placeB P s G = Some g ->
    End Bs P s n G (den Rt 0inf)
        ((6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp P + 2)) (trRuns (dtr P) (endRuns g Rt))
| End_merge Bs P s n G hs PE rhoE nE g Rt :
    mergeB (S P) s n G hs = Some (PE, rhoE, nE) -> (4100 <= g)%N ->
    (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N ->
    End Bs P s n G (trainR (map N.to_nat hs) (Dd *> [S0]^^(N.to_nat g) *> den Rt 0inf))
        Bs (5 + 3 * rhoE + nE)%N
        (sRuns (WOv PE) ++ (S0, (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N) :: Rt)
| End_carry Bs P s n G hs PE rhoE nE g P0 ct P2 s2 uf inc c G2 g2 Gs2 Bs2 s3 n3 Ge3 R3 Bs' a Rr :
    mergeB (S P) s n G hs = Some (PE, rhoE, nE) -> (4100 <= g)%N -> PE = S P0 ->
    childChk P0 rhoE (g - 4) ct = Some (S P2, s2, uf, inc, c) ->
    (Uout P0 + Kd P0 + Z.of_nat uf <= Z.of_nat G2)%Z ->
    Z.of_N g2 = (Z.of_nat G2 - (Uout P0 + Kd P0 + Z.of_nat uf))%Z ->
    Crosses P2 s2 (inc + nE) g2 Gs2 Bs2 s3 n3 Ge3 ->
    End (Bs2 ++ Bs) P2 s3 n3 Ge3 R3 Bs' a Rr ->
    End Bs P s n G
        (trainR (map N.to_nat hs) (Dd *> [S0]^^(N.to_nat g) *> WOv PE *> [S0]^^(c + G2) *> trailR Gs2 R3))
        Bs' a Rr.
Theorem end_run l0 Bs P s n G R Bs' a Rr : End Bs P s n G R Bs' a Rr -> ge2 Bs ->
  (Arr l0 Bs P s n G R -[tm]->+ Walk l0 Bs' a Rr) /\ ge2 Bs' /\ (2 <= a)%N.
Proof.
  induction 1 as [Bs P s n G g Rt HP EPl
                 |Bs P s n G hs PE rhoE nE g Rt EM Hg Hroom
                 |Bs P s n G hs PE rhoE nE g P0 ct P2 s2 uf inc c G2 g2 Gs2 Bs2 s3 n3 Ge3 R3 Bs' a Rr
                    EM Hg EP HC HU Hg2 HX HE IH]; intro HB.
  - split; [|split; [constructor; [lia|exact HB]|lia]].
    pose proof (e12_placeB P s n G g (ls l0 (btoks Bs)) (den Rt 0inf) HP EPl) as Run.
    unfold Arr. eapply progress_evstep_trans; [exact Run|].
    unfold Walk. change (btoks ((6 + 3 * s + n)%N :: Bs)) with ([2; N.to_nat (6 + 3 * s + n)] ++ btoks Bs).
    rewrite ls_app3, trRuns_den, endRuns_den, Nat2N.id.
    replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) by lia. apply evstep_refl.
  - split; [|split; [exact HB|lia]].
    destruct (mergeB_ok (S P) s n G hs PE rhoE nE g (ls l0 (btoks Bs)) (den Rt 0inf) EM Hg) as (_ & Hr & R1).
    pose proof (phiFN_eq (FE PE tE) (N.to_nat rhoE)) as EF. rewrite N2Nat.id in EF. rewrite EF in R1. cbn [phiF fst] in R1.
    pose proof (usedFN_eq (FE PE tE) (N.to_nat rhoE) (N.to_nat rhoE)) as EU. rewrite N2Nat.id in EU.
    assert (Hr' : N.to_nat rhoE < Lp PE) by (rewrite LpN_eq in Hr; lia).
    set (g' := (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N).
    pose proof (bc_ovf_x PE (N.to_nat rhoE) l0 (btoks Bs) (N.to_nat nE) (N.to_nat g') (den Rt 0inf) Hr') as R2.
    replace (usedF (FE PE tE) (N.to_nat rhoE) (N.to_nat rhoE) + cOv PE + N.to_nat g') with (N.to_nat (g - 4)) in R2
      by (unfold g'; lia).
    unfold Arr. eapply progress_trans; [exact R1|]. eapply progress_evstep_trans; [exact R2|].
    unfold Walk, lin3w_wipe.CHr.
    rewrite sRuns_den, lin3d40_bridge.den_cons1.
    rewrite <- (app_nil_r (repeat Tp _)), rs_repP. cbn [rs].
    replace (N.to_nat (5 + 3 * rhoE + nE)) with (S (S (3 + (3 * N.to_nat rhoE + N.to_nat nE)))) by lia.
    apply evstep_refl.
  - destruct HX as (HB2 & Hs3 & RunX).
    destruct (IH ltac:(apply Forall_app; split; assumption)) as (Run3 & HB' & Ha).
    split; [|split; assumption].
    pose proof (e20_carry (S P) s n G hs PE rhoE nE P0 ct (S P2) s2 uf inc c g G2 (N.to_nat g2)
                  (ls l0 (btoks Bs)) (trailR Gs2 R3) EM Hg EP HC HU ltac:(lia)) as (_ & _ & R1).
    unfold Arr. eapply progress_trans; [exact R1|]. eapply evstep_progress_trans; [apply RunX|].
    unfold Arr in Run3. rewrite btoks_app, ls_app3 in Run3. exact Run3.
Qed.
Theorem e20_climber_walk l0 P s n G Gs Bs s1 n1 Ge R Bs' a Rr :
  Crosses P s n G Gs Bs s1 n1 Ge -> End Bs P s1 n1 Ge R Bs' a Rr ->
  (cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs R) -[tm]->+
   Walk l0 Bs' a Rr) /\ ge2 Bs' /\ (2 <= a)%N.
Proof.
  intros (HB & Hs1 & RunX) HE.
  destruct (end_run l0 Bs P s1 n1 Ge R Bs' a Rr HE HB) as (Run & HB' & Ha).
  split; [|split; assumption]. eapply evstep_progress_trans; [apply RunX|exact Run].
Qed.
