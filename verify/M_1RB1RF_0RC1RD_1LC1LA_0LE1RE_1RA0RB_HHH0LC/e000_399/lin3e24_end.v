From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d40_bridge lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3s3_ret lin3s3_fdesc lin3c3_marker lin3d25_comp lin3d25_train lin3d26_walk lin3d27_death lin3d28_dd lin3d40_hp lin3m1_shed lin3d44_partial lin3m2_ahalf lin3m3_child lin3e9_unit lin3e9_inv lin3e12_place lin3e12_ret lin3e17_valb lin3e17_ret lin3e20_carry lin3e20_asc lin3d18_frame.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition freshN (P : nat) : N := N.of_nat (fresh P).
Definition Comp (k : nat) (G H m h : N) : Prop := (2 <= m)%N /\ forall l0 r,
  cfgR l0 2 (enc (phiO k (fresh k))) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H) *> r) -[tm]->+
  cfgR (ls l0 [2; N.to_nat m]) 2 (enc (phiO k (fresh k))) (tc t1 *> [S0]^^(N.to_nat h) *> r).
Inductive End24 : list N -> nat -> N -> N -> N -> side -> list N -> N -> list run -> Prop :=
| E_place Bs P s n G g Rt :
    1 <= P -> placeB P s G = Some g ->
    End24 Bs P s n G (den Rt 0inf)
        ((6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp P + 2)) (trRuns (dtr P) (endRuns g Rt))
| E_merge Bs P s n G hs PE rhoE nE g Rt :
    mergeB (S P) s n G hs = Some (PE, rhoE, nE) -> (4100 <= g)%N ->
    (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N ->
    End24 Bs P s n G (trainR (map N.to_nat hs) (Dd *> [S0]^^(N.to_nat g) *> den Rt 0inf))
        Bs (5 + 3 * rhoE + nE)%N
        (sRuns (WOv PE) ++ (S0, (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N) :: Rt)
| E_carry Bs P s n G hs PE rhoE nE g P0 ct P2 s2 uf inc c G2 g2 R3 Bs' a Rr :
    mergeB (S P) s n G hs = Some (PE, rhoE, nE) -> (4100 <= g)%N -> PE = S P0 ->
    childChk P0 rhoE (g - 4) ct = Some (S P2, s2, uf, inc, c) ->
    (Uout P0 + Kd P0 + Z.of_nat uf <= Z.of_nat G2)%Z ->
    Z.of_N g2 = (Z.of_nat G2 - (Uout P0 + Kd P0 + Z.of_nat uf))%Z ->
    End24 Bs P2 s2 (inc + nE) g2 R3 Bs' a Rr ->
    End24 Bs P s n G
        (trainR (map N.to_nat hs) (Dd *> [S0]^^(N.to_nat g) *> WOv PE *> [S0]^^(c + G2) *> R3))
        Bs' a Rr
| E_desc Bs P s n G R Bs' a Rr :
    2 <= P -> (s <= 2 * LpN (S P))%N -> (bOf (S P) s <= G)%N ->
    End24 ((6 + 3 * s + n)%N :: Bs) (P - 1) (freshN P) 2 (G - bOf (S P) s) R Bs' a Rr ->
    End24 Bs P s n G R Bs' a Rr
| E_cross Bs P s n G Gs Bs2 s' n' Ge R Bs' a Rr :
    Crosses P s n G Gs Bs2 s' n' Ge ->
    End24 (Bs2 ++ Bs) P s' n' Ge R Bs' a Rr ->
    End24 Bs P s n G (trailR Gs R) Bs' a Rr
| E_shed Bs P s n (y : Z) G h R Bs' a Rr :
    1 <= P -> (s <= 2 * LpN (S P))%N ->
    Z.of_N G = (UO (S P) t1 (N.to_nat s) + y)%Z -> Z.of_N h = (Uout P + y - Kturn P)%Z ->
    End24 ((6 + 3 * s + n)%N :: Bs) (P - 1) (freshN P) 2 h R Bs' a Rr ->
    End24 Bs P s n G R Bs' a Rr
| E_free Bs K (y : Z) G g Rt :
    1 <= K -> Z.of_N G = (Uout K + y)%Z -> (Kd K <= y)%Z -> Z.of_N g = (y - Kd K)%Z ->
    End24 Bs (K - 1) (freshN K) 2 G (den Rt 0inf) Bs (N.of_nat (6 * Lp K + 2)) (trRuns (dtr K) (endRuns g Rt))
| E_comp Bs P G H m h R Bs' a Rr :
    Comp (S P) G H m h ->
    End24 (m :: Bs) P (freshN (S P)) 2 h R Bs' a Rr ->
    End24 Bs P (freshN (S P)) 2 G (trailR [H] R) Bs' a Rr.
Lemma btoks_cons X Bs : btoks (X :: Bs) = [2; N.to_nat X] ++ btoks Bs.
Proof. reflexivity. Qed.
Theorem end24_run l0 Bs P s n G R Bs' a Rr : End24 Bs P s n G R Bs' a Rr -> ge2 Bs ->
  (Arr l0 Bs P s n G R -[tm]->+ Walk l0 Bs' a Rr) /\ ge2 Bs' /\ (2 <= a)%N.
Proof.
  induction 1 as [Bs P s n G g Rt HP EPl
                 |Bs P s n G hs PE rhoE nE g Rt EM Hg Hroom
                 |Bs P s n G hs PE rhoE nE g P0 ct P2 s2 uf inc c G2 g2 R3 Bs' a Rr EM Hg EP HC HU Hg2 HE IH
                 |Bs P s n G R Bs' a Rr HP Hs Hb HE IH
                 |Bs P s n G Gs Bs2 s' n' Ge R Bs' a Rr HX HE IH
                 |Bs P s n y G h R Bs' a Rr HP Hs HG Hh HE IH
                 |Bs K y G g Rt HK HG Hy Hg
                 |Bs P G H m h R Bs' a Rr HC HE IH]; intro HB.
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
  - destruct (IH HB) as (Run3 & HB' & Ha).
    split; [|split; assumption].
    pose proof (e20_carry (S P) s n G hs PE rhoE nE P0 ct (S P2) s2 uf inc c g G2 (N.to_nat g2)
                  (ls l0 (btoks Bs)) R3 EM Hg EP HC HU ltac:(lia)) as (_ & _ & R1).
    unfold Arr. eapply progress_trans; [exact R1|]. exact Run3.
  - assert (HB1 : ge2 ((6 + 3 * s + n)%N :: Bs)) by (constructor; [lia|exact HB]).
    destruct (IH HB1) as (Run & HB' & Ha). split; [|split; assumption].
    pose proof (flevel_bOf (S P) s G ltac:(lia) Hb) as Ef.
    destruct (flevel_spec (S P) t1 s G _ (ls l0 (btoks Bs)) (N.to_nat n) R (or_intror eq_refl) ltac:(lia) Hs Ef) as (_ & R1).
    unfold Arr. eapply evstep_progress_trans; [exact R1|].
    unfold Arr in Run. rewrite btoks_cons, ls_app3 in Run.
    replace (S P - 1) with P by lia.
    replace (S (P - 1)) with P in Run by lia.
    unfold freshN in Run. rewrite Nat2N.id in Run. unfold fresh in Run.
    replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) in Run by lia.
    exact Run.
  - destruct HX as (HB2 & Hs' & RunX).
    destruct (IH ltac:(apply Forall_app; split; assumption)) as (Run & HB' & Ha). split; [|split; assumption].
    unfold Arr. eapply evstep_progress_trans; [apply RunX|].
    unfold Arr in Run. rewrite btoks_app, ls_app3 in Run. exact Run.
  - assert (HB1 : ge2 ((6 + 3 * s + n)%N :: Bs)) by (constructor; [lia|exact HB]).
    destruct (IH HB1) as (Run & HB' & Ha). split; [|split; assumption].
    pose proof (shed_x P (N.to_nat s) y (N.to_nat G) (N.to_nat h) (ls l0 (btoks Bs)) (N.to_nat n) R HP
                  ltac:(rewrite LpN_eq in Hs; lia) ltac:(lia) ltac:(lia)) as R1.
    unfold Arr. eapply progress_trans; [exact R1|].
    unfold Arr in Run. rewrite btoks_cons, ls_app3 in Run.
    replace (S (P - 1)) with P in Run by lia.
    unfold freshN in Run. rewrite Nat2N.id in Run. unfold mS.
    replace (N.to_nat (6 + 3 * s + n)) with (3 + (3 + (3 * N.to_nat s + N.to_nat n))) in Run by lia.
    exact Run.
  - split; [|split; [exact HB|lia]].
    pose proof (train_free_x K y (N.to_nat G) (ls l0 (btoks Bs)) [] [] 2 (den Rt 0inf) HK (Forall_nil _) ltac:(lia) Hy) as T.
    cbn [app] in T. change (ls (ls l0 (btoks Bs)) []) with (ls l0 (btoks Bs)) in T.
    unfold wlist in T. cbn [app] in T. rewrite (Mdeath_hd K HK) in T.
    change (fw [] (repeat Tp (S (6 * Lp K - 1)))) with (repeat Tp (S (6 * Lp K - 1))) in T.
    change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T.
    rewrite !rs_rep in T. fold (dtr K) in T.
    pose proof (Lp_pos K) as HL.
    replace (S (6 * Lp K - 1)) with (6 * Lp K) in T by lia.
    unfold Arr, Walk. replace (S (K - 1)) with K by lia. unfold freshN. rewrite !Nat2N.id.
    rewrite trRuns_den, endRuns_den.
    replace (N.to_nat g) with (Z.to_nat (y - Kd K)) by lia.
    match goal with |- _ -[tm]->+ _ {{C}}> [S1] *> [S0]^^(6 * Lp K + 2) *> ?X =>
      replace ([S1] *> [S0]^^(6 * Lp K + 2) *> X) with ([S1; S0] *> [S0]^^(6 * Lp K) *> [S0] *> X); [exact T|] end.
    rewrite zeros_r. replace (6 * Lp K + 2) with (S (S (6 * Lp K))) by lia. reflexivity.
  - destruct HC as (Hm & R1).
    assert (HB1 : ge2 (m :: Bs)) by (constructor; [exact Hm|exact HB]).
    destruct (IH HB1) as (Run & HB' & Ha). split; [|split; assumption].
    unfold Arr. unfold freshN. rewrite Nat2N.id. cbn [trailR].
    eapply progress_trans; [apply R1|].
    unfold Arr in Run. rewrite btoks_cons, ls_app3 in Run. unfold freshN in Run. rewrite !Nat2N.id in Run.
    exact Run.
Qed.
