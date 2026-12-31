From L3 Require Import b2_to_s3_walk c3_to_d16_seeds d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e12_to_e12_place e9_to_e16_pi r2_to_r6_sym
 r_to_t_count.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e9_inv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3c3_marker lin3d25_comp lin3d27_death lin3d44_partial lin3e9_unit
 lin3e9_inv lin3e12_place lin3e20_asc lin3d18_frame.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations lin3e20_zone lin3e12_fall.
Definition freshN (P : nat) : N := N.of_nat (fresh P).
Definition Comp (k : nat) (G H m h : N) : Prop := (2 <= m)%N /\ forall l0 r,
  cfgR l0 2 (enc (phiO k (fresh k))) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H) *> r) -[tm]->+
  cfgR (ls l0 [2; N.to_nat m]) 2 (enc (phiO k (fresh k))) (tc t1 *> [S0]^^(N.to_nat h) *> r).
Inductive End24 : list N -> nat -> N -> N -> N -> side -> list N -> N -> list run -> Prop :=
| E_place Bs P s n G g Rt :
    1 <= P -> Places P s G g ->
    End24 Bs P s n G (den Rt 0inf)
        ((6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp P + 2)) (runsA P (Some g) Rt)
| E_cross Bs P s n G Gs Bs2 s' n' Ge R Bs' a Rr :
    Crosses P s n G Gs Bs2 s' n' Ge ->
    End24 (Bs2 ++ Bs) P s' n' Ge R Bs' a Rr ->
    End24 Bs P s n G (trailR Gs R) Bs' a Rr
| E_shed Bs P s n G R Bs' a Rr :
    1 <= P -> (s <= 2 * LpN (S P))%N -> (bOf (S P) s <= G)%N ->
    End24 ((6 + 3 * s + n)%N :: Bs) (P - 1) (freshN P) 2 (G - bOf (S P) s) R Bs' a Rr ->
    End24 Bs P s n G R Bs' a Rr
| E_free Bs K (y : Z) G g Rt :
    1 <= K -> Z.of_N G = (Uout K + y)%Z -> (Kd K <= y)%Z -> Z.of_N g = (y - Kd K)%Z ->
    End24 Bs (K - 1) (freshN K) 2 G (den Rt 0inf) Bs (N.of_nat (6 * Lp K + 2)) (runsA K (Some g) Rt)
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
                 |Bs P s n G Gs Bs2 s' n' Ge R Bs' a Rr HX HE IH
                 |Bs P s n G R Bs' a Rr HP Hs Hb HE IH
                 |Bs K y G g Rt HK HG Hy Hg
                 |Bs P G H m h R Bs' a Rr HC HE IH]; intro HB.
  - split; [|split; [constructor; [lia|exact HB]|lia]].
    exact (place_walk _ _ _ _ _ _ _ _ HP EPl).
  - destruct HX as (HB2 & Hs' & RunX).
    destruct (IH ltac:(apply Forall_app; split; assumption)) as (Run & HB' & Ha). split; [|split; assumption].
    unfold Arr. eapply evstep_progress_trans; [apply RunX|].
    unfold Arr in Run. rewrite btoks_app, lin3w_wipe.ls_append in Run. exact Run.
  - assert (HB1 : ge2 ((6 + 3 * s + n)%N :: Bs)) by (constructor; [lia|exact HB]).
    destruct (IH HB1) as (Run & HB' & Ha). split; [|split; assumption].
    unfold Arr. eapply evstep_progress_trans; [exact (lin3e12_place.level_run P t1 s G (ls l0 (btoks Bs)) (N.to_nat n) R HP (or_intror eq_refl) Hs Hb)|].
    unfold Arr in Run. rewrite btoks_cons, lin3w_wipe.ls_append in Run.
    replace (S (P - 1)) with P in Run by lia.
    unfold freshN, fresh in Run. rewrite Nat2N.id in Run.
    replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) in Run by lia.
    exact Run.
  - split; [|split; [exact HB|lia]].
    unfold Arr, Walk. replace (S (K - 1)) with K by lia. unfold freshN. rewrite !Nat2N.id, denA_some.
    replace (6 * Lp K + 2) with (S (S (6 * Lp K))) by lia. apply (free_fall t1); [right; reflexivity|lia].
  - destruct HC as (Hm & R1).
    assert (HB1 : ge2 (m :: Bs)) by (constructor; [exact Hm|exact HB]).
    destruct (IH HB1) as (Run & HB' & Ha). split; [|split; assumption].
    unfold Arr. unfold freshN. rewrite Nat2N.id. cbn [trailR].
    eapply progress_trans; [apply R1|].
    unfold Arr in Run. rewrite btoks_cons, lin3w_wipe.ls_append in Run. unfold freshN in Run. rewrite !Nat2N.id in Run.
    exact Run.
Qed.
