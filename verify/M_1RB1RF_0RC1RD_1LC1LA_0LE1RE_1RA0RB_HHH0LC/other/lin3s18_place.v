From BusyCoq Require BB62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret lin3e12_place lin3s11_tape lin3s14_ltape lin3s17_cross lin3s17_fast lin3s17_place.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Lemma matI_runs X : forall Z, matI (map TRun X ++ Z) = X ++ matI Z.
Proof. induction X as [|r X IH]; intro Z; [reflexivity|]. cbn [map app matI]. rewrite IH. reflexivity. Qed.
Definition placeTail (g : N) (Rt : list run) : list run := [(S0, 6%N); (S1, 12%N); (S0, 1%N); (S1, 2%N); (S0, g)] ++ Rt.
Definition placeOutS (P : nat) (s n g : N) (L0 Rt : list run) (Z : list titem) : lscfg :=
  (((C, stackN [2; 6 + 3 * s + n]%N ++ L0, S1, [(S0, (6 * LpN P + 2)%N); (S1, 6%N)]),
    TReg (P - 1) (P - 1) :: map TRun (placeTail g Rt) ++ Z), []).
Lemma placeOutS_den P s n g L0 Rt Z :
  sdenL (placeOutS P s n g L0 Rt Z) =
  sdenL ((((C, stackN [2; 6 + 3 * s + n]%N ++ L0, S1, placeRuns P g Rt), Z), []) : lscfg).
Proof.
  unfold placeOutS, placeRuns. rewrite !sdenL_eq.
  change (matI (TReg (P - 1) (P - 1) :: map TRun (placeTail g Rt) ++ Z)) with (regRuns (P - 1) (P - 1) ++ matI (map TRun (placeTail g Rt) ++ Z)).
  rewrite matI_runs. unfold placeTail. cbn [den]. rewrite !den_app. cbn [den app]. rewrite ?den_app. reflexivity.
Qed.
Definition placeMoveSP (pmin : nat) (x : lscfg) : option (lscfg * nat) :=
  match canonArrS x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (pmin <=? P))%nat%bool then
      match placeBf P s G with
      | Some g => Some (placeOutS P s n g L0 Rt Z, P)
      | None => None
      end
    else None
  | _ => None
  end.
Theorem placeMoveSP_sound pmin x y k : placeMoveSP pmin x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold placeMoveSP. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|] eqn:EA; [|discriminate].
  destruct q as [|P]; [discriminate|].
  destruct ((1 <=? P) && (pmin <=? P))%nat%bool eqn:HP0; [|discriminate]. apply andb_prop in HP0 as [HP _].
  apply Nat.leb_le in HP. rewrite placeBf_eq.
  destruct (placeB P s G) as [g|] eqn:EP; [|discriminate]. intro H. apply some2 in H as [<- <-].
  pose proof (e12_placeB P s n G g (den L0 0inf) (den Rt (den (matI Z) 0inf)) HP EP) as Run.
  rewrite (canonArrS_den _ _ _ _ _ _ _ _ EA), placeOutS_den.
  rewrite sdenL_eq. cbn [matL]. rewrite stackN_den, (placeRuns_den P g Rt _ HP). cbn [map den].
  replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
  apply progress_evstep. exact Run.
Qed.
Definition placeMin : nat := 70001.
Definition placeMoveS : lscfg -> option (lscfg * nat) := placeMoveSP placeMin.
Theorem placeMoveS_sound x y k : placeMoveS x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof. apply placeMoveSP_sound. Qed.
