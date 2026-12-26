From BusyCoq Require BB62 Helper TM.
From L3 Require lin3s6_kd lin3s9_uo.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret lin3c3_marker lin3d25_train lin3d27_death lin3e12_place lin3s11_tape lin3s14_ltape lin3s17_cross lin3s17_fast.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Lemma dtr_train p : forall w, trainR (dtr (S p)) (mk6 *> w) = mk6 *> trainS p p w.
Proof.
  induction p as [|p IH]; intro w; [reflexivity|].
  rewrite dtr_S. cbn [trainR trainS Nat.pred]. rewrite IH.
  replace (N.to_nat (6 * LpN (S p))) with (6 * Lp (S p))%nat by (rewrite LpN_eq; lia). reflexivity.
Qed.
Definition placeRuns (P : nat) (g : N) (Rt : list run) : list run :=
  (S0, (6 * LpN P + 2)%N) :: (S1, 6%N) ::
  regRuns (P - 1) (P - 1) ++ [(S0, 6%N); (S1, 12%N); (S0, 1%N); (S1, 2%N); (S0, g)] ++ Rt.
Lemma placeRuns_den P g Rt z : (1 <= P)%nat ->
  den (placeRuns P g Rt) z =
  [S0]^^(6 * Lp P + 2) *> trainR (dtr P) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^(N.to_nat g) *> den Rt z).
Proof.
  intro HP. destruct P as [|p]; [lia|]. rewrite dtr_train. unfold placeRuns.
  replace (S p - 1)%nat with p by lia.
  cbn [den]. rewrite den_app, regRuns_den.
  replace (N.to_nat (6 * LpN (S p) + 2)) with (6 * Lp (S p) + 2)%nat by (rewrite LpN_eq; lia).
  reflexivity.
Qed.
Definition placeBf (P : nat) (s G : N) : option N :=
  if ((s <=? 2 * LpN (S P)) && (bOfF (S P) s <=? G))%N then
    let y := (Z.of_N (G - bOfF (S P) s) - lin3s9_uo.UoQ P - lin3s6_kd.KdC P)%Z in
    if (0 <=? y)%Z then Some (Z.to_N y) else None
  else None.
Lemma placeBf_eq P s G : placeBf P s G = placeB P s G.
Proof. unfold placeBf, placeB. rewrite bOfF_eq, lin3s9_uo.UoQ_eq. reflexivity. Qed.
Definition placeMove (x : lscfg) : option (lscfg * nat) :=
  match canonArrS x with
  | Some (S P, s, n, G, L0, Rt, Z) =>
    if ((1 <=? P) && (P <=? 70000))%nat then
      match placeBf P s G with
      | Some g => Some ((((C, stackN [2; 6 + 3 * s + n]%N ++ L0, S1, placeRuns P g Rt), Z), []), P)
      | None => None
      end
    else None
  | _ => None
  end.
Theorem placeMove_sound x y k : placeMove x = Some (y, k) -> sdenL x -[tm]->* sdenL y.
Proof.
  unfold placeMove. destruct (canonArrS x) as [[[[[[[q s] n] G] L0] Rt] Z]|] eqn:EA; [|discriminate].
  destruct q as [|P]; [discriminate|].
  destruct ((1 <=? P) && (P <=? 70000))%nat eqn:EPb; [|discriminate].
  apply andb_prop in EPb as [HP _]. apply Nat.leb_le in HP. rewrite placeBf_eq.
  destruct (placeB P s G) as [g|] eqn:EP; [|discriminate]. intro H. apply some2 in H as [<- <-].
  pose proof (e12_placeB P s n G g (den L0 0inf) (den Rt (den (matI Z) 0inf)) HP EP) as Run.
  rewrite (canonArrS_den _ _ _ _ _ _ _ _ EA).
  rewrite sdenL_eq. cbn [matL]. rewrite stackN_den, (placeRuns_den P g Rt _ HP). cbn [map den].
  replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n)%nat by lia.
  apply progress_evstep. exact Run.
Qed.
