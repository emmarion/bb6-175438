(* The way back over a row whose first marker is lean or has fallen. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require landing_residue register_jump row_ascent row_gaps visit_landing row_merge.
From L3 Require Import price_register row_visit.
Import ListNotations.
Import price_register row_visit visit_landing row_gaps row_ascent landing_residue.
Local Open Scope Z_scope.
Definition leanGs (K jj : nat) (t : N) : list N :=
  map (fun i => (6 * register_jump.LpN (K + i))%N) (rev (seq 1 jj)) ++ [(t - 2)%N; (6 * register_jump.LpN K)%N].
(* Below the toll the register falls to a smaller size K at which it lands. The descent
   takes four times the deficit d plus twelve out of the gap H and leaves the markers of a whole train. *)
Theorem lean_turn P K jj x H T : (2<=K)%nat -> P=(K+S jj)%nat -> let d:=UKg P-x in
  0<=x -> Lands K (UKg K-d) -> 0<=Z.of_N H-4*d-12 ->
  turnsTo P x (trailR [H] T)
    (trailR [(6*register_jump.LpN P)%N] (trailR (leanGs K jj (Z.to_N (3*d+14))) (tapeA K (Some (Z.to_N (Z.of_N H-4*d-12))) T))).
Proof.
  intros HK EP d Hx HL Hg. assert (HH:(6*register_jump.LpN K<=H)%N) by (pose proof HL as (_ & _ & Rm); pose proof (AP_UKg K); pose proof (size_costs.toll_gen K); pose proof (size_level.LpN_lin K); lia).
  pose proof (KR_UKg K) as EK. pose proof (row_merge.pass (A:=T) HK HL HH) as Mark.
  pose proof (toll_turn K (gz H+4*(UKg K-d)-KR K) T ltac:(lia) ltac:(unfold gz;lia)) as Toll.
  pose proof (falls (K:=K) (d:=d) (R:=trailR [H] T) ltac:(lia) ltac:(destruct HL;lia) (S jj)) as Fall.
  replace (UKg (K+S jj)-d) with x in Fall by (unfold d;rewrite EP;lia). rewrite <-EP in Fall.
  pose proof (passes_turn (passes_app Fall Mark) Toll) as Turn. rewrite seq_S,rev_app_distr in Turn. cbn [Nat.add rev app map] in Turn.
  unfold leanGs. replace (Z.to_N (3*d+14)-2)%N with (Z.to_N (KR K+4-3*(UKg K-d))) by lia.
  replace (Z.to_N (Z.of_N H-4*d-12)) with (Z.to_N (gz H+4*(UKg K-d)-KR K-UKg K)) by (unfold gz;lia).
  rewrite <-EP in Turn. revert Turn. rewrite <-!trailR_app. cbn [app]. rewrite <-!app_assoc. cbn [app trailR]. exact (fun Turn=>Turn).
Qed.
