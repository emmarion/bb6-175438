From L3 Require Import lin3e8_arith.
From Coq Require Import List ZArith Lia.
Import ListNotations.
Local Open Scope Z_scope.
Definition vv (cr r : Z) : Z := 255 * r + cr.
Fixpoint Geo (cr : Z) (rs : list Z) : Prop :=
  match rs with
  | r :: tl => match tl with r2 :: _ => 256 * vv cr r2 = 1021 * vv cr r | [] => True end /\ Geo cr tl
  | [] => True
  end.
Lemma Geo_firstn cr rs : forall k, Geo cr rs -> Geo cr (firstn k rs).
Proof.
  induction rs as [|r rs IH]; intros k H; [destruct k; exact I|]. destruct k as [|k]; [exact I|].
  cbn [firstn]. cbn [Geo] in H. destruct H as [H1 H2]. specialize (IH k H2).
  destruct rs as [|r2 rs]; [destruct k; cbn; auto|]. destruct k as [|k]; [cbn; auto|].
  cbn [firstn] in *. cbn [Geo]. split; [exact H1|exact IH].
Qed.
(* On a geometric list, crossing multiplies each shifted value vv
   by 256. The extra entry at the end uses 1021 instead. *)
Definition raiseR cr r := 256 * r + cr.
Definition exitR cr r := 1021 * r + 4 * cr.
Theorem geo_trace K cr : forall rs r, Geo cr (r :: rs) ->
  let tr := trR K (raiseR cr r) (map (gOut K) (r :: rs)) in
  tr = map (raiseR cr) (r :: rs) ++ [exitR cr (last (r :: rs) 0)] /\ Geo cr tr.
Proof.
  induction rs as [|x rs IH]; intros r [E G] tr.
  - unfold tr. cbn [map trR last app Geo].
    replace (gOut K r + 4 * raiseR cr r - K) with (exitR cr r) by (unfold raiseR, exitR, gOut; lia).
    split; [reflexivity|]. unfold vv, raiseR, exitR. repeat split; lia.
  - assert (Next : gOut K r + 4 * raiseR cr r - K = raiseR cr x)
      by (unfold gOut, raiseR, vv in *; lia).
    destruct (IH x G) as [Trace Geom].
    assert (Step : tr = raiseR cr r :: trR K (raiseR cr x) (map (gOut K) (x :: rs)))
      by (rewrite <- Next; reflexivity).
    rewrite Step. split.
    + rewrite Trace. reflexivity.
    + rewrite Trace in Geom |- *. cbn [map app] in Geom |- *.
      split; [unfold vv, raiseR in *; lia|exact Geom].
Qed.
(* The shifted values increase. Endpoint bounds suffice for the whole list. *)
Lemma geo_interval cr lo hi : forall rs r, Geo cr (r :: rs) ->
  0 <= vv cr r -> lo <= r -> last (r :: rs) 0 <= hi ->
  Forall (fun z => lo <= z <= hi) (r :: rs).
Proof.
  induction rs as [|x rs IH]; intros r [E G] H L U.
  - cbn [last] in U. constructor; [lia|constructor].
  - assert (N : r <= x /\ 0 <= vv cr x) by (unfold vv in *; lia).
    specialize (IH x G (proj2 N) ltac:(lia) U).
    pose proof (Forall_inv IH) as X. cbv beta in X. constructor; [lia|exact IH].
Qed.
