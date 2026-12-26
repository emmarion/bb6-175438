From BusyCoq Require BB62.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3s11_frame.
From Coq Require Import List NArith Lia.
Import ListNotations.
Lemma rest_take_app R u R3 X : rest_take R u = Some R3 -> R3 <> [] -> rest_take (R ++ X) u = Some (R3 ++ X).
Proof.
  unfold rest_take. destruct R as [|[[] g] R'']; intros H HN.
  - injection H as <-. congruence.
  - cbn [app]. destruct (u <=? g)%N.
    + injection H as <-. destruct (N.eqb_spec (g - u) 0) as [E|E].
      * rewrite E in *. cbn [pushn] in *. reflexivity.
      * rewrite (pushn_app S0 (g - u) R'' X); [reflexivity|]. intro E2. subst R''.
        destruct (g - u)%N; [lia|]. cbn in HN. congruence.
    + destruct R''; [injection H as <-; congruence|discriminate].
  - cbn [app]. destruct (u =? 0)%N; [injection H as <-; reflexivity|discriminate].
Qed.
