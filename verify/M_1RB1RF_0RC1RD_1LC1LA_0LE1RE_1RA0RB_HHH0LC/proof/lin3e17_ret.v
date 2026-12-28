From L3 Require Import b2_to_s3_walk d25_to_s5_absorb.
From BusyCoq Require BB62 Helper.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3b2_rle.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition sRuns (L : list Sym) : list run := map (fun b => (b, 1%N)) L.
Lemma sRuns_den L : forall R r, den (sRuns L ++ R) r = L *> den R r.
Proof.
  induction L as [|b L IH]; intros R r; [reflexivity|].
  cbn [sRuns map app]. fold (sRuns L). rewrite lin3d40_bridge.den_cons1, IH. reflexivity.
Qed.
