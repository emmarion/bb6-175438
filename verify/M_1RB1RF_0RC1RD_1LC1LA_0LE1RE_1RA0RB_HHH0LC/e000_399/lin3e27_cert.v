From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Lemma res_affL m c lam kap r : 0 < m -> r mod m = c -> (kap + (lam - 1) * c) mod m = 0 -> (lam * r + kap) mod m = c.
Proof.
  intros Hm Hr Hc. pose proof (Z.div_mod r m ltac:(lia)) as D. rewrite Hr in D.
  pose proof (Z.div_mod (kap + (lam - 1) * c) m ltac:(lia)) as D2. rewrite Hc in D2.
  set (t := r / m) in *. set (u := (kap + (lam - 1) * c) / m) in *.
  assert (Ek : kap = m * u - (lam - 1) * c) by lia.
  replace (lam * r + kap) with (c + (lam * t + u) * m) by (rewrite D, Ek; ring).
  rewrite Z.mod_add by lia. rewrite <- Hr. apply Z.mod_mod. lia.
Qed.
Lemma capL_anti lam C V V' j j' : 2 <= lam -> 0 <= V' <= V -> (j' <= j)%nat -> capL lam C V j -> capL lam C V' j'.
Proof.
  intros Hl [H0 HV] Hj H.
  assert (H1 : capL lam C V j').
  { revert H. induction Hj as [|j0 Hj IH]; intro H; [exact H|]. apply IH. apply (capL_mono lam Hl C V j0); [lia|exact H]. }
  unfold capL in *. eapply Z.le_trans; [|exact H1].
  apply Z.mul_le_mono_nonneg_l; [apply Z.pow_nonneg; unfold muL; lia|exact HV].
Qed.
