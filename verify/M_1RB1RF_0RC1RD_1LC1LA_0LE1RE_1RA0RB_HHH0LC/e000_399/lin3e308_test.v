From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e224_class lin3e83_law lin3e134_tok lin3e35_wok lin3e221_blocks lin3e223_cycle lin3e92_inv lin3e308_gate lin3e308_factor.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma four_valid ka i t : largeExp ka i t ->
 forall x y, (4*i+8*y<=4*x+8*t)%nat -> valOKh ka x (2+y).
Proof.
 unfold largeExp, valOKh, hK. destruct (Nat.odd ka);lia.
Qed.
Theorem gates_test ka i t : (3<=ka)%nat -> largeExp ka i t ->
 (gates ka i t <-> 160*1021*256*1021*amount ka i t < 2^pK ka).
Proof.
 intros K E. pose proof (four_valid ka i t E) as V.
 destruct (four_amounts ka i t K E) as (B & C & D & _).
 pose proof (V (i+4)%nat (S t) ltac:(lia)) as H.
 pose proof (valOKh_valOK ka K _ _ H) as J.
 pose proof (lin3e92_inv.Yq_pos ka K i (2+t) ltac:(lia)
  (valOKh_exp ka K _ _ (V i t ltac:(lia)))) as P.
 change (0<amount ka i t) in P.
 unfold gates. rewrite !merge_amount by (try exact K;apply V;lia).
 unfold enables. rewrite (cross_Y ka K (i+4) (2+S t) ltac:(lia) (valOKh_exp ka K _ _ H)).
 fold (amount ka (i+4) (S t)). rewrite B,C,D.
 split.
 - intros (_ & _ & _ & L). lia.
 - intro L. split;[lia|]. split;[lia|]. split;[split;[exact J|lia]|lia].
Qed.
