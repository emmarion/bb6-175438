From L3 Require lin3e27_geo lin3e38_k2 lin3e504_age lin3h15_base lin3h15_e504_hist.
From Coq Require Import Arith NArith ZArith Znumtheory Lia List.
From L3 Require Import lin3e27_geo lin3e38_k2.
Import ListNotations.
From L3 Require Import lin3e504_age.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K c2K.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h15_base lin3h15_e504_hist.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Lemma adjacent ka Q j : (6<=ka)%nat -> (S j<Q)%nat ->
 lam2*vL lam2 (kap2K ka) (old ka Q (S j))=
 muL lam2*vL lam2 (kap2K ka) (old ka Q j).
Proof.
 intros K J. unfold old. rewrite !aged_mass,Nat2Z.inj_succ,Z.pow_succ_r by lia.
 replace (Q-S j)%nat with (S (Q-S(S j)))%nat by lia.
 rewrite (due_step ka (Q-S(S j)) K).
 generalize (due ka (Q-S(S j))) (kap2K ka) (muL lam2 ^ Z.of_nat j).
 intros x k b. unfold vL. ring.
Qed.
End Line.
