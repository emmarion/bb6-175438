From Coq Require Import List ZArith Lia.
Import ListNotations.
Local Open Scope Z_scope.
Fixpoint rAt (K r : Z) (Gs : list Z) : Z :=
  match Gs with
  | [] => r
  | G :: Gs' => rAt K (G + 4 * r - K) Gs'
  end.
Fixpoint trR (K r : Z) (Gs : list Z) : list Z :=
  match Gs with
  | [] => [r]
  | G :: Gs' => r :: trR K (G + 4 * r - K) Gs'
  end.
Definition gOut (K r : Z) : Z := K - 3 * r.
Lemma trR_length K Gs : forall r, length (trR K r Gs) = S (length Gs).
Proof. induction Gs as [|G Gs IH]; intro r; cbn [trR length]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma trR_last K Gs : forall r, last (trR K r Gs) 0 = rAt K r Gs.
Proof.
  induction Gs as [|G Gs IH]; intro r; [reflexivity|]. cbn [trR rAt].
  rewrite <- IH. destruct (trR K (G + 4 * r - K) Gs) eqn:E; [|reflexivity].
  pose proof (trR_length K Gs (G + 4 * r - K)) as HL. rewrite E in HL. discriminate.
Qed.
