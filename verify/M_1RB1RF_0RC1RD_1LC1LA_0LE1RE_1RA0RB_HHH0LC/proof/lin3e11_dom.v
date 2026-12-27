From Coq Require Import List ZArith Lia.
Import ListNotations.
Local Open Scope Z_scope.
Lemma aff_res m c r cr : 0 < m -> r mod m = c -> (cr + 255 * c) mod m = 0 -> (256 * r + cr) mod m = c.
Proof.
  intros Hm Hr Hc. pose proof (Z.div_mod r m ltac:(lia)) as D. rewrite Hr in D.
  pose proof (Z.div_mod (cr + 255 * c) m ltac:(lia)) as D2. rewrite Hc in D2.
  replace (256 * r + cr) with (c + (256 * (r / m) + (cr + 255 * c) / m) * m) by lia.
  rewrite Z.mod_add by lia. rewrite <- Hr. apply Z.mod_mod. lia.
Qed.
Fixpoint orb (cx x : Z) (k : nat) : Z := match k with O => x | S k' => 256 * orb cx x k' + cx end.
