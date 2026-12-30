From Coq Require Import List ZArith Lia.
Import ListNotations.
Local Open Scope Z_scope.
(* Raising and exiting add one or four copies of the same multiple. *)
Lemma aff_res m c r cr k : 0 < m -> r mod m = c -> (cr + 255 * c) mod m = 0 ->
  (r + k * (cr + 255 * r)) mod m = c.
Proof.
  intros Hm R C. pose proof (Z.div_mod r m ltac:(lia)) as E. rewrite R in E.
  pose proof (Z.div_mod (cr + 255 * c) m ltac:(lia)) as D. rewrite C, Z.add_0_r in D.
  replace (cr + 255 * r) with (((cr + 255 * c) / m + 255 * (r / m)) * m) by lia.
  rewrite Z.mul_assoc, Z.mod_add by lia. exact R.
Qed.
