From Coq Require Import Arith ZArith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma safe_ratio x X y V C l mu :
 0<x -> 0<X -> 0<l -> 0<mu ->
 2^32*X<C -> 0<=V -> V*x<=2^109*y*X ->
 2^300*y<=x -> mu<=2^208*l ->
 mu*V<l*C.
Proof.
 intros P Q L M B U D H R.
 assert (S:=Z.mul_le_mono_nonneg_r _ _ X (Z.lt_le_incl _ _ Q) H).
 assert (W:2^208*V<2^32*X).
 { apply (Z.mul_lt_mono_pos_r x);[exact P|]. nia. }
 apply Z.le_lt_trans with (2^208*l*V).
 - apply Z.mul_le_mono_nonneg_r;assumption.
 - replace (2^208*l*V) with (l*(2^208*V)) by ring.
   apply Z.mul_lt_mono_pos_l;lia.
Qed.
Lemma unsafe_ratio x X y V C l mu :
 0<x -> 0<X -> 0<l -> 0<mu ->
 C<=2^36*X+V -> 0<=V -> 2^105*y*X<=V*x ->
 x<=2^270*y -> 2^207*l<=mu ->
 l*C<=mu*V.
Proof.
 intros P Q L M B U D H R.
 assert (S:=Z.mul_le_mono_nonneg_r _ _ X (Z.lt_le_incl _ _ Q) H).
 assert (W:2^36*X<=2^206*V).
 { apply (proj2 (Z.mul_le_mono_pos_r _ _ _ P)). nia. }
 apply Z.le_trans with (2^207*l*V).
 - replace (2^207*l*V) with (l*(2^207*V)) by ring.
   apply Z.mul_le_mono_nonneg_l;lia.
 - apply Z.mul_le_mono_nonneg_r;assumption.
Qed.
