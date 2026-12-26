From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e308_gate lin3e446_rise.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma range825 :
 16384*amount 6 6972 1741<=2^pK 6<=32768*amount 6 6972 1741.
Proof. split;apply Z.leb_le;(match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
Lemma price825 :
 let m:=level_meter 6 false 24 825 in let a:=2^pK 6 in
 160*m<a /\ a<=160*1021*m /\ 15*1021*m<4*a /\ 4*a<=15*256*1021*m.
Proof.
 intros m a.
 assert (H:16384*m<=a<=32768*m) by exact range825.
 assert (P:0<a) by (unfold a;apply Z.pow_pos_nonneg;unfold pK;lia).
 clearbody a m. lia.
Qed.
