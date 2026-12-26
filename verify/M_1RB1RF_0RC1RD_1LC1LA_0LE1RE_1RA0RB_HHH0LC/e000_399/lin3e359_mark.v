From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e208_marker lin3e116_abs lin3e197_turn lin3e197_dash lin3e209_supply lin3e213_train lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma mark_arith z i t b :
 0<z -> 1000*z<=i -> i+5<=b ->
 15*t=15*z*(4*i+4-(2*(4*z)-2)+2)-8*z*z-22 ->
 1000*(z*z)<=64*t+152<=256*z*b-500*(z*z).
Proof. intros. nia. Qed.
Lemma mark_interval p I : (10<=p)%nat ->
 1000*p4 (S p)<=I -> I+11<=p4 (S (2*p+3)) ->
 1000*p4 (S (wide p))<=markV p I<=p4 (S (tsize p))-500*p4 (S (wide p)).
Proof.
 intros H A B.
 pose proof (trv_formula (S p) (I1of (shift0 I) p)) as T.
 assert (W:p4 (S (wide p))=p4 (S p)*p4 (S p)).
 { rewrite <-p4plus. f_equal. unfold wide. lia. }
 assert (Q:p4 (S (tsize p))=256*p4 (S p)*p4 (S (2*p+3))).
 { rewrite fourS. unfold tsize. rewrite p4plus,p4plus. change (p4 3) with 64. ring. }
 pose proof (four_pos (S p)) as P.
 unfold markV. rewrite W,Q. unfold I1of in T |- *. rewrite <-p4_eq,base_scale in T |- *.
 assert (C:I<=shift0 I<=I+6) by (unfold shift0;destruct (Nat.even (bres I));lia).
 exact (mark_arith (p4 (S p)) (shift0 I) _ (p4 (S (2*p+3))) P ltac:(lia) ltac:(lia) T).
Qed.
