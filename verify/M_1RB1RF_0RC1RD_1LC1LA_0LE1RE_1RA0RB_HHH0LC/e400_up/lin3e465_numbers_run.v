From L3 Require lin3e438_compare_run.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e321_band lin3e321_compare lin3e437_inst lin3e438_compare.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque weight6.
From L3 Require Import lin3e465_numbers.
Lemma from_test j f : 0<=f -> pair_test j f=true -> in_price j (f*weight6).
Proof.
 intros F E. unfold pair_test in E. apply Bool.andb_true_iff in E.
 destruct E as [U D]. apply Z.leb_le in U,D.
 assert (S:0<sixR) by (apply Z.ltb_lt;vm_compute;reflexivity).
 assert (L:0<lamNext lam2*lam2^418) by (apply Z.ltb_lt;vm_compute;reflexivity).
 assert (X:0<=unit_size 6) by (unfold unit_size;apply Z.pow_nonneg;lia).
 assert (M:0<=muL lam2^417) by (clear;apply Z.pow_nonneg;unfold muL,lam2;lia).
 assert (G:0<=num j*f).
 { apply Z.mul_nonneg_nonneg;[|exact F]. clear. unfold num. apply Z.mul_nonneg_nonneg;[lia|].
   apply Z.pow_nonneg;vm_compute;discriminate. }
 unfold in_price. rewrite Z.mul_assoc. split.
 - exact (compare_down _ _ _ _ _ _ _ _ _ S L X M G (proj1 six_band) lin3e438_compare_run.six_link U).
 - exact (compare_up _ _ _ _ _ _ _ _ _ S L X M G (proj2 six_band) lin3e438_compare_run.six_link D).
Qed.
