From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e236_turns lin3e237_amount lin3e238_guard lin3e224_class.
Import ListNotations.
From L3 Require Import lin3e228_loop lin3e243_affine lin3e243_guard lin3e221_start lin3e221_next lin3e83_law lin3e137_cnt lin3e210_six lin3e224_margin.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma early_window i t j :
 largeExp 5 i t -> 2<=j -> (4*(Z.of_nat i+8*Z.of_nat j+20)+2*(2+(Z.of_nat t+2*Z.of_nat j))+25<=Z.of_nat 7847)%Z ->
 window 5 i t j.
Proof.
 intros E J M. split;[exact E|]. split;[exact J|].
 unfold margin,smallIndex,pK. rewrite P0K_5. lia.
Qed.
Lemma room256 : 256<=count5.
Proof.
 unfold count5. destruct cntF_vals as (_ & F & _).
 rewrite (lin3e210_six.count 2 eq_refl). revert F. generalize (cntF 2). lia.
Qed.
Definition series3 ka r h := forall n, n<=h -> allows3 ka (shift3 ka n r).
Lemma guards64 rs y : length rs=2 -> ready4 5 49 10 rs y ->
 series3 5 (budget3 5 (last rs 0%Z)) 32.
Proof.
 intros Len H n B.
 assert (W:window 5 49 10 204).
 { apply early_window;[unfold largeExp;lia|lia|apply Z.leb_le;vm_compute;reflexivity]. }
 exact (shift_guard 5 49 10 rs y 204 n ltac:(clear;lia)
   ltac:(intro Q;rewrite Q in Len;discriminate) (proj1 (proj1 H)) W
   ltac:(rewrite Len;clear - B;lia) ltac:(rewrite Len;clear;lia)).
Qed.
