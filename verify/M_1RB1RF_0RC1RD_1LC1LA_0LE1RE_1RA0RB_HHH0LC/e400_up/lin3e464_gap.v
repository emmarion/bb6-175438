From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e237_value lin3e238_poly lin3e38_sz lin3e16_child lin3e336_class.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e340_class lin3e9_inv lin3e227_upper lin3e346_margin lin3e462_rows lin3e322_limits lin3e9_unit.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition exit_gap P G y := Z.to_N (gz G+4*y-KR P-tollL P).
Lemma terminal_gap P G y :
 RegSz P -> Z.of_nat P mod 4=0 -> margin P G -> 0<=y<=AP P ->
 mark (Pnx P) (exit_gap P G y).
Proof.
 intros R M [I T] B.
 pose proof (proj1 R) as U. pose proof (L_A P R) as A.
 pose proof (p4_large P ltac:(lia)) as L.
 rewrite (band_AP P R) in B.
 assert (K:0<=KR P+tollL P+4<=100*4^Z.of_nat P).
 { unfold tollL. rewrite (KR_R P R),(UK_R P R). lia. }
 assert (N:(KR P+tollL P+4) mod 4=0).
 { unfold tollL. rewrite (KR_R P R),(UK_R P R). lia. }
 assert (H:0<FF (pc3 P)) by (rewrite third_ff;nia).
 assert (J:100*4^Z.of_nat P<=FF (pc3 P)) by (rewrite third_ff;nia).
 unfold mark,exit_gap,gz.
 replace (2*Z.of_nat (Pnx P)+5) with (2*Z.of_nat (Pnx P)+4+1) by lia.
 eapply range_class with (x:=FF (pc3 P)*FF (pc3 P)).
 - nia.
 - clear - I N. lia.
 - exact (child_power P).
 - lia.
Qed.
