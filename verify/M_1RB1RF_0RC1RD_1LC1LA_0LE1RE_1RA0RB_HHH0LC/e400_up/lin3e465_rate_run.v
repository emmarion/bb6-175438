From L3 Require lin3e322_half lin3e39_inst lin3e39_link lin3e434_base lin3e437_inst lin3e437_six lin3e441_six lin3e465_bounds lin3e465_numbers lin3e465_numbers_run.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e39_inst lin3e39_link lin3e322_half lin3e437_six lin3e437_inst lin3e434_base lin3e441_six lin3e465_numbers lin3e465_bounds.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque secondR pay_band lin3e321_band.unit_size.
Lemma price93 : pay_band (secondD 6) (secondR 2) 93.
Proof.
 pose proof (lin3e465_numbers_run.from_test 93 1 Z.le_0_1 test93) as H. rewrite Z.mul_1_l in H.
 exact (paid_at 6 13 14 3 (secondR 2) weight6 93 ltac:(clear;lia)
    (transfer_half 6 ltac:(clear;lia) (proj2 (proj2 (proj2 start_six)))) eq_refl H).
Qed.
Lemma price19 : pay_band (secondD 6) (returnCash 2) 19.
Proof.
 refine (paid_at 6 13 14 3 (returnCash 2) (lamT 1*weight6) 19 ltac:(clear;lia)
   (transfer_half 6 ltac:(clear;lia) (proj2 (proj2 (proj2 start_six)))) _
   (lin3e465_numbers_run.from_test 19 (lamT 1) ltac:(vm_compute;discriminate) test19)).
 exact (eq_sym (vL_scG (lamT 1) (kapT 6 1) (secondR 2))).
Qed.
