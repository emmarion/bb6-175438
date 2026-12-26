From L3 Require lin3e228_loop lin3e255_run lin3e283_age lin3e308_gate lin3e309_factors lin3e311_small lin3e312_test lin3e420_clock lin3e432_window lin3e434_base lin3e434_bits.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e255_run lin3e283_age.
Import ListNotations.
From L3 Require Import lin3e312_test lin3e434_base lin3e434_bits lin3e420_clock lin3e432_window lin3e311_small lin3e309_factors lin3e308_gate.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma space796 : window 6 6740 1683 26.
Proof.
 exact (window_tail 6 5108 1275 26 204 (proj2 (window_5124 230) ltac:(lia)) ltac:(lia)).
Qed.
Local Open Scope Z_scope.
Lemma bits796 :
 2^1058*amount 6 6740 1683<=base_power 6<=2^1059*amount 6 6740 1683.
Proof. split;apply Z.leb_le;(match goal with |- @eq _ _ ?y => vm_cast_no_check (eq_refl y) | |- Z.lt _ _ => vm_cast_no_check (eq_refl Lt) end). Qed.
Local Opaque input_weight lin3e305_room.row_scale lin3e39_inst.lamT lin3e39_inst.kapT lin3e27_geo.muL.
Theorem prices796 :
 local_price 6 0 (source fourMode) 796 (input_weight 6 6740 1683) 3 /\
 local_price 6 0 (source fourMode) 796 (input_weight 6 6740 1683) 4.
Proof.
 destruct (incoming_band 6 6740 1683 1058 26 ltac:(lia) space796 ltac:(lia) bits796)
   as (P & U & _).
 split;intro.
 - exact (price_small 6 0 421 2 (input_weight 6 6740 1683) (1058-74) 36 ltac:(clear;lia) P ltac:(clear;lia)
    (proj1 growth_bits) ltac:(clear;vm_compute;discriminate) U).
 - exact (price_small 6 0 422 3 (input_weight 6 6740 1683) (1058-74) 36 ltac:(clear;lia) P ltac:(clear;lia)
    (proj1 growth_bits) ltac:(clear;vm_compute;discriminate) U).
Qed.
