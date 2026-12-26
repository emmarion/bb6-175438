From L3 Require lin3e137_cnt lin3e221_loop lin3e223_place lin3e263_age lin3e268_profile lin3e27_geo lin3e283_age lin3e284_shelf lin3e288_higher lin3e289_level lin3e302_pure lin3e309_factors lin3e312_block lin3e312_cut lin3e314_root lin3e319_cut lin3e319_join lin3e320_five lin3e320_input.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e221_loop lin3e263_age lin3e283_age lin3e137_cnt lin3e312_block lin3e289_level lin3e284_shelf lin3e268_profile lin3e314_root lin3e288_higher lin3e312_cut lin3e302_pure lin3e309_factors.
From Coq Require Import String.
From L3 Require Import lin3e319_join lin3e319_cut lin3e320_input.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque factor vL lamNext lin3e259_block.currentR lin3e313_peel.next_cash lin3e283_live.DatedInv cntA.
Local Opaque lam2 muL lin3e39_inst.lamT lin3e39_inst.kapT upperP root_value.
From L3 Require Import lin3e320_five.
Theorem actual_weight :
 (lamNext lam2*lam2^102)*mid_value=
 factor (upperP 5) lam2*muL lam2^101*root_value 5 8 192.
Proof.
 destruct five_entry as (l & R & Rt & start & top & c & m & entry & _ & _ & _ & _ & P & H).
 destruct (lin3e314_root.paid_prefix 1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top entry 48
   (le_n 5) ltac:(clear;lia) ltac:(change (48<64)%nat;clear;lia)
   (fun i I0=>three_rows_five i (le_S _ _ I0)) (proj2 (five_cutoff 48) ltac:(clear;lia)) H)
   as (dst & _ & T).
 pose proof (shelf_ok 1 true 192 8 1 14 15 0 3 12 13 3 1
    ltac:(clear;vm_compute;lia)
    (dated_budget _ _ _ _ _ _ _ _ _ _ T)) as L.
 unfold mid_value. rewrite same_middle.
 pose proof (root_product 1 (cntA 2 true) l Rt 3 12 13 3 (map (higher 5 14 15 0) (seq 0 1))
   8 stamp5 192 (output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 48) dst L T eq_refl) as X.
 cbv zeta in X. change (level 1) with 5%nat in X.
 change (countAt (source stamp5) 192) with 102%nat in X. exact X.
Qed.
