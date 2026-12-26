(* lin3xs6_z_w54_wfast: lin3w54_wfast WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w54_wfast. *)
From L3 Require lin3w54_wlevel lin3xs6_z_w54_wlevel.
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require Import lin3w48_fast lin3xs6_z_w48_fast lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level.
From L3 Require Import lin3w54_wfast.
Local Open Scope Z_scope.
Definition levelEF k z (X F U2 U3 U4:Z) us : bool :=
 let tb:=table k X (3+z) in
 bigT k U2 &&& cutE (getE k X tb 0) U2 (F+1) X &&& evenRowE k (getE k X tb 1) U3 ((U2-9)/4) X &&& bigT k U4 &&& cutE (getE k X tb 2) U4 ((U3-9)/4) X
  &&& upF k X tb z U4 us.
Theorem levelE_eq k z X F U2 U3 U4 us : levelEF k z X F U2 U3 U4 us=lin3xs6_z_w54_wlevel.levelE k z X F U2 U3 U4 us.
Proof.
 unfold levelEF,lin3xs6_z_w54_wlevel.levelE. cbv zeta. rewrite !get_eq,up_e,!lz,!cut_e,evenRow_e.
 generalize (cutT k 0 U2 (F+1) X) (bigT k U2) (lin3w54_wlevel.evenRowT k 1 U3 ((U2-9)/4) X) (cutT k 2 U4 ((U3-9)/4) X) (bigT k U4).
 intros a b c d e. destruct a,b,c,d,e;reflexivity.
Qed.
