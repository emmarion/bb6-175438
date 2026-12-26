From L3 Require lin3ex7_c_w54_wlevel.
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require Import lin3ex7_pow.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_c_w48_fast lin3ex7_c_w12_level.
Local Open Scope Z_scope.
Definition evenRowE k (e:ent) (U M X:Z) : bool :=
 safeE e (U-1) X &&& over3E e U (U/2) X &&& underE e U (U/2) X
  &&& highE e (U+1) ((U+1)/2) X &&& highE e (U+1) ((U+1)/2-2) X &&& zeroE e (M-1) X
  &&& (U mod 4=?2) &&& (U+2<=?M) &&& (2*(16*Z.of_nat k+80)<=?U).
Lemma evenRow_e k j U M X : evenRowE k (direct k X j) U M X=lin3ex7_c_w54_wlevel.evenRowT k j U M X.
Proof.
 unfold evenRowE,lin3ex7_c_w54_wlevel.evenRowT. rewrite !lz,safe_e,over3_e,under_e,!high_e,zero_e. reflexivity.
Qed.
Definition levelEF k z (X F U2 U3 U4:Z) us : bool :=
 let tb:=table k X (3+z) in
 bigT k U2 &&& cutE (getE k X tb 0) U2 (F+1) X &&& evenRowE k (getE k X tb 1) U3 ((U2-9)/4) X &&& bigT k U4 &&& cutE (getE k X tb 2) U4 ((U3-9)/4) X
  &&& upF k X tb z U4 us.
Theorem levelE_eq k z X F U2 U3 U4 us : levelEF k z X F U2 U3 U4 us=lin3ex7_c_w54_wlevel.levelE k z X F U2 U3 U4 us.
Proof.
 unfold levelEF,lin3ex7_c_w54_wlevel.levelE. cbv zeta. rewrite !get_eq,up_e,!lz,!cut_e,evenRow_e.
 generalize (cutT k 0 U2 (F+1) X) (bigT k U2) (lin3ex7_c_w54_wlevel.evenRowT k 1 U3 ((U2-9)/4) X) (cutT k 2 U4 ((U3-9)/4) X) (bigT k U4).
 intros a b c d e. destruct a,b,c,d,e;reflexivity.
Qed.
End WidthS.
