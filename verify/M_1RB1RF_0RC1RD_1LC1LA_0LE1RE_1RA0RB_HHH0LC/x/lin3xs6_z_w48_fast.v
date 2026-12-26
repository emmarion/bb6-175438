(* lin3xs6_z_w48_fast: lin3w48_fast WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w48_fast. *)
From L3 Require lin3w48_c_w11_tests lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level lin3w48_c_w17_rest lin3xs6_z_w48_c_w17_rest lin3w48_c_w17_two lin3w48_c_w18_two lin3w48_c_w24_two lin3w48_c_w36_test lin3xs6_z_w48_c_w36_test lin3w48_pow.
From Coq Require Import Arith Lia List ZArith NArith Bool.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests.
From L3 Require Import lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level.
From L3 Require Import lin3w48_fast.
Local Open Scope Z_scope.
Local Opaque mulU mulD powU powD lxU lamD kU kL mxU lin3w08_pow.muD decD leS zpU zpD.
Definition upF k X tb z U4 us : bool := (Z.of_nat k<=?Z.of_nat k) &&& allE (aboveE k X tb U4 us) (List.seq 0 z).
Lemma up_e k X n z U4 us : upF k X (table k X n) z U4 us=(List.forallb (aboveT k X U4 us) (List.seq 0 z) && (Z.of_nat k<=?Z.of_nat k))%bool.
Proof. unfold upF. rewrite lz,(all_e _ (aboveT k X U4 us) _ (above_e k X n U4 us)). apply andb_comm. Qed.
Definition levelF k z (X F U2 U3 U4:Z) us : bool :=
 let tb:=table k X (3+z) in
 bigT k U2 &&& cutE (getE k X tb 0) U2 (F+1) X &&& bigT k U3 &&& cutE (getE k X tb 1) U3 ((U2-9)/4) X &&& bigT k U4 &&& cutE (getE k X tb 2) U4 ((U3-9)/4) X
  &&& upF k X tb z U4 us.
Theorem level_eq k z X F U2 U3 U4 us : levelF k z X F U2 U3 U4 us=levelT k z X F U2 U3 U4 us.
Proof.
 unfold levelF,levelT. cbv zeta. rewrite !get_eq,up_e,!lz,!cut_e.
 generalize (cutT k 0 U2 (F+1) X) (bigT k U2) (cutT k 1 U3 ((U2-9)/4) X) (bigT k U3) (cutT k 2 U4 ((U3-9)/4) X) (bigT k U4).
 intros a b c d e f. destruct a,b,c,d,e,f;reflexivity.
Qed.
Definition restF k z (X U2 U3 U4:Z) us : bool :=
 let tb:=table k X (3+z) in
 (9<=?U2) &&& bigT k U3 &&& cutE (getE k X tb 1) U3 ((U2-9)/4) X &&& bigT k U4 &&& cutE (getE k X tb 2) U4 ((U3-9)/4) X &&& upF k X tb z U4 us.
Theorem rest_eq k z X U2 U3 U4 us : restF k z X U2 U3 U4 us=lin3xs6_z_w48_c_w17_rest.restT k z X U2 U3 U4 us.
Proof.
 unfold restF,lin3xs6_z_w48_c_w17_rest.restT. cbv zeta. rewrite !get_eq,up_e,!lz,!cut_e.
 generalize (9<=?U2) (cutT k 1 U3 ((U2-9)/4) X) (bigT k U3) (cutT k 2 U4 ((U3-9)/4) X) (bigT k U4).
 intros a b c d e. destruct a,b,c,d,e;reflexivity.
Qed.
Definition restUF k z (X U2 U3 U4:Z) us : bool :=
 let tb:=table k X (3+z) in
 (9<=?U2) &&& oddRowE k (getE k X tb 1) U3 ((U2-9)/4) X &&& bigT k U4 &&& cutE (getE k X tb 2) U4 ((U3-9)/4) X &&& upF k X tb z U4 us.
Theorem restU_eq k z X U2 U3 U4 us : restUF k z X U2 U3 U4 us=lin3xs6_z_w48_c_w36_test.restU k z X U2 U3 U4 us.
Proof.
 unfold restUF,lin3xs6_z_w48_c_w36_test.restU. cbv zeta. rewrite !get_eq,up_e,!lz,cut_e,oddRow_e.
 generalize (9<=?U2) (lin3w48_c_w36_test.oddRowT k 1 U3 ((U2-9)/4) X) (cutT k 2 U4 ((U3-9)/4) X) (bigT k U4).
 intros a b c d. destruct a,b,c,d;reflexivity.
Qed.
