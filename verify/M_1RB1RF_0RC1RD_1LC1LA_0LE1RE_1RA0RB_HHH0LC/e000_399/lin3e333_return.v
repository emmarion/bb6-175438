From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e220_choice lin3e220_merge lin3e330_generate lin3e42_fast lin3e83_law lin3e332_fast.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition powA n := p2 (2*Z.of_nat n).
Definition powB n := p2 (4*Z.of_nat n).
Lemma powA_eq n : powA n=4^Z.of_nat n.
Proof. unfold powA. rewrite p2_pow,Z.pow_mul_r by lia. reflexivity. Qed.
Lemma powB_eq n : powB n=16^Z.of_nat n.
Proof. unfold powB. rewrite p2_pow,Z.pow_mul_r by lia. reflexivity. Qed.
Definition fastL n := Z.of_N (LpF n).
Definition fastK n := 24*fastL n-9*Z.of_nat n-4.
Definition fastC n := -12*fastL n-3*Z.of_nat n-16.
Definition costC n := (8*powB (S n)-30*powA (S n)-8)/15.
Definition fastO n :=
 -32*(shift (fastK n+fastC n) (2*Z.of_nat n) - costC n)
 +2048*powA (2*S n-3)+12-4*Z.of_nat (2*S n+2)-8+
 (8*fastL n+11*Z.of_nat n+42).
Lemma fastK_eq n : fastK n=KRf n.
Proof. unfold fastK,fastL. rewrite LpF_eq. reflexivity. Qed.
Lemma fastO_eq n : fastO n=OGf n.
Proof.
 unfold fastO,fastC,fastL,costC. rewrite shift_ok. fold (powA n).
 rewrite !powA_eq,powB_eq,LpF_eq,fastK_eq.
 rewrite (Z.mul_comm (KRf n+_)). reflexivity.
Qed.
Definition fastR ka i j :=
 (fastK (PK ka)+6-quick ka i j)/3.
Definition fastGain ka i j :=
 let n:=PK ka in let r:=fastR ka i j in
 shift (128*r) (2*Z.of_nat n)+r+fastO n.
Lemma fastGain_eq ka i j : (3<=ka)%nat -> fastGain ka i j=gainM ka i j.
Proof.
 intro K. assert (A:RegA (PK ka)) by exact (regA_PL ka 0 K).
 unfold fastGain,fastR. cbv zeta. rewrite shift_ok. fold (powA (PK ka)).
 rewrite powA_eq,fastO_eq,fastK_eq,quick_eq,OGf_eq,KRf_eq by exact A.
 unfold gainM,remT. ring.
Qed.
Lemma numeric_gap ka h f : (3<=ka)%nat ->
 start_gap ka h f =
 (Z.to_N (fastGain ka (h+2) (S (2+f))-3)+3)%N.
Proof.
 intro K. rewrite fastGain_eq by exact K. unfold start_gap,countM.
 rewrite Nat2N.inj_add. lia.
Qed.
