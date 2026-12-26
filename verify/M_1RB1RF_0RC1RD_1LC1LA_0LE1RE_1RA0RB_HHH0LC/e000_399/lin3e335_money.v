From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e35_hcr lin3e42_fast lin3e332_fast lin3e333_return lin3e27_law lin3e16_child lin3e83_law.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fastE p := fastO p-(8*fastL p+11*Z.of_nat p+42).
Definition fastU p := 8*fastL p-3*Z.of_nat p-4.
Definition fastCR ka := 1020*p2 (Z.of_nat (PbK ka))+17170*powA ka-1819.
Definition scaled p x := shift (128*x) (2*Z.of_nat p).
Definition child_scale p := (2*p+3+2)%nat.
Definition scaledF p x := shift x (2*Z.of_nat (child_scale p)).
Definition fastCD p :=
 22*powB (child_scale p)-120*(Z.of_nat (2*p+3)+3)*(powA (child_scale p)+1)-127.
Lemma fastE_eq p : fastE p=PEf p.
Proof. unfold fastE,fastL. rewrite fastO_eq,LpF_eq. unfold OGf,Lz. ring. Qed.
Lemma fastU_eq p : fastU p=UKf p.
Proof. unfold fastU,fastL. rewrite LpF_eq. reflexivity. Qed.
Lemma fastCR_eq ka : fastCR ka=crK ka.
Proof. unfold fastCR. rewrite p2_pow,powA_eq. reflexivity. Qed.
Lemma scaled_eq p x : scaled p x = 128*4^Z.of_nat p*x.
Proof. unfold scaled. rewrite shift_ok. fold (powA p). rewrite powA_eq. ring. Qed.
Lemma scaledF_eq p x : scaledF p x = x*FF (2*p+3).
Proof. unfold scaledF. rewrite shift_ok. fold (powA (child_scale p)). rewrite powA_eq. reflexivity. Qed.
Lemma fastCD_eq p : fastCD p=CD p.
Proof.
 unfold fastCD. rewrite powB_eq,powA_eq.
 replace 16 with (4^2) by reflexivity. rewrite <-Z.pow_mul_r by lia.
 rewrite (Z.mul_comm 2),Z.pow_mul_r by lia. reflexivity.
Qed.
