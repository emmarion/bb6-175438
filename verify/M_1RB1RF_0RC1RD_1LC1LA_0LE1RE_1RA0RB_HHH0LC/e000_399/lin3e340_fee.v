From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e27_merge lin3e27_law.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e237_value lin3e238_poly lin3e38_sz lin3e39_sz lin3e42_fast lin3e229_hit lin3e257_div.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition debt a p b c x := 32*a + 128*a*(x-b) - 23*p - 50 - b - 4*c.
Definition net a p l e b c x :=
 let f:=1024*(a*a) in let h:=debt a p b c x in
 22*f^2 - 120*(2*p+6)*(f+1) - 127 - 30*f*h +
 15*(x + (8*l+11*p+42) - 3 + (128*a*x+e-h)) +
 5*(2*f+12*(2*p+3)+55).
Lemma fee_form P b c x g :
 RegSz P -> Z.of_N g=hitCost P b c ->
 15*(token P x g-6)=net (4^Z.of_nat P) (Z.of_nat P) (Z.of_N (LpN P))
     (PEc (S P) (KR P) true) b c x.
Proof.
 intros R Eq. rewrite (proj1 (exact_fees P x g)).
 pose proof (hit_closed P b c x R) as H.
 unfold hitValue,hitY in H.
 assert (U:hitCost P b c-4=128*4^Z.of_nat P*x+PEc (S P) (KR P) true-
     debt (4^Z.of_nat P) (Z.of_nat P) b c x).
 { unfold debt. nia. }
 unfold yield3,price3. rewrite Eq,U.
 pose proof (OGPE_R _ R) as G. assert (O:OGc (S P) (KR P) true = 8*Z.of_N (LpN P)+11*Z.of_nat P+42+PEc (S P) (KR P) true) by lia. rewrite O.
 unfold CD. fold (pc3 P). rewrite third_ff.
 replace (Z.of_nat (pc3 P)) with (2*Z.of_nat P+3) by (unfold pc3;lia).
 unfold net. ring.
Qed.
Lemma fee_mod a p l e b c x t :
 p mod 4=0 -> e mod 4=0 -> b mod 4=3 -> x mod 4=3 ->
 15*(t-6)=net a p l e b c x -> (t-2) mod 4=3.
Proof. unfold net,debt. intros. lia. Qed.
Lemma charge_mod P : RegA P -> PEc (S P) (KR P) true mod 4=0.
Proof. intro R. rewrite <- (PEf_eq P R). unfold PEf. lia. Qed.
