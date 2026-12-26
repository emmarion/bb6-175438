From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e92_inv.
Import ListNotations.
From L3 Require Import lin3e0_fastphi lin3e42_fast lin3e332_fast lin3e333_return lin3e334_value lin3e224_balance lin3e38_cyc lin3e223_token lin3e335_money.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition child_fast ka x :=
 let p:=PK ka in let c:=fastCR ka in
 let a:=1021*x+4*c in let b:=256*a+c in let r:=1021*b+4*c in
 let og:=fastO p in let y:=scaled p r in
 let delta:=y+fastE p-
   (scaled p a+a+og-4-fastK p+4*b-fastU p-4) in
 let psi:=fastCD p-scaledF p (30*delta) in
 let mass:=3*(y+r+og-3-delta)+2*powA (child_scale p)+12*Z.of_nat (2*p+3)+55 in
 (psi+5*mass)/15+6.
Lemma child_fast_eq ka x : (3<=ka)%nat ->
 child_fast ka x=(outputPsi ka x+5*outputMass ka x)/15+6.
Proof.
 intro K. assert (A:RegA (PK ka)) by exact (regA_PL ka 0 K).
 unfold child_fast. cbv zeta. rewrite fastCR_eq,fastCD_eq,scaledF_eq,
  !scaled_eq,fastO_eq,fastE_eq,fastU_eq,fastK_eq,powA_eq.
 rewrite OGf_eq,PEf_eq,UKf_eq,KRf_eq by exact A.
 change (4^Z.of_nat (child_scale (PK ka))) with (FFK ka).
 unfold outputPsi,outputMass,deltaIn,childR,placeR,fullR.
 f_equal. f_equal. ring.
Qed.
Lemma fastR_eq ka i j : (3<=ka)%nat -> fastR ka i j = remT ka i j.
Proof.
 intro K. unfold fastR,remT. rewrite fastK_eq,quick_eq.
 rewrite (KRf_eq (PK ka) (regA_PL ka 0 K)). reflexivity.
Qed.
Definition fastW ka j d h f :=
 Z.max 0 (Z.max 0 (child_fast ka (fastR ka j (2+d)))+2-32*fastL (PK ka)+
  12*Z.of_nat (PK ka)+4*fastR ka h (2+f)).
Lemma fastW_eq ka j d h f : (3<=ka)%nat ->
 fastW ka j d h f=Z.of_nat (placed_at ka j d h f).
Proof.
 intro K. unfold fastW,placed_at,lowerGap,lin3e334_value.child_value,fastL.
 rewrite !fastR_eq,child_fast_eq,LpF_eq by exact K. lia.
Qed.
