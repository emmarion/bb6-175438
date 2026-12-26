From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e107_cfold lin3e116_abs lin3e213_train lin3e401_first lin3e401_through lin3e401_scale lin3e126_dv lin3e402_end lin3e402_gate lin3e402_band lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition outcome (one:bool) y t l B dst :=
 exists X, if one then
   dst=died y l X /\
   (Z.of_nat X=Z.of_nat (B+10)+oneEnd y t+p4 (S (S y))-4*Z.of_nat (S y)-4)%Z
 else
   dst=frozen y l X /\
   (Z.of_nat X=Z.of_nat (B+10)+evenEnd y t-4*Z.of_nat (S (S y))-4-Z.of_nat (tlen tE))%Z.
Theorem finish_far_train q p I W G l n :
 let y:=p+S q in let t:=trv p (pairV q p I) in let s:=outV q p I in
 far_scale q p -> enoughV q p I -> Rep s W G ->
 exists dst, cfgS s W l n ([S0]^^(N.to_nat G) *> Dv *> 0inf) -[tm]->+ dst /\
 outcome (Nat.eqb (bres I) 1) y t l (n+clS s W+N.to_nat G) dst.
Proof.
 intros y t s Scale E R.
 pose proof (train_band _ _ _ (proj1 Scale) E) as (Low & High).
 pose proof (clearance _ _ Scale) as (AE & A1).
 fold y t in Low,High,AE,A1.
 assert (M:bres t=2).
 { unfold t. destruct p as [|p];[destruct Scale;lia|apply bres_trv]. }
 set (g:=Z.to_N (2*p4 p)).
 assert (Eq:Z.of_N g=(2*p4 p)%Z) by (unfold g;pose proof (four_pos p);lia).
 unfold s,outV,branchK,branchH in R |- *. unfold weightV in High. fold y t in R |- *.
 destruct (Nat.eqb (bres I) 1).
 - destruct (one_gate y t g ltac:(lia) ltac:(lia) M ltac:(lia) ltac:(lia)) as (Test & Bound).
   destruct (end_one y t g W G l n Test Bound ltac:(lia) R) as (X & Run & Price).
   eexists. split;[exact Run|]. exists X. exact (conj eq_refl Price).
 - destruct (even_gate y t g ltac:(lia) ltac:(lia) M ltac:(lia) ltac:(lia)) as (Test & Bound).
   destruct (end_even y t g W G l n Test Bound R) as (X & Run & Price).
   eexists. split;[exact Run|]. exists X. exact (conj eq_refl Price).
Qed.
