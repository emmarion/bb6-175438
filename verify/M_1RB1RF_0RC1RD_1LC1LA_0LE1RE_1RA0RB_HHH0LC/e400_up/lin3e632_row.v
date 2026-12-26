From BusyCoq Require TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e9_inv lin3e41_tow lin3e526_path lin3e530_ledger lin3e567_order lin3e570_row lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e11_inv lin3e627_arrive lin3e627_cost lin3e632_branch lin3e632_cut lin3e627_scan.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e9_unit.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition exactRow n Fb Q depth d r u j G a b t R dst :=
 let P:=dP d in let x:=valueAt d r u j in
 let gs:=gapsOf P (rowList d r u) in
 exists l s m Y Bs s2 m2,
 savedLeft depth (freeLeft n Fb Q) l /\
 (s<=2*LpN (S P))%N /\ (Z.of_N Y-Z.of_N (bOf (S P) s)=rowIn d r u)%Z /\
 (s2<=2*LpN (S P))%N /\ (dM d<x)%Z /\
 (List.map Z.of_N (rev Bs) ++ [Z.of_N (6+3*s2+m2)] =
    Z.of_N (6+3*s+m) :: List.map (fun i=>KU P+6-3*valueAt d r u i)%Z (seq 0 j)) /\
 stopSpec P x /\
 dst=lin3e632_branch.action P x (ls (ls l (btoks Bs)) [2;6+3*N.to_nat s2+N.to_nat m2])
   (trailR (skipn j gs) (restRow P G a b t R)).
Lemma full_row n Fb Q depth d r u j G a b t R c :
 failsPrice d r u -> firstLoss d r u j ->
 cutoffAt n Fb Q depth d r u j G a b t R c ->
 exists dst,c -[tm]->* dst /\ exactRow n Fb Q depth d r u j G a b t R dst.
Proof.
 intros (D & B & U & W & _) ((J & _) & _) (l & L & s & m & Y & Bs & s2 & m2 & Y2 & E & F & H & T & O & M & ->).
 pose proof (Nat.Div0.mul_div_le u 2).
 pose proof (mark_order d r 0 0 u j D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as I.
 assert (V:valueAt d r 0 0=r).
 { unfold valueAt,passAt. rewrite marker_zero by exact (proj1 (proj2 D)). reflexivity. }
 assert (X:(0<=valueAt d r u j)%Z).
 { pose proof (proj1 (proj2 (proj2 (proj2 D)))). pose proof (proj1 W). lia. }
 destruct (lin3e632_branch.choose (dP d) _ (ls l (btoks Bs)) s2 m2 Y2
   (trailR (skipn j (gapsOf (dP d) (rowList d r u))) (restRow (dP d) G a b t R))
   ltac:(pose proof (proj1 D);lia) X H T) as (Spec & Run).
 eexists. split;[exact Run|]. exists l,s,m,Y. exists Bs,s2,m2.
 exact (conj L (conj E (conj F (conj H (conj O (conj M (conj Spec eq_refl))))))).
Qed.
