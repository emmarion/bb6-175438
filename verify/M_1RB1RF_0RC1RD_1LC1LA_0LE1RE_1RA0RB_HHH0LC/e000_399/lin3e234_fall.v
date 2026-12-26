From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_wipe.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3s7_blk lin3r19_jump lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e9_inv lin3m2_ahalf.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition overflow3 l Bs q a g r :=
 ls l (btoks Bs) {{C}}> [S1] *> [S0]^^(N.to_nat a) *> WOv q *> [S0]^^g *> r.
Lemma even_fall q s m h V B :
 (s<=maxSN (evenF q))%N ->
 offset (evenF q) s h=(V+lin3e190_merge.bias [] q tE)%Z ->
 mass (evenF q) s m h=B ->
 (V+Z.of_nat (cOv q)<=base q)%Z ->
 let g:=Z.to_nat (base q-V-Z.of_nat (cOv q)) in
 let a:=N.of_nat (5+3*N.to_nat s+m) in
 (Z.of_N a=5+Z.of_nat B+V+lin3e190_merge.bias [] q tE)%Z /\ (2<=a)%N /\
 forall l Bs r, scene (evenF q) s (ls l (btoks Bs)) m h r -[tm]->+
 overflow3 l Bs q a g r.
Proof.
 intros T D M H g a.
 split.
 - unfold offset,psi in D. unfold mass in M. unfold a. lia.
 - split;[unfold a;lia|].
 intros l Bs r.
 assert (J:N.to_nat s<Lp q).
 { change (s<=LpN q-1)%N in T. pose proof (LpN_pos q). rewrite LpN_eq in *. lia. }
 pose proof (bc_ovf_x q (N.to_nat s) l (btoks Bs) m g r J) as R.
 pose proof (usedFN_eq (FE q tE) (N.to_nat s) (N.to_nat s)) as E. rewrite N2Nat.id in E.
 pose proof (used_psi (evenF q) s s (or_introl eq_refl) T (N.le_refl _)) as U.
 rewrite N.sub_diag in U.
 replace (usedF (FE q tE) (N.to_nat s) (N.to_nat s)+cOv q+g) with h in R
   by (unfold g,base,offset,evenF in *;lia).
 pose proof (phiFN_eq (FE q tE) (N.to_nat s)) as F. rewrite N2Nat.id in F.
 unfold scene,evenF. rewrite F. cbn [phiF fst snd].
 eapply progress_evstep_trans;[exact R|].
 unfold overflow3,lin3w_wipe.CHr.
 rewrite <- (app_nil_r (repeat Tp _)),rs_repP. cbn [rs].
 replace (N.to_nat a) with (S (S (3+(3*N.to_nat s+m)))) by (unfold a;lia).
 apply evstep_refl.
Qed.
