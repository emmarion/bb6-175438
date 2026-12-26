From L3 Require lin3e20_zone lin3e230_cost lin3e257_budget lin3e257_counts lin3e257_div lin3e257_forget lin3e257_jump lin3e257_peak lin3e258_forecast lin3e271_full lin3e273_local lin3e287_limit lin3e288_class lin3e288_reserve lin3e297_interval lin3e38_up lin3e41_tow lin3e42_fast lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e230_cost lin3e42_fast lin3e41_tow lin3e20_zone lin3e257_div lin3e288_reserve.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_forget lin3e257_peak lin3e257_jump lin3e257_counts lin3e288_class lin3e258_forecast lin3e273_local lin3e287_limit lin3e271_full lin3e297_interval lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition new_offer d r v :=
 let t:=atR d 3 (r,v) in forecast d (fst t) (snd t).
Local Opaque lin3e257_gate.outR lin3e9_unit.KR thirdGap bill lin3e257_gate.scaleR.
Lemma offer_formula d r j G :
 let s:lin3e257_budget.fields:=(j,G,None,None) in
 let x:=fun i=>sizeTest d (atR d i (r,s)) in let P:=dP d in
 let g:=train_cost P (x 1%nat) (x 2%nat) in
 let gf:=save P G (x 0%nat) (x 1%nat) in
 collision d (atR d 3 (r,s)) ->
 lin3e273_local.landing d (x 3%nat) g /\
 new_offer d r s=thirdGap P gf-bill P (x 3%nat) g/15.
Proof.
 intros s x P g gf C.
 change (funds d (x 3%nat) g gf) in C.
 split;[exact (proj1 C)|reflexivity].
Qed.
Local Opaque sizeTest nonneg collision.
Theorem paid_offer d r row j G :
 let s:lin3e257_budget.fields:=(j,G,None,None) in
 let P:=dP d in let q:=S (Pnx P) in
 LvD d -> RegA P -> InvLd d row -> Firstd d r (rsOf row) -> brief row=s ->
 prices d 1 r s ->
 Z.of_N G-9*p4 q<=new_offer d r s<=Z.of_N G+p4 P.
Proof.
 intros s P q D R H F E [M C].
 specialize (C 0%nat (le_n _)).
 change (sizeTest d (jumpR d r s 3)<=dM d) in M.
 change (collision d (jumpR d r s 3)) in C.
 pose proof (proj1 (proj2 D)) as L. rewrite jump_exact in M,C by exact L.
 pose proof (input_nonneg _ _ _ D H F) as U. rewrite E in U.
 pose proof (peak d (r,s) 0 1 L U ltac:(lia)) as A.
 pose proof (peak d (r,s) 1 3 L U ltac:(lia)) as B.
 set (x:=fun i=>sizeTest d (atR d i (r,s))) in *.
 change (x 0%nat<=x 1%nat) in A. change (x 1%nat<=x 3%nat) in B.
 change (x 3%nat<=dM d) in M.
 assert (V:valid_exit d (x 0%nat)).
 { change (valid_exit d (sizeTest d (r,s))). rewrite <-E.
   apply (valid_size d row r D H F). rewrite E.
   change (x 0%nat<=dM d). lia. }
 pose proof (proj1 (proj2 V)) as Pos.
 pose proof (max_width d D) as Width. fold P in Width.
 destruct (offer_formula d r j G C) as [Land Eq].
 fold s P x in Land,Eq.
 assert (U1:4*x 1%nat<=4^Z.of_nat P) by lia.
 pose proof (issue_limits d G (x 0%nat) (x 1%nat) _ _ R Pos ltac:(lia) U1 Land) as T.
 fold P q in T. assert (T1:Z.of_N G-9*p4 q<=new_offer d r s<=Z.of_N G+4*x 0%nat).
 { rewrite Eq. exact T. }
 rewrite (p4_eq P). lia.
Qed.
