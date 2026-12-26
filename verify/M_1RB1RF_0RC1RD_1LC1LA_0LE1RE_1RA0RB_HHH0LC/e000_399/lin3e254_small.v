From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e38_lvl lin3e243_affine lin3e243_range lin3e244_cap lin3e236_deposit lin3e252_range lin3e252_tiny lin3e252_last lin3e252_poly lin3e39_inst lin3e40_w4 lin3e254_affine lin3e252_formula.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma origin4_pos ka j u : 0<=u -> 1<=kap3K ka -> 0<=origin4 ka j u.
Proof.
 intros U B. pose proof (scaled_origin4 ka j u) as E.
 pose proof (Z.pow_pos_nonneg (lamT 2) (Z.of_nat j) ltac:(pose proof (lamT_ge 2);lia) ltac:(lia)).
 generalize dependent (origin4 ka j u). intros x E.
 unfold vL in E. rewrite lam3_num in E. nia.
Qed.
Lemma scaled_small4 j ka r h n x xs y :
 let m:=length xs in
 (3<=ka)%nat -> series3 ka r h -> (10+5*j+2*m+n<=h)%nat ->
 aligned3 ka (shift3 ka (S m+n) r) (freshL (x::xs) y) ->
 tiny4 ka (origin4 ka j (last (x::xs) 0)).
Proof.
 intros m K F L J. pose proof (last4_eq _ _ _ _ _ _ J) as E. fold m in E.
 destruct J as (((_ & Bounds & _ & _) & _) & _).
 set (a:=last (x::xs) 0) in *.
 assert (A:0<=a).
 { change (Forall (fun r=>lo3K ka<=r<=M3K ka) (x::xs)) in Bounds.
   rewrite Forall_forall in Bounds.
   assert (I:In a (x::xs)).
   { unfold a. clear. revert x. induction xs as [|b xs IH];intro x;[left;reflexivity|right;apply IH]. }
   specialize (Bounds a I). unfold lo3K in Bounds. lia. }
 pose proof (kap3_positive _ K) as B. pose proof (origin4_pos ka j a A B) as P.
 split;[exact P|]. split;[exact B|].
 apply (reserve4 _ _ _ (M3K ka) P B).
 { unfold M3K. change (PL ka 2) with (front3 ka).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (front3 ka)) ltac:(lia)). lia. }
 pose proof (proj2 (F _ L)) as C. unfold capS in C. cbn [length] in C.
 change (Z.of_nat 0) with 0 in C. rewrite !Z.pow_0_r,!Z.mul_1_l in C.
 replace (10+5*j+2*m+n)%nat with (10+(5*j+(2*m+n)))%nat in C by lia.
 rewrite (shift_add ka (5*j+(2*m+n)) 10 r),(shift_add ka (2*m+n) (5*j) r),
   (shift_add ka n (2*m) r) in C.
 rewrite scaled_origin4,E. eapply Z.le_trans;[|exact C].
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;pose proof lam3_ge;lia|].
 apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg;pose proof (lamT_ge 2);lia|apply scale_price4| |].
 - rewrite <-E. unfold vL. rewrite lam3_num. lia.
 - apply Z.mul_le_mono_nonneg_r;[exact (proj2 (proj2 (proj1 (F n ltac:(lia)))))|].
   apply mu_power4.
Qed.
