(* lin3ya0_z_x91_num: lin3x91_num, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e27_geo lin3e309_factors lin3e697_power lin3e83_law lin3h68_root lin3i04_start lin3i20_start lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x03_mid lin3x91_odd lin3y01g_cap.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e309_factors lin3e697_power lin3h68_root lin3y01g_cap lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3x91_num.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow pK lin3e35_kap.P0K Yq.
Local Opaque lin3e547_product.startMass lin3e547_product.limitMass.
Definition sharpT (k:nat) (a:Z) : bool :=
 leZ (pairU (a+1) (Yq k 17 4*lin3i04_start.N1)) (baseD k lin3i04_start.N2) &&&
 leZ (baseU k (lam2*2^37*16336)) (pairD (a+1) (lam2*(3*(lin3i20_start.cL20*4096*Yq k 20 5)))).
Theorem sharp_ok k (a:nat) A : (7<=k)%nat -> Z.of_nat a=A -> seedT k=true -> sharpT k A=true ->
 firstOverL true k (S (S (S (2*a)))) /\ rootFirstL true k (S (S (S (2*a)))).
Proof.
 intros K EA Se T. destruct (seed_ok k Se) as (P64 & Y17 & Y20). apply lazy_and in T. destruct T as (T1 & T2).
 assert (A0:0<=A+1) by lia. pose proof n1_nn as N1. pose proof c20_nn as C20.
 assert (YN:0<=Yq k 17 4*lin3i04_start.N1) by (apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ Y17)|exact N1]).
 assert (ZN:0<=lam2*(3*(lin3i20_start.cL20*4096*Yq k 20 5))) by (apply Z.mul_nonneg_nonneg;[exact lam2_nn|apply Z.mul_nonneg_nonneg;[discriminate|apply Z.mul_nonneg_nonneg;[exact C20|exact (Z.lt_le_incl _ _ Y20)]]]).
 pose proof (leZ_bounds _ _ _ _ (pairU_ok (A+1) _ A0 YN) (baseD_ok k _ n2_nn) T1) as L.
 pose proof (leZ_bounds _ _ _ _ (baseU_ok k _ (proj1 lhs_nn)) (pairD_ok (A+1) _ A0 ZN) T2) as G.
 assert (E1:Z.of_nat (S a)=A+1) by (rewrite Nat2Z.inj_succ,EA;reflexivity).
 apply (lin3x91_odd.line_root_odd_sharp k a K P64 Y17 Y20).
 - replace (S (S (2*a))) with (2*S a)%nat by lia. rewrite (proj1 (paid_pair (S a))),E1,<-Z.mul_assoc. exact L.
 - rewrite E1. revert G. generalize (paired^(A+1)) (lin3i20_start.cL20*4096*Yq k 20 5) lam2 (lam2*2^37*16336*base_power k). clear. intros p y l w G.
   replace (3*(p*l*y)) with (p*(l*(3*y))) by ring. exact G.
Qed.
Definition oddT (k:nat) (a:Z) : bool := if lin3ya0_z_w48_c_y01g_num.oddT k a then true else sharpT k a.
Theorem odd_ok k (a:nat) A : (7<=k)%nat -> Z.of_nat a=A -> seedT k=true -> oddT k A=true ->
 firstOverL true k (S (S (S (2*a)))) /\ rootFirstL true k (S (S (S (2*a)))).
Proof.
 intros K EA Se T. unfold oddT in T. destruct (lin3ya0_z_w48_c_y01g_num.oddT k A) eqn:O;[exact (lin3ya0_z_w48_c_y01g_num.odd_ok k a A K EA Se O)|exact (sharp_ok k a A K EA Se T)].
Qed.
Definition rootT (k:nat) (m:Z) (t0:nat) : bool :=
 seedT k &&& (0<=?m) &&& match t0 with O => evenT k (2*m+5) | 1%nat => oddT k (2*m+5) | 2%nat => evenT k (2*m+6) | 3%nat => oddT k (2*m+6) | _ => false end.
Theorem root_ok k (m:nat) mz t0 : (7<=k)%nat -> Z.of_nat m=mz -> rootT k mz t0=true ->
 (t0<=3)%nat /\ firstOverL true k (lin3x03_mid.cutDate m t0) /\ rootFirstL true k (lin3x03_mid.cutDate m t0).
Proof.
 intros K EM T. unfold rootT in T. apply lazy_and in T. destruct T as (T & R). apply lazy_and in T. destruct T as (Se & _).
 destruct t0 as [|[|[|[|t0]]]];[| | | |discriminate R];(split;[clear;lia|]).
 - replace (lin3x03_mid.cutDate m 0) with (S (S (2*(2*m+5)))) by (unfold lin3x03_mid.cutDate;clear;lia). exact (even_ok k (2*m+5) (2*mz+5) K ltac:(clear - EM;lia) Se R).
 - replace (lin3x03_mid.cutDate m 1) with (S (S (S (2*(2*m+5))))) by (unfold lin3x03_mid.cutDate;clear;lia). exact (odd_ok k (2*m+5) (2*mz+5) K ltac:(clear - EM;lia) Se R).
 - replace (lin3x03_mid.cutDate m 2) with (S (S (2*(2*m+6)))) by (unfold lin3x03_mid.cutDate;clear;lia). exact (even_ok k (2*m+6) (2*mz+6) K ltac:(clear - EM;lia) Se R).
 - replace (lin3x03_mid.cutDate m 3) with (S (S (S (2*(2*m+6))))) by (unfold lin3x03_mid.cutDate;clear;lia). exact (odd_ok k (2*m+6) (2*mz+6) K ltac:(clear - EM;lia) Se R).
Qed.
End WidthS.
