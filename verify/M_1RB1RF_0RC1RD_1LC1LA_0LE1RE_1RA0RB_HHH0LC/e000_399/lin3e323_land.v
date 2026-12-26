From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e12_unit2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_lvl lin3e39_link lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e15_inst lin3e27_geo lin3e40_lvg lin3e38_sz lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e316_cross lin3e255_tick lin3e38_win lin3e38_k2 lin3e12_inv2 lin3e27_cert lin3e257_measured lin3e258_scale lin3e18_geo lin3e318_ratio.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma bottom_ledger ka v : (3<=ka)%nat ->
 let d:=lowD ka v in let P:=dP d in
 LvD d /\ fixedClass d /\ dM d<=AP P /\
 LandOb (dcl d) P (dh d) (dc d) (dlo d) (AP P) /\
 (forall r,dlo d<=r<=AP P -> 4100<=KR P+4-3*r).
Proof.
 intros K d P.
 assert (R:RegSz P) by exact (regPL ka 1 K).
 destruct (wide_bounds _ R) as (A & B & H).
 split;[exact (root_ok ka (ka+5) (ka+6) v K)|].
 split;[exact (hres2_K ka K)|].
 split;[exact (proj1 (proj2 (toll_ratio P R)))|].
 split;[|intros r W;lia].
 intros r E [L U].
 change (Z.of_N (RloN2 P)<=r) in L.
 apply LandP2_G. refine (Wok2_land P (ka+5) (c2K ka) _ (wok2_K ka K) _ _).
 - rewrite Z2N.id by lia. exact E.
 - unfold RangeZ2. rewrite Z2N.id by lia. lia.
Qed.
Definition fresh_prefix d r xs := removelast (trR (KR (dP d)) r (map gz (gapsOf (dP d) xs))).
Lemma next_first d r xs :
 LvD d -> fixedClass d -> valid_writes d xs -> Firstd d r xs ->
 Firstd d (scaleR d r) (fresh_prefix d r xs).
Proof.
 intros D C (_ & _ & _ & V) (A & B & X).
 pose proof (proj1 (proj2 D)) as L.
 assert (N:0<=vL (dlam d) (dkap d) r).
 { destruct xs as [|x xs];[exact X|].
   rewrite X. change (0<=vL (dlam d) (dkap d) (scG (dlam d) (dkap d) x)).
   rewrite vL_scG. apply Z.mul_nonneg_nonneg;[lia|exact (Forall_inv V)]. }
 split;[exact (res_affL _ _ _ _ _ (mZ_pos _) A C)|]. split.
 - unfold scaleR,scG. unfold vL in N. lia.
 - unfold fresh_prefix. destruct (trR_hd (KR (dP d)) (map gz (gapsOf (dP d) xs)) r) as [tl Eq].
   rewrite Eq. destruct tl;[unfold scaleR;cbn [removelast];rewrite vL_scG;nia|reflexivity].
Qed.
