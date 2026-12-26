From L3 Require lin3e11_inv lin3e123_tg lin3e223_place lin3e257_measured lin3e259_block lin3e27_cert lin3e27_geo lin3e316_cross lin3e324_norm lin3e336_class lin3e336_prices lin3e336_rows lin3e38_lvl lin3e38_sz lin3e41_tow lin3e9_unit.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e324_norm lin3e259_block lin3e257_measured lin3e316_cross.
From Coq Require Import List NArith.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e38_sz lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_inv lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e123_tg lin3e27_cert lin3e336_prices lin3e336_class lin3e336_rows.
Local Open Scope nat_scope.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma preceding k x r M j n :
 (n<=j+17)%nat -> r=lam2*x+k -> 0<=vL lam2 k x ->
 capL lam2 (vL lam2 k M) (vL lam2 k r) j ->
 capL lam2 (vL lam2 k M) (vL lam2 k x) n.
Proof.
 intros I E B H. assert (L:2<=lam2) by (unfold lam2;lia).
 apply (vL_aff lam2 L) in E. rewrite E in H.
 assert (P:0<=vL lam2 k M).
 { unfold capL in H.
   assert (U:0<=muL lam2^Z.of_nat j*(lam2*vL lam2 k x)).
   { apply Z.mul_nonneg_nonneg; [apply Z.pow_nonneg;unfold muL;lia|apply Z.mul_nonneg_nonneg;lia]. }
   apply (Z.mul_le_mono_pos_l _ _ (lam2^Z.of_nat j) ltac:(apply Z.pow_pos_nonneg;lia)).
   rewrite Z.mul_0_r. lia. }
 exact (capL_anti _ _ _ _ _ _ L (conj B (Z.le_refl _)) I
   (capL_dn _ L 17 (proj1 exp_lam2) (proj2 exp_lam2) _ _ j P H)).
Qed.
Lemma mark_at ka y : RegSz (upperP ka) -> Z.of_nat (upperP ka) mod 4=0 ->
 y mod 4=3 -> 0<=y<=5*sizeR ka ->
 inGZ (Z.to_N (KR (upperP ka)+4-3*y))
   (3%nat,2^(2*Z.of_nat (upperP ka)+4),2^(2*Z.of_nat (upperP ka)+5)).
Proof. exact (row_mark (upperP ka) y). Qed.
Local Opaque currentR valid_writes Firstd sizeR lin3e38_k2.kap2K upperP.
Lemma before196 xs :
 let d:=lowD 5 3 in let r:=currentR 5 8 196 in
 valid_writes d xs -> Firstd d r xs -> (length xs<=118)%nat ->
 marks_ok (upperP 5) (gapsOf (upperP 5) xs).
Proof.
 intros d r (Res & Range & G & V) (_ & _ & E) Len.
 destruct xs as [|z zs]; [constructor|].
 destruct (row_prices 0 ltac:(lia)) as [H _].
 pose proof (preceding (dkap d) z r (5*sizeR 5) 100 (length zs)
    ltac:(clear -Len;cbn [length] in Len;lia) E (Forall_inv V) H) as C.
 pose proof (geoL_cap lam2 ltac:(unfold lam2;lia) (dkap d) zs z _ G (Forall_inv V) C) as Cap.
 destruct res5 as (P & Lo & W). fold d in Lo,W,P.
 unfold marks_ok,gapsOf. apply Forall_forall. intros g M. apply in_map_iff in M.
 destruct M as [y [<- Y]]. rewrite Forall_forall in Res,Range,Cap.
 refine (mark_at 5 y (regPL 5 1 ltac:(clear;lia)) P (W _ (Res _ Y)) _).
 split;[exact (Z.le_trans _ _ _ Lo (proj1 (Range _ Y)))|].
 specialize (Cap y Y). change (vL lam2 (dkap d) y<=vL lam2 (dkap d) (5*sizeR 5)) in Cap.
 clear -Cap. unfold vL,lam2 in Cap. lia.
Qed.
