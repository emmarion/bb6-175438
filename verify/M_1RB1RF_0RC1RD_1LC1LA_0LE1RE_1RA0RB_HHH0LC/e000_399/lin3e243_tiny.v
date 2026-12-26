From L3 Require lin3e20_zone lin3e223_place lin3e227_relay lin3e228_capacity lin3e228_free lin3e228_loop lin3e236_fresh lin3e238_capacity lin3e238_formula lin3e238_small lin3e243_affine lin3e27_cert lin3e27_geo lin3e35_kap lin3e38_fin lin3e38_k2.
From L3 Require Import lin3e243_affine lin3e238_small.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e27_cert lin3e38_k2.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e227_relay lin3e228_free lin3e228_loop lin3e236_fresh lin3e238_formula lin3e238_capacity lin3e38_fin lin3e228_capacity.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque kap2K lin3e224_class.balanced lin3e92_inv.remT capL.
Local Open Scope Z_scope.
Lemma scaled_tiny ka i t rs y j n :
 (3<=ka)%nat -> rs<>[] -> Aligned ka i t (freshL rs y) ->
 window ka i t j -> (240+100*n+length rs<=17*j)%nat ->
 tiny3 ka (origin3 ka n (last rs 0)).
Proof.
 intros K R (((_ & Bounds & Geo & Nonneg) & _) & _ & _ & First0) W L.
 destruct rs as [|h tl];[contradiction|].
 set (k:=kap2K ka) in *. set (u:=last (h::tl) 0) in *.
 set (M:=M2K ka). set (d:=balanceAt ka i t) in *.
 change (d=lam2*h+k) in First0.
 change (GeoL lam2 k (h::tl)) in Geo.
 assert (K0:1<=k) by exact (kap_positive ka K).
 assert (Hu:In u (h::tl)).
 { unfold u. clear. revert h. induction tl as [|a tl IH];intro h;[left;reflexivity|right;exact (IH a)]. }
 assert (P:0<=u).
 { rewrite Forall_forall in Bounds. specialize (Bounds u Hu). unfold lo2K in Bounds. lia. }
 pose proof (scaled_pos ka n u P K0) as O. split;[exact O|]. split;[exact K0|].
 assert (Hh:0<=vL lam2 k h) by (inversion Nonneg;assumption).
 pose proof (forward_capacity ka i t j K (window_checks _ _ _ _ K W)) as T.
 cbv zeta in T. fold (balanceAt ka i t) in T. fold d k M in T.
 rewrite (proj1 (vL_aff lam2 ltac:(unfold lam2;lia) _ _ _) First0) in T.
 assert (H:2<=lam2) by (unfold lam2;lia).
 pose proof (capL_anti lam2 (vL lam2 k M) (lam2*vL lam2 k h) (vL lam2 k h) (17*j)%nat (240+100*n+length tl)%nat H
    ltac:(nia) ltac:(cbn [length] in L;lia) T) as F.
 pose proof (shift_capacity _ _ _ _ _ _ H Geo F) as B.
 assert (U:0<=vL lam2 k u) by (unfold vL;nia).
 pose proof (cap_three lam2 _ _ _ ltac:(change (3<=lam2);unfold lam2;lia) U B) as Q.
 apply (room_tiny lam2 _ _ _ M eq_refl O K0).
 2:{ unfold k. rewrite scaled_origin. fold u k.
     rewrite Nat2Z.inj_add,Z.pow_add_r in Q by lia.
     rewrite Z.mul_assoc. eapply Z.le_trans;[|exact Q].
     apply Z.mul_le_mono_nonneg_r;[exact U|]. apply Z.mul_le_mono_nonneg_l;
       [apply Z.pow_nonneg;lia|apply scale_price]. }
 unfold M,M2K,upperP. pose proof (Z.pow_nonneg 4 (Z.of_nat (Pnx (PK ka))) ltac:(lia)). lia.
Qed.
