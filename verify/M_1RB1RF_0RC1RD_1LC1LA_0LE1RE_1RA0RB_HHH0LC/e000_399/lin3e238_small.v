From L3 Require lin3e20_zone lin3e223_place lin3e227_relay lin3e228_capacity lin3e228_free lin3e228_loop lin3e236_fresh lin3e238_capacity lin3e238_formula lin3e27_cert lin3e27_geo lin3e35_kap lin3e38_fin lin3e38_k2.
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
Definition tiny3 ka u :=
 0<=u /\ 1<=kap2K ka /\ 2^300*vL lam2 (kap2K ka) u<=4^Z.of_nat (upperP ka).
Local Opaque kap2K lin3e224_class.balanced lin3e92_inv.remT capL.
Local Open Scope Z_scope.
Lemma last_tiny ka i t rs y j :
 (3<=ka)%nat -> rs<>[] -> Aligned ka i t (freshL rs y) ->
 window ka i t j -> (240+length rs<=17*j)%nat ->
 tiny3 ka (last rs 0).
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
 split;[exact P|]. split;[exact K0|].
 assert (Hh:0<=vL lam2 k h) by (inversion Nonneg;assumption).
 pose proof (forward_capacity ka i t j K (window_checks _ _ _ _ K W)) as T.
 cbv zeta in T. fold (balanceAt ka i t) in T. fold d k M in T.
 rewrite (proj1 (vL_aff lam2 ltac:(unfold lam2;lia) _ _ _) First0) in T.
 assert (H:2<=lam2) by (unfold lam2;lia).
 pose proof (capL_anti lam2 (vL lam2 k M) (lam2*vL lam2 k h) (vL lam2 k h) (17*j)%nat (240+length tl)%nat H
    ltac:(nia) ltac:(cbn [length] in L;lia) T) as F.
 pose proof (shift_capacity _ _ _ _ _ _ H Geo F) as B.
 assert (U:0<=vL lam2 k u) by (unfold vL;nia).
 pose proof (cap_three lam2 _ _ _ ltac:(change (3<=lam2);unfold lam2;lia) U B) as Q.
 apply (room_tiny lam2 _ _ _ M eq_refl P K0);[|exact Q].
 unfold M,M2K,upperP. pose proof (Z.pow_nonneg 4 (Z.of_nat (Pnx (PK ka))) ltac:(lia)). lia.
Qed.
