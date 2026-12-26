(* lin3xs6_z_e727_object: lin3e727_object WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3e727_object. *)
From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e17_val lin3e20_zone lin3e331_unit lin3e51_sweepv lin3e608_fold lin3e707_cost lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e714_unit lin3e715_pass lin3xs6_z_e715_pass lin3e715_saved lin3e717_paid lin3e718_object lin3e727_six lin3xs6_z_e727_six lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e107_cfold lin3e331_unit lin3e608_fold lin3e707_cost lin3e714_step lin3xs6_z_e714_step lin3e714_train lin3xs6_z_e714_train lin3e714_unit lin3e715_saved lin3e715_pass lin3xs6_z_e715_pass lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e96_ind lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e727_object.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Lemma close_unit r f P y a s gs g hs :
 (1<=r)%Z -> 128<=P -> 64<=y -> y+3+length hs<=limit P ->
 0<length hs -> Forall (taggedGap P) hs ->
 vtrain s gs=Some a -> funding r f P y 2 a -> endBounds P y g ->
 exists u d,vobj s (OA gs g)=Some u /\ vtrain u hs=Some d /\
 funding r false P (y+2+length hs) 3 d.
Proof.
 intros R L Q U J G E F ([A B] & T).
 assert (S0:=small_cost P y L ltac:(unfold limit in U;lia)).
 destruct f.
 - destruct (bank_end r (p4 P) K1 0 y a g KE 1 (2+y) R S0 (big_price _ L) Q
     ltac:(discriminate) F A B eq_refl) as (u & V & M).
   rewrite T in M. replace (2+y) with (y+2) in M by lia.
   destruct (same_phase r P hs R L G (y+2) u ltac:(lia) ltac:(lia) M) as (d & D & H).
   exists u,d. cbn [vobj]. rewrite E. exact (conj V (conj D H)).
 - destruct (bank_end r (p4 P) KE 1 y a g KV 1 (3+y) R S0 (big_price _ L) Q
     ltac:(discriminate) F A B eq_refl) as (u & V & M).
   rewrite T in M. replace (3+y) with (y+3) in M by lia.
   destruct G as [|g0 hs C D];cbn [length] in *;[lia|].
   destruct (rejoin r P (y+3) u g0 R L ltac:(lia) M C) as (w & W & I).
   destruct (same_phase r P hs R L D (y+3) w ltac:(lia) ltac:(lia) I) as (d & Z0 & H).
   exists u,d. cbn [vobj vtrain]. rewrite E,W.
   replace (y+2+S (length hs)) with (y+3+length hs) by lia. exact (conj V (conj Z0 H)).
Qed.
